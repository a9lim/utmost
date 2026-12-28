#!/usr/bin/env python3
"""The extent family (lean/Utmost/Extent.lean, lean/Utmost/ExtentLex.lean) with the tail language
itself as its classes.

Notes: ../targets/4x2-toprun.md section 8. On the sides of ../data/4x2-tailsfree-pass.tsv the walk
family's W and A pass with the tails left free, and what is missing is that a visit on a tail
ends. Extent's table abstracts a word by its first K cells and a class of the rest, read from the
far end by a reverse DFA; the classes it has tried (DFA2, has-a-0, RPNI labelled by how visits
come back, k-testable windows) either merge tails with words that are no tails, so a table cycle
runs through words no visit ever sees, or keep refining by behaviour and never converge. Here the
classes are those of the tail language: the suffixes of the sampled tails, a word's class its row
of membership of `e u` for every word `e` of up to d cells put on top, read on the lengths where
two samples (N and 2N tails) agree; the blank word is kept alone and a dead class takes the rest.
On many sides that language is small (3 to 24 classes) and is the right one: with it, and the
short words simulated up to K, Extent or ExtentLex passes where every other class set failed.

python3 tailcert.py SPEC SIDE                      the DFA and the search on one side
python3 tailcert.py --search FILE [PROCS] > out    every side of FILE (machine, side per line);
                                                   PASS lines are rows of the pass list
python3 tailcert.py --emit FILE LEANROOT [BUDGET]  Lean modules Generated/ExtentTail/Part<i>.lean,
                                                   for `lake build ExtentTailBatch`
python3 tailcert.py --proved FILE [BUDGET]         the proved list for `enum emit ... proved=`

Rows of the pass list are extcert.py's (machine, side, K, DFA rows, R, weights, vw, sim), then the
family (`extent`: Utmost.Extent, `lex`: Utmost.ExtentLex), the cycler window, the number of
classes, the length the DFA was read on, d, and the seconds the search took. The certificates are
plain Extent and ExtentLex certificates: no new Lean.

The cycler window is extcert's WIN (with STEPS at 20,000): the translated cyclers the analysis
finds as escapes are part of the certificate, so --emit sets each row's. The search tries the
default 8 first and 20 after: a visit on a short word that pushes a word of 9 cells ahead of it is
an escape only with the wider window, and a wide window can cost the kernel much more (one
certificate of 0.9 MB with 20-cell cyclers took over 55 GB and 6 minutes unfinished; with 8 it
needs none).
"""
import sys, os, time, signal, itertools, collections
import extcert as E
E.STEPS = 20000
WINS = (8, 20)
import lexcert as LX
from walkabs import mirror, table

# ---------------------------------------------------------------- the tail language

def lang(T, lent, N, maxlen=40):
    """the suffix closure of the first N tails, breadth first"""
    S = set()
    for t in E.sample_tails(T, lent, N, maxlen):
        for i in range(len(t) + 1): S.add(E.norm(t[i:]))
    return S


def stable_len(S1, S2, cap=22):
    """the longest L such that both samples hold the same number of words of each length up to L"""
    c1 = collections.Counter(len(u) for u in S1); c2 = collections.Counter(len(u) for u in S2)
    L = 0
    while L < cap and c1[L + 1] == c2[L + 1] and c1[L + 1] > 0: L += 1
    return L


def nerode(S, L, d, n=2):
    """a reverse DFA: the class of a word u (of up to L - d cells) is its row of membership in S
    of e u, for every word e of up to d cells; blank alone, a dead class; None if the rows do not
    make a DFA (two words of one class reach different classes by one cell)"""
    Es = [e for k in range(d + 1) for e in itertools.product(range(n), repeat=k)]
    # S is closed under taking the tail, so a word outside it has the dead row
    U = sorted((u for u in S if len(u) <= L - d), key=lambda u: (len(u), u))
    ids = {('blank',): 0}; cls = {}
    for u in U:
        key = ('blank',) if u == () else tuple(E.norm(e + u) in S for e in Es)
        cls[u] = ids.setdefault(key, len(ids))
    dead = ids.setdefault(tuple(False for _ in Es), len(ids))
    tr = {}
    for u in U:
        for x in range(n):
            v = E.norm((x,) + u)
            if v not in cls:
                if len(v) <= L - d and tr.setdefault((cls[u], x), dead) != dead: return None
                continue
            if tr.setdefault((cls[u], x), cls[v]) != cls[v]: return None
    dfa = tuple(tuple(0 if (a == 0 and x == 0) else dead if a == dead else tr.get((a, x), dead)
                      for x in range(n)) for a in range(len(ids)))
    return dfa, frozenset(a for a in range(len(ids)) if a != dead)


def cls_of(dfa, w):
    l = 0
    for x in reversed(w): l = dfa[l][x]
    return l


def disagree(dfa, R, S, L):
    """the words of up to L cells on which the DFA and the sample disagree"""
    return sum(1 for k in range(1, L + 1) for w in itertools.product((0, 1), repeat=k)
               if w[-1] != 0 and (cls_of(dfa, w) in R) != (w in S))


def tail_dfa(spec, side, N=4000, dmax=10):
    """the first d whose DFA agrees with the sample on every word of up to min(L, 15) cells:
    (dfa, R, L, d), or None"""
    T, _ = table(mirror(spec) if side == 'R' else spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    S1, S2 = lang(T, lent, N), lang(T, lent, 2 * N)
    L = stable_len(S1, S2)
    for d in range(1, dmax + 1):
        if L - d < 4: break
        r = nerode(S2, L, d)
        if r is None: continue
        if disagree(r[0], r[1], S2, min(L, 15)) == 0: return r[0], r[1], L, d
    return None

# ---------------------------------------------------------------- search

# K, sim, weights, family; the short words simulated up to K come first: on most passes they are
# what the abstraction cannot do without
CFG = [(9, 9, None, 'extent'), (7, 7, None, 'extent'), (11, 11, None, 'extent'),
       (5, 5, None, 'extent'), (9, 3, None, 'extent'),
       (9, 9, 'zeros', 'lex'), (9, 9, 'ones', 'lex'), (7, 7, 'zeros', 'lex'), (7, 7, 'ones', 'lex'),
       (9, 9, 'zeros', 'extent'), (9, 9, 'ones', 'extent'), (13, 13, None, 'extent'),
       (5, 5, 'zeros', 'lex'), (5, 5, 'ones', 'lex')]


SHRINK = [(5, 3), (5, 5), (7, 5), (7, 7), (9, 5), (9, 7)]


def _alarm(*a): raise TimeoutError


def run(spec, side, K, dfa, R, wt, fam, sim):
    sp = mirror(spec) if side == 'R' else spec
    if fam == 'extent':
        M = E.Machine(sp, K, dfa=dfa, R=R, strata=True, sim=sim, wt=wt, vw=wt is not None)
    else:
        M = LX.Machine(sp, K, dfa=dfa, R=R, wt=wt, sim=sim)
    return M.analyze(), M


def search(spec, side, limit=20, budget=150):
    t0 = time.time()
    got = tail_dfa(spec, side)
    if got is None: return 'NODFA\t%s\t%s' % (spec, side)
    dfa, R, L, d = got
    signal.signal(signal.SIGALRM, _alarm)
    seen = []
    for win in WINS:
        E.WIN = win
        for K, sim, wt, fam in CFG:
            if time.time() - t0 > budget: seen.append('budget'); break
            signal.alarm(limit); t1 = time.time()
            try:
                r, M = run(spec, side, K, dfa, R, wt, fam, sim)
            except E.Fail as e: r = str(e)
            except TimeoutError: r = 'timeout'
            finally: signal.alarm(0)
            if r == 'pass':
                # the kernel's cost grows with the certificate: a smaller K or sim that also passes
                # is taken (one side's K = 9, sim 9 certificate ran past 30 GB; its K = 5 one is
                # a sixth the size)
                for K2, sim2 in SHRINK:
                    if (K2, sim2) >= (K, sim): continue
                    signal.alarm(limit)
                    try:
                        r2, M2 = run(spec, side, K2, dfa, R, wt, fam, sim2)
                    except (E.Fail, TimeoutError): r2 = 'fail'
                    finally: signal.alarm(0)
                    if r2 == 'pass' and M2.cost < M.cost: K, sim, M = K2, sim2, M2
                return '\t'.join(['PASS', spec, side, str(K), repr(dfa).replace(' ', ''),
                                  repr(sorted(R)).replace(' ', ''), wt or '-',
                                  'vw' if wt and fam == 'extent' else '-', str(sim), fam, str(win),
                                  str(len(dfa)), str(L), str(d), '%.1f' % (time.time() - t1)])
            seen.append('w%d/%d/%d/%s/%s: %s' % (win, K, sim, wt or '-', fam, r[:60]))
    return 'FAIL\t%s\t%s\t%d\t%s' % (spec, side, len(dfa), ' | '.join(seen))


def _search_line(row):
    return search(*row)

# ---------------------------------------------------------------- Lean

def pass_rows(path):
    rows = []
    for line in open(path):
        if line.startswith('#') or line.startswith('machine') or not line.strip(): continue
        f = line.rstrip('\n').split('\t')
        rows.append(E.parse_row(f[:8]) + (f[8], int(f[9])))
    return rows


def entry(row, name):
    spec, side, K, dfa, R, wt, vw, sim, fam, win = row
    E.WIN = win
    if fam == 'extent': return E.lean_entry(spec, side, K, name, dfa, R, wt, vw, sim)
    return LX.lean_entry(spec, side, K, name, dfa, R, wt, sim)


def groups(sizes, budget):
    out, cur, size = [], [], 0
    for i, s in enumerate(sizes):
        if cur and size + s > budget:
            out.append(cur); cur, size = [], 0
        cur.append(i); size += s
    if cur: out.append(cur)
    return out


def emit(path, root, budget=400000):
    rows = pass_rows(path)
    ents = [entry(r, f't{i + 1}') for i, r in enumerate(rows)]
    d = os.path.join(root, 'Generated', 'ExtentTail')
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    parts = []
    for j, g in enumerate(groups([len(e) for e in ents], budget)):
        part = f'Part{j}'
        parts.append(part)
        doc = (f'Emitted by `decidability/docket4x2/tailcert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family, with the tail language as its classes, decides each machine, '
               'its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.Extent', 'import Utmost.ExtentLex', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.ExtentTail.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.ExtentTail.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', 'ExtentTail.lean'), 'w').write(
        ''.join(f'import Generated.ExtentTail.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} sides of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with the tail language as its classes. -/\n')
    print(f'{len(rows)} sides in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    """the theorems of the emitted modules, one machine a line (its first side), for the class
    run's proved="""
    rows = pass_rows(path)
    ents = [entry(r, f't{i + 1}') for i, r in enumerate(rows)]
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `tailcert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          '# `Generated.ExtentTail.Part<p>.t<i>_decided`.')
    seen = set()
    for j, g in enumerate(groups([len(e) for e in ents], budget)):
        mod = f'Generated.ExtentTail.Part{j}'
        for i in g:
            spec, fam = rows[i][0], rows[i][8]
            if spec in seen: continue
            seen.add(spec)
            r = f'{mod}.t{i + 1}'
            fm = 'Extent' if fam == 'extent' else 'ExtentLex'
            print('\t'.join([spec, f'Utmost.{fm}.decide {r} {r}_cert {r}_check', f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:2]) for l in open(args[1])
                if l.strip() and '_' in l.split()[0] and not l.startswith('#')]
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(_search_line, rows, chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2], int(args[3]) if len(args) > 3 else 400000)
    elif args and args[0] == '--proved':
        proved(args[1], int(args[2]) if len(args) > 2 else 400000)
    else:
        print(tail_dfa(args[0], args[1]))
        print(search(args[0], args[1]))
