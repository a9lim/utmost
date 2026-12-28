#!/usr/bin/env python3
"""More classes for the extent family's walk (lean/Utmost/Extent.lean), on groups A and AT.

Notes: ../targets/4x2-macro.md. The sides are those of ../data/4x2-afail-holes.tsv that the
bounds lane (lpcert.py, ../targets/4x2-bounds.md) left: V passes, and the walk check A fails
with every class it tried. Most are not bouncers: every real walk ends within a few steps or
runs on (4x2-macro.md sections 2 and 7), and the abstract walk's cycles are spurious, the classes
too coarse. Two shapes of class were missing from lpcert.py's candidates:

  counted runs x exact tails   a run of one symbol counted mod 2 to 6 (runcert.run_class), times
                the exact tails (lpcert.tail_words, exact_dfa) when the side's tails are finite,
                R the tail classes and their visits simulated (`sim`). lpcert.py took the tails
                only with runs counted mod 1, and runs counted mod d only with every class a
                tail, where V' fails on sides whose tails are not the blank word alone.
                `---0LB_1RC1LB_1RD0RA_0LB0RC` R: from B on 1^k X the walk goes on one step iff
                k = 2 mod 3, and V' needs the tails.
  chains        runs of two blocks in turn (runcert.free_chain with two stages), each counted:
                a word 0^a (10)^j Y whose fate is (a + 3j) mod 6 has a 0-run that hides the
                10-run from a one-block class.

and multi-cell runs counted mod 2 and 3 at a fixed phase, windows of 4 and 5 cells after a run,
and (stage 'deep', not in the default) one-cell runs again at K = 5. Everything else is lpcert.py's: lpcert.attempt finds weights for the ranked walk (zero
weights when the walk has no cycle outside the glider), and the certificate is a plain extent
certificate, so `Extent.decided` needs no new Lean. Rows of the pass list are lpcert.py's.

python3 maccert.py SPEC SIDE                      the search on one side
python3 maccert.py --search FILE [PROCS [CAP [STAGES]]] > out
                                                  every side of FILE (machine, side per line), CAP
                                                  seconds a side, STAGES some of run,block,chain,
                                                  win,deep
python3 maccert.py --emit FILE LEANROOT [BUDGET]  Lean modules Generated/ExtentMac/Part<i>.lean,
                                                  for `lake build ExtentMacBatch`
python3 maccert.py --proved FILE [BUDGET]         the proved list for `enum emit ... proved=`
"""
import sys, os, time
import runcert
import lpcert
import extcert


def chain(stages, K2, top=1):
    """the reverse DFA of a chain of runs (runcert.free_chain), with the top `top` cells"""
    cls = runcert.free_chain(stages, K2)
    return runcert.reverse_dfa(*runcert.product(cls, runcert.topwin(top)))[0]


STAGES = ('run', 'block', 'chain', 'win')  # and 'deep': the counted runs again with K = 5


def candidates(spec, side, tails, stages=STAGES):
    """(tag, DFA, R, Ks, sim), each DFA once, stage by stage (counted one-cell runs, counted
    multi-cell runs, chains, windows); tails = (exact DFA, its sink, sim) or None"""
    seen = set()
    def fresh(d):
        if d in seen: return False
        seen.add(d); return True
    try: bl = runcert.cycle_blocks(spec, side)
    except Exception: bl = []
    try: rb = lpcert.real_blocks(spec, side)[:4]
    except Exception: rb = []
    blocks = []
    for b in list(bl) + list(rb) + [(0,), (1,), (0, 1), (0, 0, 1), (0, 1, 1)]:
        c = lpcert._canon(tuple(b))
        if c not in blocks: blocks.append(c)
    def wrap(tag, d1, Ks):
        if tails is not None:
            E, sink, sim = tails
            dfa, order = lpcert.dfa_product(d1, E)
            R = frozenset(i for i, (x, y) in enumerate(order) if y != sink)
            if fresh(dfa): yield (tag + ('tails',), dfa, R, Ks, sim)
        if fresh(d1): yield (tag, d1, None, Ks, 0)
    for x in ((0, 1) if 'run' in stages else ()):
        for mod in (2, 3, 4, 5, 6):
            for K2 in (1, 2):
                d1, _ = runcert.run_class((x,), K2, mod, 'win')
                yield from wrap(('run', str(x), K2, mod), d1, (3, 4))
    for b in (blocks if 'block' in stages else ()):
        if len(b) < 2: continue
        for r in sorted(runcert.rotations(b)):
            for mod in (1, 2, 3):
                d1, _ = runcert.run_class(r, 2, mod, 'win')
                yield from wrap(('run', ''.join(map(str, r)), 2, mod), d1, (3, 4))
    for b1 in (blocks if 'chain' in stages else ()):
        for b2 in blocks:
            if b1 == b2: continue
            for m1, m2 in ((1, 1), (2, 1), (3, 1), (6, 1), (1, 2), (2, 2), (3, 2), (6, 2), (1, 3), (3, 3)):
                try: d1 = chain([(b1, m1), (b2, m2)], 2)
                except Exception: continue
                if len(d1) > 300: continue
                yield from wrap(('chain', ''.join(map(str, b1)), m1, ''.join(map(str, b2)), m2), d1, (3, 4))
    for b in (blocks if 'win' in stages else ()):
        for r in sorted(runcert.rotations(b)):
            for K2 in (4, 5):
                d1, _ = runcert.run_class(r, K2, 1, 'win')
                if len(d1) > 300: continue
                yield from wrap(('run', ''.join(map(str, r)), K2, 1), d1, (3,))
    if 'deep' in stages:
        seen.clear()
        for x in (0, 1):
            for mod in (1, 2, 3, 4, 6):
                d1, _ = runcert.run_class((x,), 1, mod, 'win')
                yield from wrap(('run', str(x), 1, mod), d1, (5,))


def search(row, cap=70, limit=15, stages=STAGES):
    """the first candidate whose weights pass: a line of the pass list, or of the misses"""
    spec, side = row[:2]
    t = time.time(); n = 0; seen = {}
    try: W = lpcert.tail_words(spec, side)
    except Exception: W = None
    tails = None
    if W is not None and len(W) > 1:
        E, sink = lpcert.exact_dfa(W)
        tails = (E, sink, max(len(w) for w in W))
    gen = candidates(spec, side, tails, stages)
    while time.time() - t < cap:
        item = lpcert._timed(lambda: next(gen, None), 30)
        if item == 'timeout': seen['candidate timeout'] = 1; break
        if item is None: break
        tag, dfa, R, Ks, sim = item
        for K in Ks:
            n += 1
            try:
                r, Wt = lpcert.attempt(spec, side, dfa, K, R, time_limit=limit, sim=sim, limit=limit)
            except Exception as e:
                r, Wt = 'crash ' + type(e).__name__, None
            if r == 'pass':
                return '\t'.join([spec, side, str(K), repr(dfa).replace(' ', ''),
                                  'all' if R is None else repr(sorted(R)).replace(' ', ''),
                                  repr(Wt).replace(' ', ''), '-', str(sim) if sim else '-',
                                  repr(tag).replace(' ', ''), str(n), '%.1f' % (time.time() - t)])
            k = r.split(' (')[0][:40]; seen[k] = seen.get(k, 0) + 1
            if time.time() - t > cap: break
    return '\t'.join([spec, side, 'miss', repr(seen), str(n), '%.1f' % (time.time() - t)])


def _search_safe(arg):
    row, cap, stages = arg
    try:
        return search(row, cap=cap, stages=stages)
    except Exception as e:
        return '\t'.join([row[0], row[1], 'miss', repr({'crash': type(e).__name__}), '0', '0'])


NS = 'ExtentMac'


def emit(path, root, budget=400000):
    rows = lpcert.pass_rows(path)
    ents = lpcert.entries(path)
    d = os.path.join(root, 'Generated', NS)
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d): os.remove(os.path.join(d, f))
    parts = []
    for j, g in enumerate(lpcert.groups([len(e) for e in ents], budget)):
        part = f'Part{j}'
        parts.append(part)
        doc = (f'Emitted by `decidability/docket4x2/maccert.py --emit` from rows {g[0] + 1} to '
               f'{g[-1] + 1} of `decidability/data/{os.path.basename(path)}`:\n'
               'the extent family with counted runs, exact tails or chains of runs as classes '
               'decides each machine, its certificate checked in the kernel.')
        body = '\n'.join(['import Utmost.Extent', '', '/-!', doc, '-/', '',
                          'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                          f'namespace Generated.{NS}.{part}', '', 'open Utmost', '']
                         + [ents[i] for i in g] + [f'end Generated.{NS}.{part}']) + '\n'
        open(os.path.join(d, part + '.lean'), 'w').write(body)
    open(os.path.join(root, 'Generated', NS + '.lean'), 'w').write(
        ''.join(f'import Generated.{NS}.{p}\n' for p in parts) +
        f'\n/-! The {len(rows)} machines of `decidability/data/{os.path.basename(path)}`, decided '
        'by the extent family with the classes of `maccert.py`. -/\n')
    print(f'{len(rows)} machines in {len(parts)} parts', file=sys.stderr)


def proved(path, budget=400000):
    """the theorems of the emitted modules, one machine a line, for the class run's proved="""
    rows = lpcert.pass_rows(path)
    ents = lpcert.entries(path)
    name = os.path.basename(path)
    print(f'# The machines of `{name}` as theorems for `enum emit … proved=`: the modules\n'
          f'# are those `maccert.py --emit decidability/data/{name} lean` writes, the theorems\n'
          f'# `Generated.{NS}.Part<p>.w<i>_decided`.')
    for j, g in enumerate(lpcert.groups([len(e) for e in ents], budget)):
        mod = f'Generated.{NS}.Part{j}'
        for i in g:
            r = f'{mod}.w{i + 1}'
            print('\t'.join([rows[i][0], f'Utmost.Extent.decide {r} {r}_cert {r}_check',
                             f'{r}_decided', mod]))


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--search':
        from multiprocessing import Pool
        rows = [tuple(l.split()[:2]) for l in open(args[1])
                if '_' in l.split()[0] and not l.startswith('#')]
        cap = float(args[3]) if len(args) > 3 else 70
        stages = tuple(args[4].split(',')) if len(args) > 4 else STAGES
        with Pool(int(args[2]) if len(args) > 2 else 4) as pool:
            for line in pool.imap_unordered(_search_safe, [(r, cap, stages) for r in rows], chunksize=1):
                print(line, flush=True)
    elif args and args[0] == '--emit':
        emit(args[1], args[2], int(args[3]) if len(args) > 3 else 400000)
    elif args and args[0] == '--proved':
        proved(args[1], int(args[2]) if len(args) > 2 else 400000)
    else:
        print(search((args[0], args[1])))
