"""One- and two-entry neighbourhoods of the near-miss tables, sorted by the
queue system each neighbour runs.

    python3 nbhd.py PARENT [--two] [--out FILE]

For each neighbour: a screen (40 short instances; any instance on which the
tape stops being the layout drops it), then 300 instances of up to 60
commands, the rule table read off by infer.py, and the neighbours grouped by
that table. Each group is compared with the systems of every parent on the
same layout (their rule tables, read off the same way), up to swapping the
commands and the names of the queue cells.

Edits: --one is every entry changed to every other instruction or to the
halt; --two adds, for a parent without a halt, every pair (one entry the
halt, another entry anything), and for a parent with a halt, every move of
the halt (the halt entry made an instruction, another entry the halt).
"""
import argparse
import itertools
import json
import sys
from collections import defaultdict

import infer as IF
import refs as RF
import layouts as LY
import tm
from parents import P37, P73, P122, P44

LAYOUT = {name: (LY.L73, P73) for name in P73}
LAYOUT.update({name: (LY.L37, P37) for name in P37})
LAYOUT.update({name: (LY.L122, P122) for name in P122})
LAYOUT.update({name: (LY.L44, P44) for name in P44})
NAMES = {'(7, 3)': {1: '0', 2: '1'}, '(3, 7)': {3: 's', 4: 't', 5: 'S', 6: 'T'}, '(12, 2)': {0: '0', 1: '1'}, '(4, 4)': {1: '0', 2: '1'}}
SYMS = {'(7, 3)': (1, 2), '(3, 7)': (3, 4, 5, 6), '(12, 2)': (0, 1), '(4, 4)': (1, 2)}
RELABEL = {
    '(7, 3)': [{1: 1, 2: 2}, {1: 2, 2: 1}],
    '(3, 7)': [{3: 3, 4: 4, 5: 5, 6: 6}, {3: 4, 4: 3, 5: 6, 6: 5},
               {3: 4, 4: 3, 5: 5, 6: 6}, {3: 3, 4: 4, 5: 6, 6: 5}],
    '(12, 2)': [{0: 0, 1: 1}],
    '(4, 4)': [{1: 1, 2: 2}, {1: 2, 2: 1}],
}

UNIVERSAL = {'BQ', 'PQ', 'GT', 'FOLD', 'FH73', 'G37', 'X37', 'T37PQ', 'BQfront'} | {f'T{i:02d}' for i in range(22)}
SCREEN = None
FULL = None


def observe(spec, L, insts, limit):
    tab, nst, nsym = tm.parse(spec)
    M = tm.Machine(tab, nst, nsym)
    allrecs, ends, streams = [], [], []
    for c, w in insts:
        recs, end = LY.run(M, L, c, w, limit=limit)
        if end[0] == 'broken':
            return None, None, end, M.used_set()
        allrecs += recs
        ends.append(end)
        streams.append([x[0] for x in recs] + ([end[3]] if end[0] == 'halt' else []))
    observe.streams = streams
    return allrecs, ends, None, M.used_set()


def stream_vs(streams, ref):
    """'same' if every delivered command is the parent's, 'comp' if every one
    is its complement, else the fraction that are the same."""
    same = comp = n = 0
    for a, b in zip(streams, ref):
        for x, y in zip(a, b):
            n += 1
            same += x == y
            comp += isinstance(x, int) and isinstance(y, int) and x == 1 - y
    if n and same == n:
        return 'same'
    if n and comp == n:
        return 'comp'
    return round(same / n, 3) if n else 'none'


def swaps(spec):
    """The (4, 5) move: two entries exchange their writes, their next states or
    their whole instructions. For a table without a halt, each swap also
    with every entry made the halt (three edits)."""
    tab, nst, nsym = tm.parse(spec)
    n = len(tab)
    has_halt = any(e is None for e in tab)
    out = set()
    for i in range(n):
        for j in range(i + 1, n):
            a, b = tab[i], tab[j]
            if a is None or b is None:
                continue
            for na, nb in (((b[0], a[1], a[2]), (a[0], b[1], b[2])),
                           ((a[0], a[1], b[2]), (b[0], b[1], a[2])),
                           (b, a)):
                if na == a and nb == b:
                    continue
                e = ((i, na), (j, nb))
                if has_halt:
                    out.add(e)
                else:
                    for h in range(n):
                        if h not in (i, j):
                            out.add(e + ((h, None),))
    return sorted(out, key=str)


def neighbours(spec, two):
    tab, nst, nsym = tm.parse(spec)
    acts = tm.actions(nst, nsym)
    has_halt = any(e is None for e in tab)
    n = len(tab)
    out = []
    for i in range(n):
        for a in acts + [None]:
            if a != tab[i]:
                out.append(((i, a),))
    if two:
        if not has_halt:
            for i in range(n):
                for j in range(n):
                    if j == i:
                        continue
                    for a in acts:
                        if a != tab[j]:
                            out.append(((i, None), (j, a)))
        else:
            h = [i for i in range(n) if tab[i] is None]
            for hi in h:
                for a in acts:
                    for j in range(n):
                        if j != hi and tab[j] is not None:
                            out.append(((hi, a), (j, None)))
    return out


def apply(spec, edits):
    tab, nst, nsym = tm.parse(spec)
    tab = list(tab)
    for i, a in edits:
        tab[i] = a
    return tm.fmt(tab, nst, nsym)


def ename(edits, nsym):
    s = []
    for i, a in edits:
        q, x = divmod(i, nsym)
        v = '---' if a is None else f'{a[0]}{"R" if a[1] > 0 else "L"}{chr(65 + a[2])}'
        s.append(f'({chr(65 + q)},{x})={v}')
    return ' '.join(s)


def distance(recs, ends, f, kf, relabels):
    """Agreement of the records with reference function f, at best over
    command swaps and relabelings of the cells: (keys where they differ,
    records agreeing, records the reference says nothing about, cmd swap,
    relabeling, halt keys where the reference goes on)."""
    best = None
    for cs in (0, 1):
        for ri, pi in enumerate(relabels):
            tr = bytes.maketrans(bytes(pi.keys()), bytes(pi.values()))
            bad, ag, unk = set(), 0, 0
            for cmd, q, q2 in recs:
                if not isinstance(cmd, int):
                    bad.add(str(cmd))
                    continue
                want = f(cmd ^ cs, q.translate(tr))
                if want is None:
                    unk += 1
                elif want == q2.translate(tr):
                    ag += 1
                else:
                    bad.add(kf(cmd, q))
            hk = set()
            for e in ends:
                if e[0] == 'halt' and isinstance(e[3], int):
                    want = f(e[3] ^ cs, e[4].translate(tr))
                    if want not in (None, 'halt'):
                        hk.add(kf(e[3], e[4]))
            score = (-len(bad), ag)
            if best is None or score > best[0]:
                best = (score, (sorted(map(str, bad)), ag, unk, cs, ri, sorted(map(str, hk))))
    return best[1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('parent')
    ap.add_argument('--two', action='store_true')
    ap.add_argument('--swaps', action='store_true')
    ap.add_argument('--union', help='comma-separated parents on the same layout; neighbours of all, deduplicated')
    ap.add_argument('--spaced', help='a,b: spaced words only (every cell a followed by b), for Grill Tag')
    ap.add_argument('--discipline', action='store_true', help="parity queue: programs in upstream's discipline only (discipline.py)")
    ap.add_argument('--shard', default='0/1', help='i/n: only every n-th neighbour from the i-th')
    ap.add_argument('--out')
    ap.add_argument('--n', type=int, default=300)
    args = ap.parse_args()
    L, P = LAYOUT[args.parent]
    spec = P[args.parent]
    syms, names = SYMS[L.name], NAMES[L.name]
    screen = LY.instances(L, 7, 40, maxlog=3, wmax=6)
    full = LY.instances(L, 11, args.n)
    if args.discipline:
        import random
        import discipline as DS
        rng = random.Random(17)
        progs = DS.programs(L, spec, rng, want=170)
        screen = [(c, DS.words(L, rng, rng.randint(2, 6))) for c in progs[:40]]
        full = [(c, DS.words(L, rng, rng.randint(3, 14))) for c in (progs * 3)[:args.n]]
    if args.spaced:
        import random
        from spaced import spaced_word
        a, b = map(int, args.spaced.split(','))
        rng = random.Random(13)
        screen = [(c, spaced_word(rng, len(w), a, b, L.name == '(3, 7)')) for c, w in screen]
        full = [(c, spaced_word(rng, len(w), a, b, L.name == '(3, 7)')) for c, w in full]
    observe(spec, L, full, 60)
    parent_streams = observe.streams
    refs = {}
    for name, s in P.items():
        r, e, b, _ = observe(s, L, full, 60)
        res = IF.infer(r, e, syms)
        if res is not None:
            refs[name] = RF.from_rules(res, syms)
        else:
            # not local (IPQ44 integrates the queue): look the parent's own records up
            table = {(cmd, q): q2 for cmd, q, q2 in r}
            refs[name] = lambda cmd, q, table=table: table.get((cmd, q))
    refs.update(RF.ABSTRACT[L.name])
    kf_fine = dict(IF.keyfuns(syms))['c,q01']
    if args.union:
        seen, cands = set(), []
        for pn in args.union.split(','):
            for ed in (swaps(P[pn]) if args.swaps else neighbours(P[pn], args.two)):
                t = apply(P[pn], ed)
                if t not in seen and t not in P.values():
                    seen.add(t)
                    cands.append((pn, ed))
    else:
        cands = [(args.parent, ed) for ed in (swaps(spec) if args.swaps else neighbours(spec, args.two))]
    si, sn = map(int, args.shard.split('/'))
    cands = cands[si::sn]
    print(f'{args.parent}: {spec}, {len(cands)} neighbours', file=sys.stderr)
    groups = defaultdict(list)
    broken = defaultdict(int)
    done = set()
    log = None
    if args.out:
        import os
        jl = args.out + 'l'
        if os.path.exists(jl):
            with open(jl) as f:
                for line in f:
                    done.add(json.loads(line)['n'])
        log = open(jl, 'a')
    for n, (pn, edits) in enumerate(cands):
        if n in done:
            continue
        s = apply(P[pn], edits)
        r, e, b, _ = observe(s, L, screen, 30)
        if r is None:
            broken[b[1]] += 1
            if log:
                log.write(json.dumps({'n': n, 'broken': b[1]}) + '\n')
            continue
        r, e, b, used = observe(s, L, full, 60)
        if r is None:
            broken['full ' + b[1]] += 1
            if log:
                log.write(json.dumps({'n': n, 'broken': 'full ' + b[1]}) + '\n')
            continue
        res = IF.infer(r, e, syms)
        tab, nst, nsym = tm.parse(s)
        ninstr = sum(x is not None for x in tab)
        nhalt_ent = sum(x is None for x in tab)
        ends = defaultdict(int)
        for x in e:
            ends[x[0]] += 1
        key = IF.canon(res) if res is not None else ('nonlocal', hash((tuple(r[:400]), tuple(map(str, e)))))
        sv = stream_vs(observe.streams, parent_streams)
        hq = max((len(x[4]) for x in e if x[0] == 'halt'), default=-1)
        groups[(key, sv if isinstance(sv, str) else 'other')].append(
            (edits, s, dict(ends), len(used), ninstr, nhalt_ent, res, r, e, sv, hq))
        if log:
            log.write(json.dumps({'n': n, 'parent': pn, 'table': s, 'system': IF.show(res, names), 'stream': str(sv),
                                  'ends': dict(ends), 'hq': hq}) + '\n')
            log.flush()
        if n % 2000 == 0:
            print(f'  {n}/{len(cands)} groups {len(groups)}', file=sys.stderr)
    print(f'broken: {sum(broken.values())} {dict(broken)}', file=sys.stderr)
    report = []
    for key, members in groups.items():
        edits, s, ends, used, ninstr, nh, res, r, e, sv, hq = members[0]
        cmp = {}
        badcmd = any(not isinstance(x[0], int) for x in r) or any(
            x[0] in ('halt', 'runaway') and not isinstance(x[3 if x[0] == 'halt' else 2], (int, type(None))) for x in e)
        if res is not None and not badcmd:
            for name, ref in refs.items():
                cmp[name] = distance(r, e, ref, kf_fine, RELABEL[L.name])
        # a runaway from a queue of one raw cell is the end of the queue: on the
        # (3, 7) layout that cell is the gate (the gate alone, or the last letter)
        runaway_nonempty = any(x[0] == 'runaway' and len(x[3]) > (1 if L.name == '(3, 7)' else 0) for x in e)
        halts = sum(m[2].get('halt', 0) + m[2].get('empty-halt', 0) for m in members[:1])
        report.append({
            'size': len(members),
            'example': s,
            'edits': [ename(m[0], L.nsym) for m in members[:6]],
            'ends': ends,
            'used': used,
            'instr': ninstr,
            'halt_entries': nh,
            'system': IF.show(res, names),
            'dist': {k: v for k, v in cmp.items() if len(v[0]) <= 2},
            'halts': halts,
            'badcmd': badcmd,
            'runaway_nonempty': runaway_nonempty,
            'stream': sv,
            'halt_qlen_max': max(m[10] for m in members),
            'halt_qlen_min': min(m[10] for m in members),
        })
    for g in report:
        g['legit'] = (g['halt_entries'] == 1 and not g['badcmd'] and not g['runaway_nonempty']
                      and g['stream'] in ('same', 'comp'))
        g['best'] = min(((len(v[0]), len(v[5]), k) for k, v in g['dist'].items()), default=(99, 99, None))
        g['best_univ'] = min(((len(v[0]), len(v[5]), k) for k, v in g['dist'].items() if k in UNIVERSAL),
                             default=(99, 99, None))
        # a hit: legit, a universal system on every record, halts only on short queues
        nh = g['ends'].get('halt', 0) + g['ends'].get('empty-halt', 0)
        g['hit'] = g['legit'] and g['best_univ'][0] == 0 and nh > 0 and g['halt_qlen_max'] <= 2
        hq = g['halt_qlen_max'] if nh else 10 ** 6
        report.sort  # (sorted below)
        g['_sort'] = (not g['hit'], not g['legit'], g['best_univ'][0] > 0, hq, g['best_univ'][:2], -g['size'])
    report.sort(key=lambda g: g.pop('_sort'))
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(report, f, indent=1)
    print(f'{len(report)} groups of survivors', file=sys.stderr)
    return report


if __name__ == '__main__':
    main()
