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
from parents import P37, P73

LAYOUT = {name: (LY.L73, P73) for name in P73}
LAYOUT.update({name: (LY.L37, P37) for name in P37})
NAMES = {'(7, 3)': {1: '0', 2: '1'}, '(3, 7)': {3: 's', 4: 't', 5: 'S', 6: 'T'}}
SYMS = {'(7, 3)': (1, 2), '(3, 7)': (3, 4, 5, 6)}
RELABEL = {
    '(7, 3)': [{1: 1, 2: 2}, {1: 2, 2: 1}],
    '(3, 7)': [{3: 3, 4: 4, 5: 5, 6: 6}, {3: 4, 4: 3, 5: 6, 6: 5},
               {3: 4, 4: 3, 5: 5, 6: 6}, {3: 3, 4: 4, 5: 6, 6: 5}],
}

SCREEN = None
FULL = None


def observe(spec, L, insts, limit):
    tab, nst, nsym = tm.parse(spec)
    M = tm.Machine(tab, nst, nsym)
    allrecs, ends = [], []
    for c, w in insts:
        recs, end = LY.run(M, L, c, w, limit=limit)
        if end[0] == 'broken':
            return None, None, end, M.used_set()
        allrecs += recs
        ends.append(end)
    return allrecs, ends, None, M.used_set()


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
                want = f(cmd ^ cs, q.translate(tr))
                if want is None:
                    unk += 1
                elif want == q2.translate(tr):
                    ag += 1
                else:
                    bad.add(kf(cmd, q))
            hk = set()
            for e in ends:
                if e[0] == 'halt' and e[3] is not None:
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
    ap.add_argument('--out')
    ap.add_argument('--n', type=int, default=300)
    args = ap.parse_args()
    L, P = LAYOUT[args.parent]
    spec = P[args.parent]
    syms, names = SYMS[L.name], NAMES[L.name]
    screen = LY.instances(L, 7, 40, maxlog=3, wmax=6)
    full = LY.instances(L, 11, args.n)
    refs = {}
    for name, s in P.items():
        r, e, b, _ = observe(s, L, full, 60)
        refs[name] = RF.from_rules(IF.infer(r, e, syms), syms)
    refs.update(RF.ABSTRACT[L.name])
    kf_fine = dict(IF.keyfuns(syms))['c,q01']
    cands = neighbours(spec, args.two)
    print(f'{args.parent}: {spec}, {len(cands)} neighbours', file=sys.stderr)
    groups = defaultdict(list)
    broken = defaultdict(int)
    for n, edits in enumerate(cands):
        s = apply(spec, edits)
        r, e, b, _ = observe(s, L, screen, 30)
        if r is None:
            broken[b[1]] += 1
            continue
        r, e, b, used = observe(s, L, full, 60)
        if r is None:
            broken['full ' + b[1]] += 1
            continue
        res = IF.infer(r, e, syms)
        tab, nst, nsym = tm.parse(s)
        ninstr = sum(x is not None for x in tab)
        nhalt_ent = sum(x is None for x in tab)
        ends = defaultdict(int)
        for x in e:
            ends[x[0]] += 1
        key = IF.canon(res)
        groups[key].append((edits, s, dict(ends), len(used), ninstr, nhalt_ent, res, r, e))
        if n % 2000 == 0:
            print(f'  {n}/{len(cands)} groups {len(groups)}', file=sys.stderr)
    print(f'broken: {sum(broken.values())} {dict(broken)}', file=sys.stderr)
    report = []
    for key, members in groups.items():
        edits, s, ends, used, ninstr, nh, res, r, e = members[0]
        cmp = {}
        badcmd = any(not isinstance(x[0], int) for x in r)
        if res is not None and not badcmd:
            for name, ref in refs.items():
                cmp[name] = distance(r, e, ref, kf_fine, RELABEL[L.name])
        runaway_nonempty = any(x[0] == 'runaway' and x[3] for x in e)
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
        })
    for g in report:
        g['legit'] = g['halt_entries'] == 1 and not g['badcmd'] and not g['runaway_nonempty']
        g['best'] = min(((len(v[0]), len(v[5]), k) for k, v in g['dist'].items()), default=(99, 99, None))
    report.sort(key=lambda g: (not g['legit'], g['best'][:2], -g['size']))
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(report, f, indent=1)
    print(f'{len(report)} groups of survivors', file=sys.stderr)
    return report


if __name__ == '__main__':
    main()
