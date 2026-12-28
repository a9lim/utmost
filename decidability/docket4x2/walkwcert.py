#!/usr/bin/env python3
"""Certificates of the ranked walk family for lean/Utmost/WalkW.lean (WalkW.Cert), from walkw.py.

Notes: ../targets/4x2-walk-precision.md. For a machine, a side (L: visits to the left; R: the
certificate is for the mirror image), K, the translated-cycler window W and walkw.py's clip D,
this recomputes walkw.py's analysis and emits what the kernel needs:
  base    Walk.Cert's escapes, translated cyclers, tails (with their fuel) and glider, as
          walkcert.py computes them; its table and nodes are empty (WalkW does not read them)
  table   the K-prefix least fixpoint with a bound on each outcome (none: unbounded),
          restricted to the keys WalkW.procOK, the walk and the keys themselves look up
  nodes   the walk nodes outside the glider, each with a level (its strongly connected part,
          numbered so that edges between parts go down) and a potential (within a part, the
          longest-path distance with edge weights scale * d + 1, turned around)
  scale   the number of nodes outside the glider, plus one
Usage: python3 walkwcert.py SPEC SIDE K [W [D]]       (the Lean literal)
       python3 walkwcert.py --test FILE                 (a scratch module; lines SPEC SIDE K [W [D]])
       python3 walkwcert.py --emit FILE LEANROOT [CHUNK] (a pass list, machine side K new W D, as
           LEANROOT/Generated/WalkW/Part<i>.lean for `lake build WalkWBatch`)
"""
import sys, os
from walkabs import table, mirror, left_forever
from walkref import tc_tail_set
import walkw
from walkcert import tail_runs, lean_tm, code, lean_bt

def cert(spec, side, K, W=8, D=20):
    sp = mirror(spec) if side == 'R' else spec
    T, m = table(sp)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    found = {}
    R, base = tc_tail_set(T, lent, W=W, found=found)
    assert R is not None, base
    g = walkw.analyze(sp, K, D, out=lambda s: None, tails=lambda T_, l_: (R, base), ret=True)
    assert isinstance(g, dict), g
    S, succ, G, nodes, comp, E, N = g['S'], g['succ'], g['G'], g['nodes'], g['comp'], g['E'], g['N']
    INF = D + 1
    # potentials: per strongly connected part, longest paths with weights N d + 1
    dist = {i: 0 for i in range(len(nodes))}
    inner = [(a, b, d) for a, b, d in E if comp[a] == comp[b]]
    assert all(d < INF for a, b, d in inner)
    for it in range(len(nodes) + 2):
        upd = False
        for a, b, d in inner:
            if dist[a] + d * N + 1 > dist[b]: dist[b] = dist[a] + d * N + 1; upd = True
        if not upd: break
    assert not upd
    top = {}
    for i in range(len(nodes)): top[comp[i]] = max(top.get(comp[i], 0), dist[i])
    for a, b, d in E:
        assert comp[b] < comp[a] or (comp[a] == comp[b] and dist[a] + N * d < dist[b])
    nd = [(nodes[i], comp[i], top[comp[i]] - dist[i]) for i in range(len(nodes))]
    # keys
    def looks(q, x, rest):
        out = set(); todo = [(q, x, rest)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, r1 = st
            a = T[(q1, x1)]
            if a is None or a[1] == 'R': continue
            w, _, q2 = a
            out.add((q2, r1))
            for o in S[(q2, r1)]:
                if o is None or o == 'E': continue
                todo.append((o[0], w, o[1]))
        return out
    heads = lambda p: [(p[0], p[1:])] if p else [(0, ()), (1, ())]
    need = set(); todo = []
    def add(ks):
        for k in ks:
            if k not in need: need.add(k); todo.append(k)
    for q in range(m):
        for x in (0, 1): add(looks(q, x, ()))
    for u in succ: add(looks(u[0], 0, u[1]))
    while todo:
        q, p = todo.pop()
        for x, rest in heads(p): add(looks(q, x, rest))
    # the fuel: refs from every place WalkW looks, below m * n + 1
    memo = {}
    def pd(q, x, p, stack=()):
        a = T[(q, x)]
        if a is None or a[1] == 'R': return 0
        if (q, x, p) not in memo:
            assert (q, x, p) not in stack, 'a cell process read through the table has a cycle'
            w, _, q2 = a
            memo[(q, x, p)] = 1 + max([pd(o[0], w, o[1], stack + ((q, x, p),))
                                       for o in S[(q2, p)] if o is not None and o != 'E'] + [0])
        return memo[(q, x, p)]
    pdepth = max([pd(q, x, ()) for q in range(m) for x in (0, 1)] +
                 [pd(u[0], 0, u[1]) for u in succ] +
                 [pd(q, x, rest) for (q, p) in need for x, rest in heads(p)])
    assert pdepth < 2 * m, 'cell process deeper than the fuel'
    tab = {k: sorted(((o, (None if d >= INF else d)) for o, d in S[k].items() if o != 'E'),
                     key=lambda e: (e[0] is not None, e[0] or (0, ()))) for k in need}
    tcs = sorted((q, P, f) for (q, P), f in found.items())
    return dict(spec=spec, side=side, K=K, m=m, esc=[q for q in range(m) if left_forever(T, q)],
                tcs=tcs, tails=sorted(R, key=lambda t: (len(t), t)),
                bfuel=tail_runs(T, lent, R, [(q, P) for q, P, f in tcs]) + 1,
                table=tab, glider=sorted(G, key=lambda u: (u[0], len(u[1]), u[1])),
                nodes=nd, scale=N, pdepth=pdepth, walk=len(succ))

def lean_cert(c, name):
    m = c['m']
    w = lambda p: '[' + ', '.join(map(str, p)) + ']'
    o = lambda x: 'none' if x is None else f'some ({x[0]}, {w(x[1])})'
    oc = lambda x: 0 if x is None else code(x[0], x[1], m) + 1
    dd = lambda d: 'none' if d is None else (f'some {d}' if d >= 0 else f'some ({d})')
    def outs(v):
        t = lean_bt(sorted((oc(x), f'({o(x)}, {dd(d)})') for x, d in v), 0)
        return ' '.join(x.strip() for x in t)
    tab = sorted((code(q, p, m), f'({q}, {w(p)}, ' + (lambda t: t if t == '.leaf' else '(' + t + ')')(outs(v)) + ')')
                 for (q, p), v in c['table'].items())
    gl = sorted((code(q, p, m), f'({q}, {w(p)})') for q, p in c['glider'])
    nd = sorted((code(q, p, m), f'({q}, {w(p)}, {l}, {f})') for (q, p), l, f in c['nodes'])
    lines = [f'def {name}_base : Walk.Cert 4 2 where',
             f'  mirror := {"true" if c["side"] == "R" else "false"}',
             f'  K := {c["K"]}',
             f'  esc := {w(c["esc"])}',
             '  tcs := [' + ', '.join(f'({q}, {w(P)}, {f})' for q, P, f in c['tcs']) + ']',
             f'  bfuel := {c["bfuel"]}',
             '  tails := [' + ', '.join(w(t) for t in c['tails']) + ']',
             '  table := .leaf']
    t = lean_bt(gl, 2)
    lines.append('  glider := ' + t[0]); lines += t[1:]
    lines.append('  nodes := .leaf')
    lines += ['', f'def {name} : WalkW.Cert 4 2 where', f'  base := {name}_base']
    for field, items in (('table', tab), ('nodes', nd)):
        t = lean_bt(items, 2)
        lines.append(f'  {field} := ' + t[0]); lines += t[1:]
    lines.append(f'  scale := {c["scale"]}')
    return '\n'.join(lines)

def lean_entry(spec, side, K, name, W=8, D=20):
    return '\n\n'.join([
        lean_tm(spec, name), lean_cert(cert(spec, side, K, W, D), name + '_cert'),
        f'theorem {name}_check : WalkW.check {name} {name}_cert = true := by decide +kernel',
        f'theorem {name}_decided : MachineDecidedBy {name} (WalkW.decide {name} {name}_cert {name}_check) :=\n'
        f'  WalkW.decided {name}_check']) + '\n'

def lean_module(ns, rows, doc):
    out = ['import Utmost.WalkW', '', '/-!', doc, '-/', '', 'set_option maxRecDepth 100000',
           'set_option maxHeartbeats 0', '', f'namespace {ns}', '', 'open Utmost', '']
    for name, spec, side, K, W, D in rows:
        out.append(lean_entry(spec, side, K, name, W, D))
    out.append(f'end {ns}')
    return '\n'.join(out) + '\n'

def pass_rows(path):
    rows = []
    for line in open(path):
        f = line.rstrip('\n').split('\t')
        if f[0] != 'machine':
            rows.append((f[0], f[1], int(f[2]), f[3] == 'new', int(f[4]), int(f[5])))
    return rows

if __name__ == '__main__':
    if sys.argv[1] == '--test':
        rows = []
        for i, l in enumerate(open(sys.argv[2]).read().splitlines()):
            f = l.split()
            rows.append((f'm{i}', f[0], f[1], int(f[2]), int(f[3]) if len(f) > 3 else 8,
                         int(f[4]) if len(f) > 4 else 20))
        print(lean_module('WalkWTest', rows, 'Scratch checks.'), end='')
    elif sys.argv[1] == '--emit':
        path, root = sys.argv[2], sys.argv[3]
        chunk = int(sys.argv[4]) if len(sys.argv) > 4 else 20
        rows = pass_rows(path)
        name = '`decidability/data/%s`' % os.path.basename(path)
        os.makedirs(os.path.join(root, 'Generated', 'WalkW'), exist_ok=True)
        parts = []
        for j in range(0, len(rows), chunk):
            part = f'Part{j // chunk}'
            parts.append(part)
            doc = (f'Emitted by `decidability/docket4x2/walkwcert.py --emit` from rows {j + 1} to '
                   f'{min(j + chunk, len(rows))} of {name}: the ranked walk family\n'
                   'decides each machine, its certificate checked in the kernel.')
            body = lean_module(f'Generated.WalkW.{part}',
                               [(f'v{j + i + 1}', spec, side, K, W, D)
                                for i, (spec, side, K, _, W, D) in enumerate(rows[j:j + chunk])], doc)
            open(os.path.join(root, 'Generated', 'WalkW', part + '.lean'), 'w').write(body)
        open(os.path.join(root, 'Generated', 'WalkW.lean'), 'w').write(
            ''.join(f'import Generated.WalkW.{p}\n' for p in parts) +
            f'\n/-! The {len(rows)} machines of {name}, decided by the ranked walk family. -/\n')
        print(f'{len(rows)} machines in {len(parts)} parts', file=sys.stderr)
    else:
        a = sys.argv[1:]
        print(lean_cert(cert(a[0], a[1], int(a[2]), *map(int, a[3:5])), 'cert'))
