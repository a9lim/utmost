#!/usr/bin/env python3
"""Certificates of the walk family for lean/Utmost/Walk.lean (Walk.Cert), from walkabs.py.

Notes: ../targets/4x2-walk.md. For a machine and a side (L: visits to the left; R: to the
right, so the certificate is for the mirror image) and a K, this recomputes what walkabs.py
checks and emits what the kernel needs:
  esc     the states whose moves on blanks go left for ever
  tails   the tail set, with the fuel the kernel's simulation of a visit on a tail needs
  table   the K-prefix least fixpoint with halts kept and escapes dropped, restricted to the
          keys the walk over blanks and the cell processes from the empty prefix look up
          (and the keys those look up); Walk.procOK reads every cell process through it, so
          V and W need no rank (walkref.py, ../targets/4x2-remaining.md)
  glider  the glider, and the other walk nodes with their depth to it or to an end
Table, glider, nodes and each key's outcomes go out as balanced search trees (Walk.BT)
numbered by Walk.code; the kernel's lookups are then logarithmic (with linear lists the
largest certificates took seconds to minutes and gigabytes each).
A fifth column W in a pass list (or a fourth argument) takes translated cyclers with W cells
behind the head as escapes (tcs; walkref.py tc_tail_set). A sixth and seventh, CAP and STEPS
(default 64 and 5000), bound the tail set and each simulated visit on a tail
(../data/4x2-walkV-pass.tsv, ../targets/4x2-blocks.md).
Usage: python3 walkcert.py SPEC SIDE K [W [CAP STEPS]]  (the Lean literal)
       python3 walkcert.py --stats FILE [N]       (sizes for the first N rows of a pass list)
       python3 walkcert.py --test 'SPEC SIDE K'.. (a scratch module; or a .txt of such lines)
       python3 walkcert.py --emit FILE[,FILE..] LEANROOT [CHUNK]
           (the pass lists, one after the other, as LEANROOT/Generated/Walk/Part<i>.lean,
           CHUNK machines each, for `lake build WalkBatch`; the lists are
           ../data/4x2-walk-pass.tsv and ../data/4x2-walkref-pass.tsv)
"""
import sys, itertools
from walkabs import table, mirror, left_forever, tail_set
from walkref import tc_tail_set

def tail_runs(T, lent, R, tcs=(), steps=5000):
    """steps the simulation of each visit on each tail needs, as Walk.bsim counts them: it
    stops at an escape (Walk.escB), a state whose moves on blanks go left for ever or a
    translated cycler of tcs, on a blank with only blanks deeper"""
    worst = 0
    for u in R:
        for q0 in lent:
            tape = list(u) + [0] * 4; pos = 0; q = q0
            for k in range(steps):
                if pos >= len(tape): tape += [0] * 16
                if tape[pos] == 0 and all(x == 0 for x in tape[pos:]):
                    if left_forever(T, q): break
                    above = tape[:pos][::-1]
                    if any(q == tq and len(P) <= len(above) and tuple(above[:len(P)]) == P for tq, P in tcs):
                        break
                a = T[(q, tape[pos])]
                if a is None: break
                tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
                if pos < 0: break
            else:
                raise AssertionError('a visit on a tail does not end')
            worst = max(worst, k + 1)
    return worst

def cert(spec, side, K, W=0, cap=64, steps=5000):
    """W > 0: translated cyclers with W cells behind the head count as escapes; cap and steps
    bound the tails and each visit on one"""
    sp = mirror(spec) if side == 'R' else spec
    T, m = table(sp)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    found = {}
    R, base = tc_tail_set(T, lent, W=W, found=found, cap=cap, steps=steps) if W else tail_set(T, lent)
    assert R is not None, base
    tr = lambda p: p[:K]
    WORDS = [p for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
    S = {(q, p): set() for q in lent for p in WORDS}
    for q in lent: S[(q, ())] |= base[q]
    heads = lambda p: [(p[0], p[1:])] if p else [(0, ()), (1, ())]
    def proc(q, x, rest, refs=None):
        res = set(); todo = [(q, x, rest)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, r1 = st
            a = T[(q1, x1)]
            if a is None: res.add(None); continue
            w, d, q2 = a
            if d == 'R': res.add((q2, tr((w,) + r1))); continue
            if refs is not None: refs.add((q2, tr(r1)))
            for o in S[(q2, tr(r1))]:
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    changed = True
    while changed:
        changed = False
        for (q, p) in S:
            new = set()
            for x, rest in heads(p): new |= proc(q, x, rest)
            if not new <= S[(q, p)]: S[(q, p)] |= new; changed = True
    starts = [(q, ()) for q in rent]
    succ = {}; todo = list(starts); seen = set(starts)
    while todo:
        u = todo.pop()
        succ[u] = proc(u[0], 0, u[1])
        for v in succ[u]:
            if v is None or v == 'E' or v in seen: continue
            seen.add(v); todo.append(v)
    G = set(succ); changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succ[u]):
                G.discard(u); changed = True
    depth = {}
    def dp(u, stack=()):
        if u in G: return 0
        if u not in depth:
            assert u not in stack, 'cycle outside the glider'
            depth[u] = 1 + max([dp(v, stack + (u,)) for v in succ[u] if v is not None and v != 'E'] + [0])
        return depth[u]
    for s in starts: dp(s)
    # Walk.procOK: the cell process from every (q, x) on the empty prefix, read through the
    # table, ends within the fuel m * n + 1 (Walk.refs fails at fuel 0)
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
    pdepth = max(pd(q, x, ()) for q in range(m) for x in (0, 1))
    assert pdepth < 2 * m, 'cell process deeper than the fuel'
    # keys: what proc looks up from every walk node, closed under the table's own lookups
    need = set(); todo = []
    def add(refs):
        for k in refs:
            if k not in need: need.add(k); todo.append(k)
    for u in succ:
        refs = set(); proc(u[0], 0, u[1], refs); add(refs)
    for q in range(m):
        for x in (0, 1):
            refs = set(); proc(q, x, (), refs); add(refs)
    while todo:
        q, p = todo.pop()
        for x, rest in heads(p):
            refs = set(); proc(q, x, rest, refs); add(refs)
    tab = {k: sorted((o for o in S[k] if o != 'E'), key=lambda o: (o is not None, o or (0, ()))) for k in need}
    esc = [q for q in range(m) if left_forever(T, q)]
    nodes = sorted((u for u in depth), key=lambda u: (depth[u], u))
    tcs = sorted((q, P, f) for (q, P), f in found.items())
    return dict(spec=spec, side=side, K=K, m=m, esc=esc, pdepth=pdepth, tcs=tcs,
                tails=sorted(R, key=lambda t: (len(t), t)),
                bfuel=tail_runs(T, lent, R, [(q, P) for q, P, f in tcs], steps=steps) + 1,
                table=tab, glider=sorted(G, key=lambda u: (u[0], len(u[1]), u[1])),
                nodes=[(u, depth[u]) for u in nodes], walk=len(succ))

def lean_tm(spec, name):
    """the machine as `utmost lean` writes it"""
    rows = spec.split('_')
    lines = [f'/-- Standard-format TM ({len(rows)}, 2): `{spec}` -/',
             f'def {name} : Utmost.TM {len(rows)} 2 where',
             '  trans q s := match q.val, s.val with']
    for q, row in enumerate(rows):
        for x in range(2):
            a = row[3 * x:3 * x + 3]
            if a[0] == '-':
                lines.append(f'  | {q}, {x} => .halt')
            else:
                lines.append(f'  | {q}, {x} => .step ⟨{a[0]}, by omega⟩ .{a[1]} ⟨{ord(a[2]) - 65}, by omega⟩')
    lines.append('  | _, _ => .halt')
    return '\n'.join(lines)

def code(q, p, m, n=2):
    """Walk.code: a number for a state and a word"""
    return sum((x + 1) * (n + 1) ** i for i, x in enumerate(p)) * m + q

def lean_bt(items, ind):
    """a balanced Walk.BT over (code, entry) pairs sorted by code, as lines; the first line
    goes after whatever precedes it, the rest carry their indentation"""
    if not items: return ['.leaf']
    i = len(items) // 2
    k, e = items[i]
    if len(items) == 1: return [f'.node .leaf {k} {e} .leaf']
    pad = ' ' * (ind + 2)
    out = ['.node']
    for j, part in enumerate((items[:i], None, items[i + 1:])):
        if part is None: out.append(pad + f'{k} {e}'); continue
        t = lean_bt(part, ind + 3)
        if t == ['.leaf']: out.append(pad + '.leaf'); continue
        out.append(pad + '(' + t[0]); out += t[1:]; out[-1] += ')'
    return out

def lean_cert(c, name):
    m = c['m']
    w = lambda p: '[' + ', '.join(map(str, p)) + ']'
    o = lambda x: 'none' if x is None else f'some ({x[0]}, {w(x[1])})'
    oc = lambda x: 0 if x is None else code(x[0], x[1], m) + 1
    def outs(v):
        t = lean_bt(sorted((oc(x), o(x) if x is None else '(' + o(x) + ')') for x in v), 0)
        return ' '.join(x.strip() for x in t)
    tab = sorted((code(q, p, m), f'({q}, {w(p)}, ' + (lambda t: t if t == '.leaf' else '(' + t + ')')(outs(v)) + ')')
                 for (q, p), v in c['table'].items())
    gl = sorted((code(q, p, m), f'({q}, {w(p)})') for q, p in c['glider'])
    nd = sorted((code(q, p, m), f'({q}, {w(p)}, {d})') for (q, p), d in c['nodes'])
    lines = [f'def {name} : Walk.Cert 4 2 where',
             f'  mirror := {"true" if c["side"] == "R" else "false"}',
             f'  K := {c["K"]}',
             f'  esc := {w(c["esc"])}',
             '  tcs := [' + ', '.join(f'({q}, {w(P)}, {f})' for q, P, f in c['tcs']) + ']',
             f'  bfuel := {c["bfuel"]}',
             '  tails := [' + ', '.join(w(t) for t in c['tails']) + ']']
    for field, items in (('table', tab), ('glider', gl), ('nodes', nd)):
        t = lean_bt(items, 2)
        lines.append(f'  {field} := ' + t[0]); lines += t[1:]
    return '\n'.join(lines)

def lean_entry(spec, side, K, name, W=0, cap=64, steps=5000):
    """a machine, its certificate, the kernel's check, and the theorem"""
    return '\n\n'.join([
        lean_tm(spec, name), lean_cert(cert(spec, side, K, W, cap, steps), name + '_cert'),
        f'theorem {name}_check : Walk.check {name} {name}_cert = true := by decide +kernel',
        f'theorem {name}_decided : MachineDecidedBy {name} (Walk.decide {name} {name}_cert {name}_check) :=\n'
        f'  Walk.decided {name}_check']) + '\n'

def lean_module(ns, rows, doc):
    """rows: (name, spec, side, K)"""
    out = ['import Utmost.Walk', '', '/-!', doc, '-/', '', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
           f'namespace {ns}', '', 'open Utmost', '']
    for name, spec, side, K, *rest in rows:
        out.append(lean_entry(spec, side, K, name, *rest))
    out.append(f'end {ns}')
    return '\n'.join(out) + '\n'

def pass_rows(path):
    rows = []
    for line in open(path):
        f = line.rstrip('\n').split('\t')
        if f[0] != 'machine':
            rows.append((f[0], f[1], int(f[2]), f[3] == 'new', int(f[4]) if len(f) > 4 and f[4] else 0,
                         int(f[5]) if len(f) > 5 and f[5] else 64, int(f[6]) if len(f) > 6 and f[6] else 5000))
    return rows

if __name__ == '__main__':
    if sys.argv[1] == '--stats':
        N = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
        for i, (spec, side, K, new, W, cap, steps) in enumerate(pass_rows(sys.argv[2])):
            if i >= N: break
            c = cert(spec, side, K, W, cap, steps)
            print(spec, side, K, 'new' if new else '-', 'tails', len(c['tails']), 'bfuel', c['bfuel'],
                  'keys', len(c['table']), 'outs', sum(len(v) for v in c['table'].values()),
                  'G', len(c['glider']), 'nodes', len(c['nodes']), 'pdepth', c['pdepth'], 'tcs', len(c['tcs']), flush=True)
    elif sys.argv[1] == '--test':
        # a scratch module checking machines given as 'SPEC SIDE K', or a .txt file of such lines
        lines = open(sys.argv[2]).read().splitlines() if sys.argv[2].endswith('.txt') else sys.argv[2:]
        rows = [(f'm{i}', *(lambda f: (f[0], f[1], int(f[2]), *map(int, f[3:6])))(l.split()))
                for i, l in enumerate(lines)]
        print(lean_module('WalkTest', rows, 'Scratch checks.'), end='')
    elif sys.argv[1] == '--emit':
        # the whole pass list as Lean modules under LEANROOT/Generated/Walk/, CHUNK machines each
        import os
        paths, root = sys.argv[2].split(','), sys.argv[3]
        chunk = int(sys.argv[4]) if len(sys.argv) > 4 else 50
        rows = [r for path in paths for r in pass_rows(path)]
        names = ' and '.join('`decidability/data/%s`' % os.path.basename(path) for path in paths)
        os.makedirs(os.path.join(root, 'Generated', 'Walk'), exist_ok=True)
        parts = []
        for j in range(0, len(rows), chunk):
            part = f'Part{j // chunk}'
            parts.append(part)
            doc = (f'Emitted by `decidability/docket4x2/walkcert.py --emit` from rows {j + 1} to '
                   f'{min(j + chunk, len(rows))} of {names}: the walk family\n'
                   'decides each machine, its certificate checked in the kernel.')
            body = lean_module(f'Generated.Walk.{part}',
                               [(f'w{j + i + 1}', spec, side, K, W, cap, steps)
                                for i, (spec, side, K, _, W, cap, steps) in enumerate(rows[j:j + chunk])],
                               doc)
            open(os.path.join(root, 'Generated', 'Walk', part + '.lean'), 'w').write(body)
        open(os.path.join(root, 'Generated', 'Walk.lean'), 'w').write(
            ''.join(f'import Generated.Walk.{p}\n' for p in parts) +
            f'\n/-! The {len(rows)} machines of {names}, decided by the walk family. -/\n')
        print(f'{len(rows)} machines in {len(parts)} parts', file=sys.stderr)
    else:
        print(lean_cert(cert(sys.argv[1], sys.argv[2], int(sys.argv[3]), *map(int, sys.argv[4:7])), 'cert'))
