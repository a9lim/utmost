# Zigzag 6 (---0LB_1LC1RD_1LA1LC_1RB0RB): the table of lean/Decidability/M4N2/Docket/Zigzag6.lean.
# The abstraction of zigzag6abs.py with halting outcomes dropped (a halt needs no covering),
# restricted to the keys the Phi graph from the unknown word demands. Notes: ../targets/4x2-zigzag6.md
# Usage: python3 zigzag6lean.py [K]   (prints the Lean literal of `table`)
import itertools, sys
K = int(sys.argv[1]) if len(sys.argv) > 1 else 7
def trunc(p): return p[:K]
WORDS = [p for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
S = {(q, p): set() for q in 'ABC' for p in WORDS}
def get(q, p): return S[(q, trunc(p))]
def heads(p): return [(p[0], p[1:])] if p else [(0, ()), (1, ())]
def flip(r):
    s, v = r
    return ('B', trunc((0,) + v)) if s == 'D' else ('D', trunc((1,) + v))
def step(q, p, refs=None):
    out = set()
    for x, rest in heads(p):
        if q == 'A':
            if x == 0: continue
            if refs is not None: refs.add(('B', rest))
            for s, v in get('B', rest):
                if s == 'D': out.add(('B', trunc((1,) + v))); continue
                if refs is not None: refs.add(('C', v))
                out |= {flip(r) for r in get('C', v)}
        elif q == 'B':
            if x == 1: out.add(('D', trunc((1,) + rest))); continue
            if refs is not None: refs.add(('C', rest))
            out |= {flip(r) for r in get('C', rest)}
        else:
            sub = 'A' if x == 0 else 'C'
            if refs is not None: refs.add((sub, rest))
            out |= {flip(r) for r in get(sub, rest)}
    return out
changed = True
while changed:
    changed = False
    for key in S:
        new = step(*key)
        if not new <= S[key]: S[key] |= new; changed = True
def Phi(p):
    return {trunc((0,) + v) if s == 'D' else trunc((1, 1) + v) for s, v in get('C', p)}
glide = lambda p: p[:3] == (0, 1, 1)
seen = {()}; stack = [()]; edges = {}
while stack:
    p = stack.pop()
    edges[p] = set() if glide(p) else Phi(p)
    for y in edges[p]:
        if y not in seen: seen.add(y); stack.append(y)
need = {('C', p) for p in edges if not glide(p)}
todo = list(need)
while todo:
    refs = set(); step(*todo.pop(), refs)
    for r in refs:
        if r not in need: need.add(r); todo.append(r)
w = lambda p: '[' + ', '.join(map(str, p)) + ']'
keys = sorted(need, key=lambda k: (k[0], len(k[1]), k[1]))
print(f'-- {len(keys)} keys, {sum(len(S[k]) for k in keys)} outcomes (K = {K})', file=sys.stderr)
entries = []
for q, p in keys:
    outs = [f'(.{s}, {w(v)})' for s, v in sorted(S[(q, p)])]
    lines, cur = [], f'  (.{q}, {w(p)}, ['
    for i, o in enumerate(outs):
        piece = o + (', ' if i + 1 < len(outs) else '])')
        if len(cur) + len(piece.rstrip()) > 98:
            lines.append(cur.rstrip()); cur = '    '
        cur += piece
    if not outs: cur += '])'
    lines.append(cur)
    entries.append('\n'.join(lines))
print('def table : Table := [\n' + ',\n'.join(entries) + ']')
