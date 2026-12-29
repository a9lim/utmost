import sys
def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3*s:3*s+3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T
def parse_cfg(text):
    st, rest = text.split(':')
    cells, head = [], None
    for ch in rest:
        if ch == '[': head = len(cells)
        elif ch != ']': cells.append(int(ch))
    return ord(st) - 65, {j - head: c for j, c in enumerate(cells) if c}, 0
def fmt(q, tape, pos, lo=None, hi=None):
    nz = [k for k, v in tape.items() if v]
    a, b = min(nz + [pos]), max(nz + [pos])
    lo = a if lo is None else min(lo, a); hi = b if hi is None else max(hi, b)
    out = [chr(65+q), ':']
    for i in range(lo, hi+1):
        c = str(tape.get(i, 0))
        out.append('[' + c + ']' if i == pos else c)
    return ''.join(out)
def step(T, q, tape, pos):
    a = T[(q, tape.get(pos, 0))]
    if a is None: return None
    w, d, q2 = a
    if w: tape[pos] = w
    else: tape.pop(pos, None)
    return q2, pos + d
