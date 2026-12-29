# C-walk trace: print the tape at each C visit, marking the head; jumps R/L with length
import sys
M = '---0LB_1LB0LC_1LA0RD_1RD1RC'
def parse(m):
    T = {}
    for q, row in enumerate(m.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T
T = parse(M)
def run(left, steps=100000, lo=None, hi=None, show=True):
    tape = {i: int(ch) for i, ch in enumerate(left)}; pos = len(left); q = 2
    out = []; nev = 0
    for t in range(steps):
        s = tape.get(pos, 0)
        nz = [k for k, v in tape.items() if v]
        if q == 2:
            ext = s == 0 and all(k < pos for k in nz)
            if ext: nev += 1
            a = min(nz) if nz else 0; b = max(nz) if nz else 0
            L = lo if lo is not None else min(a, pos); H = hi if hi is not None else max(b, pos)
            row = ''.join(('[%d]' % tape.get(i, 0)) if i == pos else str(tape.get(i, 0)) for i in range(L, H + 1))
            out.append('%6d %3d %s%s' % (t, pos, row, '  EXT%d' % nev if ext else ''))
        if q == 3 and s == 0 and all(k < pos for k in nz): out.append('D glider'); break
        if q == 1 and s == 0 and all(k > pos for k in nz): out.append('B glider'); break
        tr = T[q, s]
        if tr is None: out.append('halt at %d' % t); break
        tape[pos] = tr[0]; pos += tr[1]; q = tr[2]
    return out
if __name__ == '__main__':
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else None; hi = int(sys.argv[3]) if len(sys.argv) > 3 else None
    for l in run(sys.argv[1], lo=lo, hi=hi): print(l)
