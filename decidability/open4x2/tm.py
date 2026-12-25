"""Small TM toolkit for the (4,2) open-machine notes (repo conventions).

Machine text: rows A,B,.. joined by '_', cells 'wDq' or '---'.
Halt transition: one step, tape unchanged.
Config text: 'B:01[1]0'.
"""
import sys


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' or c[2] == 'Z' else (
                int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T


def table(spec):
    T = parse(spec)
    out = []
    for (q, s), a in sorted(T.items()):
        if a is None:
            out.append('%c%d->halt' % (65 + q, s))
        else:
            out.append('%c%d->%d%c%c' % (65 + q, s, a[0], 'L' if a[1] < 0 else 'R', 65 + a[2]))
    return '  '.join(out)


def parse_cfg(text):
    st, rest = text.split(':')
    cells, head = [], None
    for ch in rest:
        if ch == '[':
            head = len(cells)
        elif ch != ']':
            cells.append(int(ch))
    tape = {j - head: c for j, c in enumerate(cells) if c}
    return ord(st) - 65, tape, 0


def fmt(q, tape, pos):
    nz = [k for k, v in tape.items() if v]
    lo, hi = min(nz + [pos]), max(nz + [pos])
    out = [chr(65 + q), ':']
    for i in range(lo, hi + 1):
        c = str(tape.get(i, 0))
        out.append('[' + c + ']' if i == pos else c)
    return ''.join(out)


def run(T, cfg, cap):
    """Returns (halted, steps, q, tape, pos)."""
    q, tape, pos = parse_cfg(cfg) if isinstance(cfg, str) else cfg
    tape = dict(tape)
    get = tape.get
    for t in range(cap):
        a = T[(q, get(pos, 0))]
        if a is None:
            return True, t + 1, q, tape, pos
        tape[pos] = a[0]
        pos += a[1]
        q = a[2]
    return False, cap, q, tape, pos


if __name__ == '__main__':
    for spec in sys.argv[1:]:
        print(spec, ' ', table(spec))
