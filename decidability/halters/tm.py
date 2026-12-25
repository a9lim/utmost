"""Tiny TM toolkit for the halters analysis (strict utmost conventions).

Machine text: rows A,B,.. separated by '_'; cells 'wDq' or '---'.
Halt transition: one step, tape unchanged.
Config text:  'B:01[2]0'.
"""
from collections import defaultdict

def parse(spec):
    rows = spec.split('_')
    T = {}
    for q, row in enumerate(rows):
        assert len(row) % 3 == 0
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            if c[0] == '-' or c[2] == 'Z':
                T[(q, s)] = None
            else:
                T[(q, s)] = (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

def parse_cfg(text):
    st, rest = text.split(':')
    q = ord(st) - 65
    cells = []
    head = None
    i = 0
    while i < len(rest):
        ch = rest[i]
        if ch == '[':
            head = len(cells)
        elif ch == ']':
            pass
        else:
            cells.append(int(ch))
        i += 1
    tape = defaultdict(int)
    for j, c in enumerate(cells):
        if c:
            tape[j - head] = c
    return q, tape, 0

def fmt(q, tape, pos, pad=0):
    nz = [k for k, v in tape.items() if v]
    lo = min(nz + [pos]) - pad
    hi = max(nz + [pos]) + pad
    out = [chr(65 + q), ':']
    for i in range(lo, hi + 1):
        c = str(tape.get(i, 0))
        out.append('[' + c + ']' if i == pos else c)
    return ''.join(out)

def step(T, q, tape, pos):
    """Returns (halted, q, pos). Mutates tape."""
    a = T[(q, tape.get(pos, 0))]
    if a is None:
        return True, q, pos
    w, d, nq = a
    if w:
        tape[pos] = w
    else:
        tape.pop(pos, None)
    return False, nq, pos + d

def run(T, cfg, cap=10**7, trace=False, every=1):
    if isinstance(cfg, str):
        q, tape, pos = parse_cfg(cfg)
    else:
        q, tape, pos = cfg
        tape = defaultdict(int, tape)
    n = 0
    hist = []
    while n < cap:
        if trace:
            hist.append(fmt(q, tape, pos))
        h, q, pos = step(T, q, tape, pos)
        n += 1
        if h:
            return ('halt', n, q, tape, pos, hist)
    return ('cap', n, q, tape, pos, hist)

def canon(q, tape, pos):
    """Canonical (q, left tuple nearest-first stripped, head, right tuple nearest-first stripped)."""
    nz = [k for k, v in tape.items() if v]
    lo = min(nz + [pos]); hi = max(nz + [pos])
    left = tuple(tape.get(i, 0) for i in range(pos - 1, lo - 1, -1))
    right = tuple(tape.get(i, 0) for i in range(pos + 1, hi + 1))
    return q, left, tape.get(pos, 0), right

MACHINES = {
    'M1': '1LA0RA1LB_2RA0RB---',
    'M2': '---0LA1RB_2RB1LA0LB',
    'M3': '1LB---2RA_1RA2LB1RB',
    'M4': '1LA1RB---_1LB2LA0RB',
    'M5': '1LA---2RB_1LB2LA0RB',
    'M6': '1LA0RB1LB_2RA0RA---',
    'W42': '---0LB_1LC0LA_0LD0LC_1RD1RB',
}

if __name__ == '__main__':
    import sys
    spec = MACHINES.get(sys.argv[1], sys.argv[1])
    T = parse(spec)
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    r = run(T, sys.argv[2], cap=cap, trace=True)
    for i, h in enumerate(r[5]):
        print(f'{i:5d} {h}')
    print(r[0], r[1], fmt(r[2], r[3], r[4]))
