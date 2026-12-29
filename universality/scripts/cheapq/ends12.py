"""Every end of a push I0 on the T12a skeleton (and two walk starts):
what a push appends on queues of each parity (cheap-queue.md 3)."""
from tm12 import *
from probe1 import T12A, NAMES
from check12a import cells, letters

def push_once(rows, qcells, gap=2, maxsteps=400):
    tab = parse_rows(rows)
    cmds = [0, 0, 0, 0]
    t = dict(enumerate(layout(cmds, gap, qcells)))
    used = set()
    try:
        pos, _ = cycle(tab, t, 0, used, maxsteps)
    except Halt:
        return 'HALT'
    except (RuntimeError, KeyError):
        return 'LOOP'
    reg, g, q = decode(t, pos)
    if not reg or reg[-1] != 1 or g != gap:
        return 'BAD'
    return ''.join(map(str, q))

QS = ['11', '1101', '101', '11101', '1011', '10101101']   # o o / o c o / c o / ...
def show(rows):
    res = []
    for qs in QS:
        r = push_once(rows, [int(c) for c in qs])
        if r in ('HALT', 'LOOP', 'BAD'):
            return None
        if not r.startswith(qs[:-1]):
            return None
        res.append(r[len(qs) - 1:])     # what replaced the last cell
    return res

if __name__ == '__main__':
    for u0 in ['0RA', '0RB']:
        for w in '01':
            for d in 'LR':
                for s in NAMES:
                    rows = dict(T12A); rows['U'] = (u0, rows['U'][1]); rows['I'] = (w + d + s, rows['I'][1])
                    r = show(rows)
                    if r:
                        print(u0, 'I0 =', w + d + s, ' '.join(f'{q}->{x}' for q, x in zip(QS, r)))
