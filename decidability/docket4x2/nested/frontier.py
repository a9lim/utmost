"""Frontier visits of a (4, 2) machine on the right frontier: print the tape (run-length) each
time the head is on a blank with only blanks to its right, from a given start.
usage: frontier.py MACHINE [LEFT] [STATE] [MAXSTEPS] [MAXVISITS]"""
import sys

def parse(spec):
    T = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(2):
            a = part[3 * s:3 * s + 3]
            if a in ('---', '1Z0', '0Z0') or a[2] in 'Z':
                T[(q, s)] = None
            else:
                T[(q, s)] = (int(a[0]), a[1], ord(a[2]) - 65)
    return T

def run(spec, left='', state=0, maxsteps=10**6, maxvisits=40):
    T = parse(spec)
    tape = {}
    for i, ch in enumerate(reversed(left)):
        tape[-1 - i] = int(ch)
    pos, q, steps, visits = 0, state, 0, 0
    while steps < maxsteps and visits < maxvisits:
        hi = max([k for k, v in tape.items() if v] + [pos])
        if tape.get(pos, 0) == 0 and pos >= hi:
            lo = min([k for k, v in tape.items() if v] + [pos])
            s = ''.join(str(tape.get(i, 0)) for i in range(lo, pos))
            print(steps, 'ABCD'[q], s + '[0]')
            visits += 1
        a = T[(q, tape.get(pos, 0))]
        if a is None:
            print(steps, 'HALT'); return
        w, d, nq = a
        tape[pos] = w
        pos += 1 if d == 'R' else -1
        q = nq
        steps += 1
        lo = min([k for k, v in tape.items() if v] + [pos])
        if q == 0 and tape.get(pos, 0) == 0 and pos <= lo:
            print(steps, 'CLOSED (A on blank, blanks left)'); return
    print(steps, 'CAP')

if __name__ == '__main__':
    a = sys.argv[1:]
    run(a[0], a[1] if len(a) > 1 else '', 'ABCD'.index(a[2]) if len(a) > 2 else 0,
        int(a[3]) if len(a) > 3 else 10**6, int(a[4]) if len(a) > 4 else 40)
