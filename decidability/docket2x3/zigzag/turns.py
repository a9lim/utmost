"""The tape of a (2, 3) machine at chosen events of a run.

    python3 turns.py SPEC START EVENT [LIMIT]

START is `Q:left[head]right`; EVENT is a state letter followed by the head
symbols to stop at, such as `B0` (B on a 0) or `B12`.  One line an event: the
step, the tape with the head cell in brackets, and whether the head is at
the left end, the right end or inside the cells written so far.
"""
import sys
from sim import parse


def main():
    spec, start, event = sys.argv[1:4]
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
    t = parse(spec)
    q = "AB".index(start[0]); body = start[2:]
    l, rest = body.split("["); s, r = rest.split("]")
    tape = {}; pos = 0
    for i, ch in enumerate(reversed(l)): tape[-1 - i] = int(ch)
    tape[0] = int(s)
    for i, ch in enumerate(r): tape[1 + i] = int(ch)
    eq = "AB".index(event[0]); es = {int(c) for c in event[1:]}
    lo, hi = min(tape), max(tape)
    for step in range(limit):
        sym = tape.get(pos, 0)
        lo, hi = min(lo, pos), max(hi, pos)
        if q == eq and sym in es:
            cells = "".join(("[%d]" % tape.get(i, 0)) if i == pos else str(tape.get(i, 0)) for i in range(lo, hi + 1))
            where = "left end" if pos == lo else "right end" if pos == hi else ""
            print(f"{step:6d} {'AB'[q]} {cells} {where}")
        a = t[q][sym]
        if a is None:
            print(f"{step:6d} halt"); return
        w, d, q2 = a
        tape[pos] = w; pos += 1 if d == "R" else -1; q = q2
    print("limit")


main()
