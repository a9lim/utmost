"""Trace a table from a positional start and print the tape at chosen times.

    python3 trace.py SPEC n [c] [prefix] [P0P1P2] [every|turns] [fuel]

The start: prefix symbol (or -1), then n + c in ternary MSD first with digit
d written as P[d]; state A on the first cell. `turns` prints the tape each
time the head moves right after moving left (a bounce at the left end).
"""
import sys
from sim import parse

spec = sys.argv[1]
n = int(sys.argv[2])
c = int(sys.argv[3]) if len(sys.argv) > 3 else 0
pre = int(sys.argv[4]) if len(sys.argv) > 4 else -1
P = [int(x) for x in sys.argv[5]] if len(sys.argv) > 5 else [1, 2, 3]
mode = sys.argv[6] if len(sys.argv) > 6 else "turns"
fuel = int(sys.argv[7]) if len(sys.argv) > 7 else 4000
tab, m, k = parse(spec)
v = n + c
ds = []
while v:
    ds.append(v % 3)
    v //= 3
ds.reverse()
tape, p = {}, 0
if pre >= 0:
    tape[p] = pre
    p += 1
for d in ds:
    if P[d]:
        tape[p] = P[d]
    p += 1
pos, q, last = 0, 0, 1


def show(t):
    lo = min(list(tape) + [pos]) - 1
    hi = max(list(tape) + [pos]) + 1
    s = ""
    for i in range(lo, hi + 1):
        ch = str(tape.get(i, 0))
        s += ("[" + "AB"[q] + ch + "]") if i == pos else ch
    print("%6d %s" % (t, s))


show(0)
for t in range(1, fuel):
    s = tape.get(pos, 0)
    e = tab.get((q, s))
    if e is None or e == "undef":
        print("halt/undef at", t, "reading", "AB"[q], s)
        show(t)
        break
    w, d, nq = e
    if w:
        tape[pos] = w
    else:
        tape.pop(pos, None)
    pos += d
    q = nq
    if mode == "every" or (mode == "turns" and d == 1 and last == -1):
        show(t)
    last = d
