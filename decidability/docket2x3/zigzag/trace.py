"""Trace a machine, one line a step, cells aligned in fixed columns.

    python3 trace.py SPEC START [LIMIT] [STATE]

START is `B:11[0]22`. With STATE (a letter) only steps arriving in that state
are printed.
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from tm import parse, config


def trace(spec, start, limit=200, only=None, pad=12):
    t = parse(spec)
    q, cells, head = config(start)
    tape = {i - head: c for i, c in enumerate(cells)}
    pos = 0
    lo, hi = -head - pad, len(cells) - head + pad
    def line(n):
        out = []
        for i in range(lo, hi):
            c = tape.get(i, 0)
            ch = "." if c == 0 else str(c)
            out.append(("[" + ch + "]") if i == pos else (" " + ch + " "))
        return f"{n:5d} {chr(65+q)} " + "".join(out)
    print(line(0))
    for n in range(1, limit + 1):
        a = t[q][tape.get(pos, 0)]
        if a is None:
            print(f"HALT at step {n}")
            return
        w, d, p = a
        tape[pos] = w
        pos += 1 if d == "R" else -1
        q = p
        if pos < lo + 1:
            print("ran off left")
            return
        if only is None or chr(65 + q) == only:
            print(line(n))


if __name__ == "__main__":
    spec, start = sys.argv[1], sys.argv[2]
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    only = sys.argv[4] if len(sys.argv) > 4 else None
    trace(spec, start, limit, only)
