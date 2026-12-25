"""Slowest halting start configuration of each span, for one machine.

usage: slowest.py SPEC [MAXSPAN [CAP]]
"""
import itertools
import sys

from tm import Run, parse, show


def slowest(spec, max_span=8, cap=20000):
    t = parse(spec)
    out = []
    for span in range(1, max_span + 1):
        top = (0, None)
        open_ = 0
        for cells in itertools.product(range(len(t[0])), repeat=span):
            for head in range(span):
                if (head > 0 and cells[0] == 0) or (head < span - 1 and cells[-1] == 0):
                    continue
                for q in range(len(t)):
                    r = Run(t, q, list(cells), head)
                    while r.steps < cap and r.step():
                        pass
                    if r.halted:
                        if r.steps > top[0]:
                            top = (r.steps, (q, cells, head))
                    else:
                        open_ += 1
        if top[1] is None:
            out.append((span, 0, "-", open_))
            continue
        q, cells, head = top[1]
        text = chr(65 + q) + ":" + "".join(map(str, cells[:head])) + "[" + str(cells[head]) + "]" + "".join(
            map(str, cells[head + 1:]))
        out.append((span, top[0], text, open_))
    return out


if __name__ == "__main__":
    spec = sys.argv[1]
    max_span = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    show(parse(spec))
    for span, steps, text, open_ in slowest(spec, max_span, cap):
        print(f"span {span}: slowest halt {steps} from {text}; {open_} not halted in {cap}")
