"""Classify every start configuration of a span by what its run does.

A probe for the two machines of the docket with no closed set. For each start
(state, word of `span` cells, head position; blanks outside) run the machine
until it halts, a caller-supplied test says the configuration is in a known
non-halting family, or the step cap is reached. Prints the counts and the
starts left over.

    python3 classify.py <SPEC> <SPAN> [CAP] [SHOW]
"""
import sys
from itertools import product


def parse(spec):
    out = []
    for row in spec.split("_"):
        cells = [row[i:i + 3] for i in range(0, len(row), 3)]
        out.append([None if c[0] == "-" else (int(c[0]), c[1] == "R", ord(c[2]) - 65) for c in cells])
    return out


def run(table, q, cells, head, cap, test):
    """Returns ('halt', steps), (name, steps) from `test`, or ('open', cap)."""
    left = list(cells[:head])          # nearest cell last
    right = list(reversed(cells[head + 1:]))  # nearest cell last
    s = cells[head]
    for step in range(cap):
        name = test(q, left, s, right)
        if name:
            return name, step
        a = table[q][s]
        if a is None:
            return "halt", step + 1
        w, r, p = a
        if r:
            left.append(w)
            s = right.pop() if right else 0
        else:
            right.append(w)
            s = left.pop() if left else 0
        q = p
    return "open", cap


def starts(span):
    for word in product(range(3), repeat=span):
        if span > 1 and word[0] == 0 and word[-1] == 0:
            continue
        for head in range(span):
            for q in range(2):
                yield q, list(word), head


def show(q, cells, head):
    return chr(65 + q) + ":" + "".join(map(str, cells[:head])) + "[" + str(cells[head]) + "]" + "".join(map(str, cells[head + 1:]))


def survey(spec, span, cap, test, limit=40):
    table = parse(spec)
    counts = {}
    left_over = []
    for q, cells, head in starts(span):
        name, steps = run(table, q, cells, head, cap, test)
        counts[name] = counts.get(name, 0) + 1
        if name == "open":
            left_over.append(show(q, cells, head))
    print(f"span {span}: " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    for s in left_over[:limit]:
        print("  open", s)
    return left_over
