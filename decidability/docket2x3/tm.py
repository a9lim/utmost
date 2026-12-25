"""A small simulator for hand analysis of the (2,3) docket machines.

Conventions as in AGENTS.md: `---` halts in one step and leaves the tape alone.
"""
import sys


def parse(spec):
    rows = spec.split("_")
    table = []
    for row in rows:
        cells = [row[i:i + 3] for i in range(0, len(row), 3)]
        out = []
        for c in cells:
            if c[0] == "-" or c[2] in "-Z":
                out.append(None)
            else:
                out.append((int(c[0]), c[1], ord(c[2]) - 65))
        table.append(out)
    return table


def show(table):
    for q, row in enumerate(table):
        print("  " + chr(65 + q) + ": " + "   ".join(
            f"{s}->" + ("halt" if a is None else f"{a[0]}{a[1]}{chr(65 + a[2])}") for s, a in enumerate(row)))


class Run:
    def __init__(self, table, state, cells, head):
        self.t = table
        self.q = state
        self.left = list(cells[:head])
        self.right = list(reversed(cells[head + 1:]))
        self.s = cells[head]
        self.steps = 0
        self.halted = False
        self.pos = 0

    def step(self):
        a = self.t[self.q][self.s]
        if a is None:
            self.halted = True
            self.steps += 1
            return False
        w, d, p = a
        if d == "R":
            self.left.append(w)
            self.s = self.right.pop() if self.right else 0
            self.pos += 1
        else:
            self.right.append(w)
            self.s = self.left.pop() if self.left else 0
            self.pos -= 1
        self.q = p
        self.steps += 1
        return True

    def strip(self):
        l = self.left
        i = 0
        while i < len(l) and l[i] == 0:
            i += 1
        r = self.right
        j = 0
        while j < len(r) and r[j] == 0:
            j += 1
        return l[i:], r[j:]

    def text(self):
        l, r = self.strip()
        return (chr(65 + self.q) + ": " + rle(l) + " [" + str(self.s) + "] " + rle(list(reversed(r))))


def rle(cells):
    out = []
    i = 0
    while i < len(cells):
        j = i
        while j < len(cells) and cells[j] == cells[i]:
            j += 1
        out.append(str(cells[i]) + (f"^{j - i}" if j - i > 2 else "" if j - i == 1 else str(cells[i])))
        i = j
    return " ".join(out)


def config(text):
    """`B:11[0]22` -> (state, cells, head)."""
    q, rest = text.split(":")
    rest = rest.replace(" ", "")
    i = rest.index("[")
    j = rest.index("]")
    cells = [int(c) for c in rest[:i]] + [int(rest[i + 1:j])] + [int(c) for c in rest[j + 1:]]
    return ord(q) - 65, cells, i


def run(spec, start, max_steps=10**6):
    r = Run(parse(spec), *config(start))
    while r.steps < max_steps and r.step():
        pass
    return r


if __name__ == "__main__":
    spec, start = sys.argv[1], sys.argv[2]
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 60
    mode = sys.argv[4] if len(sys.argv) > 4 else "all"
    t = parse(spec)
    show(t)
    r = Run(t, *config(start))
    print(f"{r.steps:6d} {r.text()}")
    lo = hi = 0
    while r.steps < limit and r.step():
        if mode == "all":
            print(f"{r.steps:6d} {r.text()}")
        elif mode == "ext":
            # print only when the head sets a new extreme
            if r.pos < lo or r.pos > hi:
                lo, hi = min(lo, r.pos), max(hi, r.pos)
                print(f"{r.steps:6d} {r.text()}")
        elif mode == "turn":
            pass
    if r.halted:
        print(f"HALT after {r.steps}: {r.text()}")
    else:
        print(f"no halt in {r.steps}: {r.text()}")
