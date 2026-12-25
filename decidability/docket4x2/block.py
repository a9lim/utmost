"""block.py UNIT [T]: a side automaton for half-tapes `0* UNIT^a w`.

For a machine that carries a block `UNIT^a` of any length into a blank side
(a shuttle of every width: `---1LB_0LC0RB_1RC1RD_0LA1LD` carries `(10)^a`
left, one glider for each `a`), the cyclers of small starts give the block
lengths one at a time and the closed set built from them is never complete.
This prints the table (the format of `docket --lprod`) of the automaton
that reads a half-tape from its far end and remembers: the tape is blank;
or it is `0* UNIT^a` followed by a proper prefix of UNIT (which one); or
that, followed by up to T further cells `w` (which ones, default 2); or
none of these. UNIT is written far end first.
"""
import sys

def table(unit, t):
    n = len(unit)
    start = ("blank",)
    order, index, rows = [start], {start: 0}, []
    def step(s, c):
        if s == ("blank",):
            if c == "0":
                return s
            s = ("unit", 0)
        if s[0] == "unit":
            if unit[s[1]] == c:
                return ("unit", (s[1] + 1) % n)
            return ("tail", s[1], c) if t >= 1 else ("dead",)
        if s[0] == "tail":
            return ("tail", s[1], s[2] + c) if len(s[2]) < t else ("dead",)
        return s
    i = 0
    while i < len(order):
        row = []
        for c in "01":
            nxt = step(order[i], c)
            if nxt not in index:
                index[nxt] = len(order)
                order.append(nxt)
            row.append(index[nxt])
        rows.append(row)
        i += 1
    return "/".join("%d,%d" % tuple(r) for r in rows)

if __name__ == "__main__":
    print(table(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 2))
