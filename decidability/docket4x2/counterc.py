"""Five probes of the counter `---1LB_0LC0LB_1LA0RD_1RC1RD`, over every start
of a span (every state, every head position inside the span, every content).

    counterc.py potential SPAN   the binary potential falls at every C-time
    counterc.py steps SPAN       a potential that falls at every step
    counterc.py frontier SPAN    where the last run of ones starts at a frontier visit
    counterc.py shapes SPAN      what the machine builds to the right of the start
    counterc.py marked SPAN      the marked copy of the machine never halts

A C-time is a step at which the machine is in state C. Between two of them it
applies one of two macro rules (hand analysis, `4x2-docket.md`):

    R1   [1] 1^i 0 y      ->  0 1^(i+1) [y]
    R3   x 0 1^k 1 [0]    ->  [x] 0^(k+1) 1 1        and  0 [0]  halts

`potential`: U = sum over the ones of 2 * 2^(-pos), minus 2^(-head). The claim
is that U is strictly smaller at each C-time than at the one before.

`steps`: the same with a coefficient for each state, 8 * sum over the ones of
2^(-pos), plus a_q * 2^(-head) with a = (-7, -4, -4, 7) for A, B, C, D. The
claim is that it is strictly smaller after every step of the machine.

`frontier`: a frontier visit is a C-time on a 0 with nothing but blanks from
the head rightwards. `b` is the cell of the 0 before the run of ones that ends
next to the head, and `E0` the last cell of the start's span. The claim is
`b <= E0 + 1` at every visit.

`shapes`: the cells to the right of `E0` at C-times with the head at or to the
left of `E0`. The claim is that they are pairs `00` and `11` counted from the
right end, with at most one odd cell at the left.

`marked`: a copy of the machine on four symbols, a bit and a mark that no step
changes (0, 1 unmarked; 2, 3 marked). `A` on a blank walks left for ever in
place of the halt, and the only halt is `C` on an unmarked 1. The start's span
and one blank to its right are marked. The claim is that this machine never
halts from such a start: `C` never stands on a 1 more than one cell past the
start's span.
"""
import sys

WR = [[0, 1], [0, 0], [1, 0], [1, 1]]
MV = [[0, -1], [-1, -1], [-1, 1], [1, 1]]
NX = [[-1, 1], [2, 1], [0, 3], [2, 3]]
C = 2
CAP = 2_000_000


def starts(span):
    for q in range(4):
        for h in range(span):
            for bits in range(1 << span):
                yield q, h, {i: 1 for i in range(span) if (bits >> i) & 1}


def run(q, h, tape):
    """Yields `(pos, tape)` at every C-time; returns whether the run halted."""
    pos, s = h, q
    for _ in range(CAP):
        a = tape.get(pos, 0)
        if s == C:
            yield pos, tape
        if NX[s][a] < 0:
            return
        if WR[s][a]:
            tape[pos] = 1
        else:
            tape.pop(pos, None)
        pos += MV[s][a]
        s = NX[s][a]
    raise RuntimeError("no halt within the cap")


def potential(span):
    K = 4 * span + 64
    pairs = bad = n = 0
    for q, h, tape in starts(span):
        n += 1
        last = None
        for pos, t in run(q, h, tape):
            u = sum(2 << (K - k) for k in t) - (1 << (K - pos))
            if last is not None:
                pairs += 1
                bad += not u < last
            last = u
    print(f"span {span}: {n} starts, all halt; {pairs} consecutive C-times, {bad} where U did not fall")


def steps(span):
    K = 4 * span + 64
    coef = [-7, -4, -4, 7]
    n = pairs = bad = 0
    for q, h, tape in starts(span):
        n += 1
        pos, s, last = h, q, None
        for _ in range(CAP):
            u = sum(8 << (K - k) for k in tape) + coef[s] * (1 << (K - pos))
            if last is not None:
                pairs += 1
                bad += not u < last
            last = u
            a = tape.get(pos, 0)
            if NX[s][a] < 0:
                break
            if WR[s][a]:
                tape[pos] = 1
            else:
                tape.pop(pos, None)
            pos += MV[s][a]
            s = NX[s][a]
    print(f"span {span}: {n} starts; {pairs} steps, {bad} where the potential did not fall")


def frontier(span):
    e0 = span - 1
    n = visits = most = 0
    worst = None
    for q, h, tape in starts(span):
        n += 1
        here = 0
        for pos, t in run(q, h, tape):
            if t.get(pos, 0) == 0 and all(k < pos for k in t):
                here += 1
                j = pos - 1
                while t.get(j, 0):
                    j -= 1
                worst = j - e0 if worst is None else max(worst, j - e0)
        visits += here
        most = max(most, here)
    print(f"span {span}: {n} starts, {visits} frontier visits, at most {most} in a run, largest b - E0 = {worst}")


def shapes(span):
    e0 = span - 1
    seen = set()
    for q, h, tape in starts(span):
        for pos, t in run(q, h, tape):
            if pos <= e0:
                hi = max(list(t) + [e0])
                seen.add("".join(str(t.get(i, 0)) for i in range(e0 + 1, hi + 1)))
    def paired(s):
        s = s[len(s) % 2:]
        return all(s[i] == s[i + 1] for i in range(0, len(s), 2))
    odd = sorted(s for s in seen if not paired(s))
    print(f"span {span}: {len(seen)} shapes to the right of E0 with the head at or left of it, {len(odd)} not in pairs")
    for s in sorted(seen, key=lambda s: (len(s), s)):
        print("  ", s or "(blank)")


MARKED = "0LA1LB2LA3LB_0LC0LB2LC2LB_1LA---3LA2RD_1RC1RD3RC3RD"


def marked(span):
    rows = MARKED.split("_")
    table = [[None if r[3 * a:3 * a + 3] == "---" else
              (int(r[3 * a]), -1 if r[3 * a + 1] == "L" else 1, ord(r[3 * a + 2]) - 65)
              for a in range(4)] for r in rows]
    n = halts = longest = 0
    for q in range(4):
        for h in range(span):
            for bits in range(1 << span):
                n += 1
                tape = {i: 2 + ((bits >> i) & 1) for i in range(span)}
                tape[span] = 2
                pos, s, lo = h, q, 0
                for step in range(CAP):
                    if s == 0 and pos < lo:      # A to the left of every one: it walks for ever
                        longest = max(longest, step)
                        break
                    t = table[s][tape.get(pos, 0)]
                    if t is None:
                        halts += 1
                        break
                    tape[pos] = t[0]
                    if t[0] in (1, 3):
                        lo = min(lo, pos)
                    pos += t[1]
                    s = t[2]
                else:
                    raise RuntimeError("no end within the cap")
    print(f"span {span}: {n} marked starts, {halts} halt; the others reach the walk within {longest} steps")


if __name__ == "__main__":
    {"potential": potential, "steps": steps, "frontier": frontier, "shapes": shapes,
     "marked": marked}[sys.argv[1]](int(sys.argv[2]))
