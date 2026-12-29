"""Check the nine-entry (2, 5) simulator 4RB2RB0RA0LB---_1LA3RB0RA1LB1RB.

From [A]1^w (w = v + 1, v >= 1) the run's next plain form [A]1^w' (state
A on the leftmost cell of a lone block of 1s) should have w' = U(w), where
U(w) = ceil(w/2) for w odd and 3 w/2 for w even, i.e. w' - 1 = T(w - 1).
Prints the first failure, or the range checked and the step counts.

    python3 check25.py [wmax]
"""
import sys

TAB = {(0, 0): (4, 1, 1), (0, 1): (2, 1, 1), (0, 2): (0, 1, 0), (0, 3): (0, -1, 1),
       (1, 0): (1, -1, 0), (1, 1): (3, 1, 1), (1, 2): (0, 1, 0), (1, 3): (1, -1, 1),
       (1, 4): (1, 1, 1)}


def step_to_plain(w, fuel):
    tape = {i: 1 for i in range(w)}
    pos, q, ones = 0, 0, w
    for t in range(1, fuel):
        s = tape.get(pos, 0)
        a = TAB.get((q, s))
        if a is None:
            return None, t, "reads (%s, %d)" % ("AB"[q], s)
        wr, d, q2 = a
        ones += (wr == 1) - (s == 1)
        if wr:
            tape[pos] = wr
        else:
            tape.pop(pos, None)
        pos += d
        q = q2
        if q == 0 and tape.get(pos) == 1 and pos - 1 not in tape and ones == len(tape):
            n = 0
            while tape.get(pos + n) == 1:
                n += 1
            if n == len(tape):
                return n, t, ""
    return None, fuel, "fuel"


wmax = int(sys.argv[1]) if len(sys.argv) > 1 else 300
worst = 0
for w in range(2, wmax + 1):
    u = (w + 1) // 2 if w % 2 else 3 * w // 2
    got, t, why = step_to_plain(w, 50 * w * w + 1000)
    if got != u:
        print("w =", w, "want", u, "got", got, why)
        sys.exit(1)
    worst = max(worst, t / (w * w))
print("ok for w = 2 ..", wmax, "; steps per round at most %.2f w^2" % worst)
