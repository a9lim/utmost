"""The end of a push in a table without F.

Twelve states: the (13, 2) with F taken out, the turn on M0 = 1RV (writes the
neutral pair and starts V), and I0 left free. For every choice of I0, run a
push from the gap on a few queues and check that the token lands (S = 101 on
an even count of zeros, T = 0101 on an odd one) and that the machine walks
back left in L or M past the marker with the rest of the tape untouched.
Prints the choices that pass every queue (expected: none).
"""
import itertools

NAMES = "UVWXLMABIDJP"
BASE = {
    ("U", 0): (0, "R", "A"), ("U", 1): (1, "R", "V"),
    ("V", 0): (0, "R", "U"), ("V", 1): (1, "R", "W"),
    ("W", 0): (0, "R", "D"), ("W", 1): (1, "R", "X"),
    ("X", 0): (1, "R", "W"), ("X", 1): (0, "R", "U"),
    ("L", 0): (0, "L", "M"), ("L", 1): (1, "L", "L"),
    ("M", 0): (1, "R", "V"), ("M", 1): (1, "L", "L"),
    ("A", 0): (0, "R", "B"), ("A", 1): (1, "R", "A"),
    ("B", 0): (0, "R", "I"), ("B", 1): (1, "R", "B"),
    ("I", 1): (1, "R", "A"),
    ("D", 0): (1, "R", "J"), ("D", 1): (1, "R", "D"),
    ("J", 0): (0, "R", "P"), ("J", 1): (0, "L", "L"),
    ("P", 1): (1, "L", "L"),          # P0 is the halt
}

def token(q):
    return [1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1]

def push_ok(table, q, gap=3):
    tape = [1] * gap + [0] + q + [0] * 40
    mark = gap
    want = [1] * gap + [0] + q + token(q)
    want += [0] * (len(tape) - len(want))
    pos, st = 0, "A"
    for _ in range(400):
        if st in "LM" and pos < mark:      # back across the marker, going left
            return tape == want
        e = table.get((st, tape[pos]))
        if e is None:
            return False                   # halt
        w, d, s = e
        tape[pos] = w
        pos += 1 if d == "R" else -1
        st = s
        if pos < 0 or pos >= len(tape):
            return False
    return False

queues = [[1], [0, 1], [1, 1], [0, 1, 1], [1, 0, 1], [0, 1, 0, 1], [1, 1, 0, 1]]
good = []
for w, d, s in itertools.product((0, 1), "LR", NAMES):
    t = dict(BASE)
    t[("I", 0)] = (w, d, s)
    if all(push_ok(t, q) for q in queues):
        good.append(f"{w}{d}{s}")
print(f"I0 choices tried: {2 * 2 * len(NAMES)}, passing every queue: {good or 'none'}")

# Control: the (13, 2) itself, with F back and M0 = 1LF, I0 = 1RM, passes.
ctl = dict(BASE)
ctl.update({("M", 0): (1, "L", "F"), ("F", 0): (0, "R", "U"),
            ("F", 1): (0, "L", "D"), ("I", 0): (1, "R", "M")})
print("control, the (13, 2):", all(push_ok(ctl, q) for q in queues))
