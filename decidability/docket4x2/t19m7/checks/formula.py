"""Compile a Boolean formula to a T19 tape, then run the actual TM.

For example, python3 formula.py 'x & ~y' x=1 y=0
Use single lowercase variables, ~ for NOT, & for AND and | for OR.
Use --left for the single-copy layout on the left of the head.
Use --tape to print the template and its instantiation.
"""

import ast
import sys
from itertools import product
from string import ascii_lowercase

from check_control import C, D, R, expand, fixed, wire, wrap
from pattern_obstruction import H

ROT = (4, 0, 3, 1, 2)
FLIP = (0, 4, 3, 2, 1)
K = (0, 2, 1, 4, 3)
J = (1, 0, 3, 2, 4)

# The marker includes the one under the head, which is at offset 4.
MARKER = "11101"
PRE = expand("DCCCC") + D[:7]
POST = D[8:] + expand("CCDCCCCCCDCDCCCCCDCCDCCCCCC")


def var(a):
    assert len(a) == 1 and a in ascii_lowercase
    return wire(POST) + a + a + wire(PRE)


def perm(f):
    return fixed(f + (5,))


def seq(*parts):
    """Put programs in execution order. On tape the rightmost runs first."""
    return "".join(reversed(parts))


def inverse(p):
    u = perm(FLIP)
    return seq(u, p, u)


def neg(p):
    return seq(inverse(p), perm(ROT))


def conjunction(p, q):
    j, k = perm(J), perm(K)
    return seq(j, p, k, q, k, inverse(p), k, inverse(q), k, j)


def compile_body(expr):
    def go(t):
        if isinstance(t, ast.Name) and len(t.id) == 1 and t.id in ascii_lowercase:
            return var(t.id)
        if isinstance(t, ast.Constant) and type(t.value) is bool:
            return perm(ROT) if t.value else ""
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.Invert):
            return neg(go(t.operand))
        if isinstance(t, ast.BinOp):
            if isinstance(t.op, ast.BitAnd):
                return conjunction(go(t.left), go(t.right))
            if isinstance(t.op, ast.BitOr):
                return neg(conjunction(neg(go(t.left)), neg(go(t.right))))
        raise ValueError("Use single lowercase variables, True, False, ~, & and |")

    return go(ast.parse(expr, mode="eval").body)


def template(expr, state=0):
    """Full tape in left-to-right order, with the head on bit number five."""
    return MARKER + "11" + wrap(compile_body(expr)) + R[state]


def stream(body):
    """Turn a tape-order formula body into head-outward instructions."""
    s = iter(body[::-1])
    bits = []
    for c in s:
        if c == "0":
            bits.append("0")
        else:
            d = next(s)
            if c != d:
                raise ValueError("incomplete instruction")
            bits.extend((c, "0"))
    return "".join(bits)


def left_template(expr):
    """Return a full tape and the 0-based head position."""
    left = "111" + stream(compile_body(expr))[::-1] + "00"
    return left + "111" + R[6], len(left)


def fill(pattern, values):
    for a in set(pattern) - {"0", "1"}:
        if values.get(a) not in [0, 1]:
            raise ValueError(f"Supply {a}=0 or {a}=1")
        pattern = pattern.replace(a, str(int(values[a])))
    return pattern


# T19, 1LA0RB_1LC1RA_0LD---_0RA0LC. No use of the formula interpreter here.
TABLE = (
    ((1, -1, 0), (0, 1, 1)),
    ((1, -1, 2), (1, 1, 0)),
    ((0, -1, 3), None),
    ((0, 1, 0), (0, -1, 2)),
)


def execute(tape, fuel, head=4):
    cells = bytearray(map(int, tape))
    start = head
    q = 0
    for steps in range(fuel):
        if head < 0:
            # Add explicit space on the left before testing for escape.
            head += 32
            start += 32
            cells[:0] = bytes(32)
        if head >= len(cells):
            cells.extend(bytes(32))
        if q == 0 and head < start and cells[0] == 0 and not any(cells[: head + 1]):
            return False, steps
        t = TABLE[q][cells[head]]
        if t is None:
            return True, steps + 1
        b, d, q = t
        cells[head] = b
        head += d
    raise RuntimeError(f"ran out of fuel at {fuel} steps")


def trial(pattern, values, tail="", head=4):
    w = fill(pattern, values) + tail
    return execute(w, 2000 * len(w), head)


def check():
    assert len(var("x")) == 253 and var("x").count("x") == 2
    for b in [0, 1]:
        for i in range(5):
            w = fill(template("x", i), {"x": b})[len(MARKER) :]
            assert H(w).startswith("11" + R[ROT[i] if b else i])
            H.cache_clear()
    for expr, f in [
        ("x", lambda x: x),
        ("~x", lambda x: not x),
        ("x & y", lambda x, y: x and y),
        ("(x & ~y) | z", lambda x, y, z: (x and not y) or z),
        ("(x | y) & (~x | ~y)", lambda x, y: x != y),
    ]:
        w = template(expr)
        left, head = left_template(expr)
        names = sorted(set(w) - {"0", "1"})
        assert all(w.count(a) % 2 == 0 for a in names)
        assert all(w.count(a) == 2 * left.count(a) for a in names)
        counts = []
        for args in product([0, 1], repeat=len(names)):
            values = dict(zip(names, args))
            ans, steps = trial(w, values)
            assert ans == f(*args)
            assert trial(w, values, "1001011000111001") == (ans, steps)
            test, n = trial(left, values, head=head)
            assert test == ans
            assert trial(left, values, "1001011000111001", head) == (test, n)
            counts.append(steps)
        print(
            expr,
            "bits",
            len(w),
            "tests",
            sum(map(w.count, names)) // 2,
            "assignments",
            len(counts),
            "steps",
            (min(counts), max(counts)),
        )


def main(args):
    if not args:
        check()
        return
    w, head = left_template(args[0]) if "--left" in args else (template(args[0]), 4)
    values = {
        a: int(b) for a, b in (s.split("=") for s in args[1:] if s not in ["--tape", "--left"])
    }
    if "--tape" in args:
        print(w)
        print(fill(w, values))
    ans, steps = trial(w, values, head=head)
    print(
        len(w),
        f"bits, start in A at index {head},",
        "halts" if ans else "escapes left",
        "after",
        steps,
        "steps",
    )


if __name__ == "__main__":
    main(sys.argv[1:])
