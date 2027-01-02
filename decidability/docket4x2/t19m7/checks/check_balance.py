"""Compile counter instructions to T19 and run the physical machine.

Try python3 check_balance.py '++P--Z+-' --tape
Plus increments, minus decrements, Z requires zero and P requires positive.
T19 halts exactly if all instructions pass and the final balance is zero.
"""

from collections import Counter
from itertools import product
import sys

from carry import S, signal, up, D, Q, zero, finish, R
from check_counter import J, stream, wire, physical

SEED = "1001000101000101000100"
MACROS = {"+": up, "-": D + Q, "Z": zero, "P": D + Q + up}


def source(p):
    n = 0
    for i, c in enumerate(p):
        if c == "+":
            n += 1
        elif c == "-" and n:
            n -= 1
        elif c == "Z" and not n or c == "P" and n:
            continue
        else:
            return False, f"instruction {i + 1} ({c}) failed at balance {n}"
    return n == 0, f"final balance {n}"


def encode(p):
    return "".join(MACROS[c] for c in p)


def tape(p, suffix=""):
    l = "111" + stream(wire(encode(p) + finish))[::-1]
    return l + "11" + signal + suffix, len(l) - 1


def single(p, suffix=""):
    assert finish.endswith("T0")
    return "1" + wire("0" + encode(p) + finish[:-2]) + "01" + SEED + suffix


def check(p, suffix="", display=False):
    a, reason = source(p)
    tag, elapsed = physical(encode(p) + finish, signal + suffix)
    assert (tag == "halt") == a, (p, reason, tag)
    if display:
        print(reason)
        print(f"T19 reached {tag} after {elapsed} steps")
    if len(p) <= 12:
        ans = J(single(p, suffix))
        assert ans and ans.startswith(R[4] if a else R[0]), (p, reason, ans)
        if display:
            print("J returned", ans[:18] + "…", f"with fifth bit {ans[4]}")
    return tag


def test():
    print("Block lengths", {c: len(wire(t)) for c, t in MACROS.items()})
    out = Counter()
    for i in range(5):
        for v in product(MACROS, repeat=i):
            out[check("".join(v))] += 1
        J.cache_clear()
    print("All programs through four instructions", dict(out), flush=True)
    for p in [
        "++P--Z+-",
        "+-P+-",
        "+++--Z-",
        "-++-",
        "+++---+++---",
        "P++++----",
        "++++----ZP",
        "Z+P-Z+P-Z",
        "++Z--",
        "+++---",
    ]:
        for tail in ["", "10110011111000101"]:
            check(p, tail)
        J.cache_clear()
    print("Also checked 10 longer examples on each of two suffixes")


def main(args):
    if not args:
        test()
        return
    if args[0] in ("-h", "--help") or args[1:] not in ([], ["--tape"]):
        raise SystemExit(__doc__)
    p = args[0].upper().replace("−", "-").replace(" ", "")
    if set(p) - set(MACROS):
        raise SystemExit("Use +, -, Z, P")
    w, head = tape(p)
    z = single(p)
    print(f"T19 in A on {len(w)} bits, head at index {head}. J input has {len(z)} bits.")
    if "--tape" in args:
        print("T19", w[:head] + "[" + w[head] + "]" + w[head + 1 :])
        print("J  ", z)
    ok, reason = source(p)
    print("Source predicts", "halt" if ok else "escape left")
    try:
        check(p, display=True)
    except (RuntimeError, RecursionError) as err:
        print(reason)
        print("Independent simulation limit reached", err)


if __name__ == "__main__":
    main(sys.argv[1:])
