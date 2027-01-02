"""Run a binary divisibility test on T19. Example: python3 check_timer.py 7 1101

Compile the independent C++ verifier with
g++ -std=c++17 -O3 timer_raw.cpp -o timer_raw
Use --tape to display the actual, often long, bit string.
"""

import sys
from timer import bits_mod, tape, play, forecast, ST, raw


def trial(k, word, show=False):
    p = bits_mod(k, word)
    expected = 0
    for bit in word:
        expected = (expected * 2 + int(bit)) % k
    res = play(p, forecast(ST))
    assert (res[0] == 0) == (expected == 0)
    w, h = tape(ST, p)
    bw = (274 + 296 * k) * k
    assert len(w) == 259 + (len(word) + 2) * bw
    print(k, "states,", len(word), "digits,", bw, "cells per digit,", len(w), "in total")
    print("Remainder", expected, "predicted", "halt" if expected == 0 else "escape left")
    if show:
        print(w[:h] + "[" + w[h] + "]" + w[h + 1 :])
    try:
        tag, n = raw(ST, p)
    except FileNotFoundError:
        raise SystemExit(__doc__)
    except RuntimeError as err:
        print("Independent simulation", err)
        return
    assert tag == ("halt" if expected == 0 else "left")
    print("T19 reached", tag, "after", n, "steps", flush=True)


def main(args):
    if not args:
        for k, w in [(1, ""), (2, "10"), (3, "111"), (4, "1001"), (7, "111"), (7, "1101")]:
            trial(k, w)
        return
    if (
        len(args) < 2
        or not args[0].isdecimal()
        or int(args[0]) < 1
        or set(args[1]) - set("01")
        or args[2:] not in ([], ["--tape"])
    ):
        raise SystemExit(__doc__)
    trial(int(args[0]), args[1], len(args) == 3)


if __name__ == "__main__":
    main(sys.argv[1:])
