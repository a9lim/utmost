"""Finite transition tables on the queue timer."""

from check_fifo import *

ST = ("0",)
BEGIN = ["+FF"]
END = [".01"]


def timer(i):
    return 2 * i + 1, "F"


def play(cmds, s):
    for c in cmds:
        s = update(s, c)
    return s


def stage(j, m):
    assert 0 <= j <= m
    return [".01"] * 2 + ["+01"] * (2 * j) + ["+FF"] + ["+01"] * (2 * (m - j))


def compile_map(f):
    n = len(f)
    return [c for i, v in enumerate(f) for c in stage(n - 1 - i + v, 2 * n)]


def check_tables():
    assert play(BEGIN, forecast(ST)) == timer(0)
    for k in range(1, 6):
        cnt = 0
        for f in product(range(k), repeat=k):
            p = compile_map(f)
            for i, j in enumerate(f):
                assert play(p, timer(i)) == timer(j)
            cnt += 1
        print(k, cnt, "transition tables", len(wire(encode(p))), "bits", flush=True)
    for f in [[0], [1, 0], [1, 2, 0], [1, 2, 3, 4, 5, 6, 0]]:
        k = len(f)
        p = compile_map(f)
        for i, j in enumerate(f):
            initial = ("0", *["01"] * (2 * i), "FF")
            if k > 3:
                continue
            out = rawact(encode(p + END) + CLOSE, bits(initial))
            assert out and out.startswith(R[4] if j == 0 else R[0])
            print(k, i, j, "prefix", out[:15], flush=True)


def tape(state, cmds):
    left = "111" + stream(wire(encode(cmds) + CLOSE))[::-1]
    return left + "11" + bits(state), len(left) - 1


def raw(state, cmds, limit=1000000000):
    import subprocess
    from pathlib import Path

    binary = Path(__file__).with_name("timer_raw")
    t, h = tape(state, cmds)
    s = subprocess.check_output([binary, str(limit)], input=f"{h} {t}\n", text=True)
    tag, steps = s.split()
    if tag == "fuel":
        raise RuntimeError(f"exhausted {steps} transitions")
    return tag, int(steps)


def execute_table(f, i):
    p = compile_map(f)
    initial = ("0", *["01"] * (2 * i), "FF")
    out = raw(initial, p + END)
    assert (out[0] == "halt") == (f[i] == 0)
    return out


if __name__ == "__main__":
    check_tables()
    for i in [0, 5, 6]:
        print("7 states, cycle from", i, execute_table([1, 2, 3, 4, 5, 6, 0], i), flush=True)


def compile_automaton(delta, initial, accepting, word):
    k = len(next(iter(delta.values())))
    assert 0 <= initial < k
    assert all(len(f) == k and all(0 <= i < k for i in f) for f in delta.values())
    start = compile_map([initial] * k)
    last = compile_map([int(i not in accepting) for i in range(k)])
    steps = [c for a in word for c in compile_map(delta[a])]
    return BEGIN + start + steps + last + END


def bits_mod(k, word):
    delta = {str(b): [(2 * i + b) % k for i in range(k)] for b in [0, 1]}
    return compile_automaton(delta, 0, {0}, word)
