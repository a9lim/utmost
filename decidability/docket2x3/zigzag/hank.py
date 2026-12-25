"""Hankel rank of the settling time of a machine, as a function of the two
half-tapes, for each state and head symbol.

    python3 hank.py SPEC MAXLEN [steps|turns]

Rows: left words (far end first) of length <= MAXLEN, without leading blanks;
columns: right words (nearest the head first) without trailing blanks.  The
entry is the number of steps until the machine halts or is about to run left
over a blank half-tape for ever.  The rank is taken modulo a large prime.
"""
import sys, itertools
from sim import parse

P = (1 << 61) - 1


def settle(t, q, left, s, right, cap=200000):
    left = list(left); right = list(reversed(right))
    steps = 0
    while steps < cap:
        if not any(left) and loops_left(t, q, s):
            return steps
        a = t[q][s]
        if a is None:
            return steps + 1
        w, d, p = a
        if d == "R":
            left.append(w); s = right.pop() if right else 0
        else:
            right.append(w); s = left.pop() if left else 0
        q = p; steps += 1
    raise RuntimeError("cap")


def loops_left(t, q, s):
    """With a blank left half-tape: does (q, s) run left for ever?"""
    seen = set()
    while (q, s) not in seen:
        seen.add((q, s))
        a = t[q][s]
        if a is None or a[1] == "R":
            return False
        q, s = a[2], 0
    return True


def rank(M):
    M = [r[:] for r in M]; r = 0
    rows, cols = len(M), len(M[0])
    for c in range(cols):
        p = next((i for i in range(r, rows) if M[i][c] % P), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], P - 2, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % P for a, b in zip(M[i], M[r])]
        r += 1
        if r == rows:
            break
    return r


def words(L, lead):
    out = []
    for n in range(L + 1):
        for w in itertools.product(range(3), repeat=n):
            if n and w[0 if lead else -1] == 0:
                continue
            out.append(list(w))
    return out


def main():
    spec, L = sys.argv[1], int(sys.argv[2])
    t = parse(spec)
    for l in range(1, L + 1):
        U, V = words(l, True), words(l, False)
        out = []
        for q in range(len(t)):
            for s in range(3):
                H = [[settle(t, q, u, s, v) for v in V] for u in U]
                out.append(f"{chr(65+q)}{s}:{rank(H)}")
        print(f"len<={l} ({len(U)} words):", " ".join(out), flush=True)


if __name__ == "__main__":
    main()
