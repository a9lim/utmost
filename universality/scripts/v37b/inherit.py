"""Section 3 of v37b-medium.md: is the stream a finite substitution?

Each group m past the initial word lies in the emission of one parent k
(D(k - 1) < m <= D(k)), as its j-th t.  If some finite description of a
group (its *state*) determines the states of its children, the stream is a
D0L system on states and whether a halting state ever appears is decidable.

State of a group k, with W a window width and N a modulus:
  - k mod N and A(k) mod N (A the prefix count of s);
  - when lam is an integer, u(k) = D(k) - lam * k;
  - the a of the W groups ending at k.
`check` builds the map (parent state, j) -> child state over long runs and
counts conflicts (two children of equal parent state and j that differ).

    python3 inherit.py QS N W [LAM] [runs]
"""
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stream import run, D_of  # noqa: E402


def states(qs, groups, tail, p0, nmax, N, W, lam):
    X0 = len(groups)
    a, b, end = run(qs, groups, tail, p0, nmax)
    D = D_of(b, X0)
    A = [0]
    for x in a:
        A.append(A[-1] + x)
    n = len(b)

    def st(k):  # k is 1-based, needs k <= n
        win = tuple(a[max(0, k - W):k])
        s = (k % N, A[k] % N, win)
        if lam:
            s = s + (D[k] - lam * k,)
        return s
    return a, D, n, st, end


def survivors(qs, runs, nmax, rng, tries=4000):
    """Initial words whose runs read nmax groups without halting."""
    P = len(qs)
    out = []
    for _ in range(tries):
        X0 = rng.randint(2, 12)
        groups = [rng.choice((0, 0, 1, 1, 2)) for _ in range(X0)]
        tail = rng.randint(0, 2)
        p0 = rng.randrange(P)
        a, b, end = run(qs, groups, tail, p0, min(nmax, 3000))
        if end in ('ok', 'cap'):
            out.append((groups, tail, p0))
            if len(out) >= runs:
                break
    return out


def check(qs, N, W, lam=0, runs=40, nmax=60000, seed=1, words=None):
    rng = random.Random(seed)
    P = len(qs)
    table = {}
    conflicts = 0
    pairs = 0
    if words is None:
        words = survivors(qs, runs, nmax, rng)
    for groups, tail, p0 in words:
        X0 = len(groups)
        a, D, n, st, end = states(qs, groups, tail, p0, nmax, N, W, lam)
        if n <= X0 or D[X0] >= n:
            continue
        const = (X0, sum(groups) + tail, p0)  # the run's sector enters the rule
        # parents past the first two generations, children with full windows
        k0 = D[min(n, D[X0])] if D[X0] < n else n
        for k in range(k0 + W + 1, n + 1):
            lo, hi = D[k - 1], D[k]
            if hi > n:
                break
            ps = st(k)
            for j in range(1, hi - lo + 1):
                m = lo + j
                key = (const, ps, j)
                cs = st(m)
                pairs += 1
                if key in table:
                    if table[key] != cs:
                        conflicts += 1
                else:
                    table[key] = cs
    return pairs, conflicts, len(table)


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    N, W = int(sys.argv[2]), int(sys.argv[3])
    lam = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    runs = int(sys.argv[5]) if len(sys.argv) > 5 else 40
    print(qs, 'N', N, 'W', W, 'lam', lam, '(pairs, conflicts, states):', check(qs, N, W, lam, runs))
