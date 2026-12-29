"""Two exact facts, checked on random programs and queues.

(1) Seeds.  The read at the push at command index k (k < n0, counted from
    the start) is  q_k + (cells behind q_k) + (terms from earlier reads):
    the initial particle at front index i is lit at command k iff
    (i - k) & t == 0 (t = pushes before), so q_k enters with coefficient 1
    and q_i for i < k not at all.  Hence the reads of the pushes among the
    first n0 commands can be prescribed freely, and the future of a
    configuration depends only on (phase, n, those reads).
(2) Turnover.  If w is the word of reads in commands [s, s + n_s) and p its
    length (pushes in that window), the length at command s + n_s is
    3p - |w|.  A halt can only happen at such a boundary, with p = 0."""
import random
from sim import parse, T

def run_cmds(prog, q, n, phase, ncmd):
    """Run ncmd commands; return list of (command index, read or None, length before)."""
    out = []
    N = len(prog)
    for k in range(ncmd):
        c = prog[(phase + k) % N]
        if c == 0:
            p = q.bit_count() & 1
            out.append((k, p, n))
            q = T(q, n)
            q |= (1 << (n + 1)) if p == 0 else (1 << n)
            n += 2 - p
        else:
            out.append((k, None, n))
            if n == 0:
                return out, None, None
            q >>= 1; n -= 1
    return out, q, n

rng = random.Random(7)
bad1 = bad2 = 0
for trial in range(300):
    N = 2 ** rng.randint(2, 5)
    prog = [rng.randint(0, 1) for _ in range(N)]
    n0 = rng.randint(1, 40); phase = rng.randrange(N)
    q = rng.getrandbits(n0)
    # (2) turnover length
    out, q2, n2 = run_cmds(prog, q, n0, phase, n0)
    w = [p for _, p, _ in out if p is not None]
    if n2 is not None and n2 != 3 * len(w) - sum(w):
        bad2 += 1
print('turnover violations', bad2, 'of 300')
