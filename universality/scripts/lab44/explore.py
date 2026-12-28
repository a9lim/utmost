"""Short probes of IPQ44's system: length trajectories and sensitivity."""
import random, sys
from sys_ipq import push, par

def run(prog, q, periods):
    """prog: list of 0 (push) / 1 (delete). Returns list of (len at period start), pis, halted."""
    lens, pis = [], []
    for _ in range(periods):
        lens.append(len(q))
        for c in prog:
            if c == 0:
                q, p = push(q)
                pis.append(p)
            else:
                if not q:
                    return lens, pis, True, q
                q = q[1:]
    return lens, pis, False, q

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    for trial in range(12):
        K = rng.randint(2, 4)
        N = 2 ** K
        npush = rng.randint(1, N - 1)
        # deletes ~ 1.5 * pushes
        prog = [0] * npush + [1] * (N - npush)
        rng.shuffle(prog)
        q = [rng.randint(0, 1) for _ in range(rng.randint(5, 20))]
        lens, pis, h, qf = run(prog, q[:], 300)
        # sensitivity: flip one bit
        q2 = q[:]; q2[rng.randrange(len(q2))] ^= 1
        lens2, pis2, h2, qf2 = run(prog, q2, 300)
        diff = [i for i in range(min(len(pis), len(pis2))) if pis[i] != pis2[i]]
        print('P', npush, 'D', N - npush, 'halt', h, len(lens), 'lens', lens[:6], '...', lens[-3:],
              'mean pi', round(sum(pis) / max(1, len(pis)), 3), '| flip: halt', h2, 'ndiff', len(diff), 'last diff', diff[-1] if diff else None, 'of', len(pis))
