"""Where an additive rank over a dumped certificate gets stuck.

    python3 stuck.py DUMP

Runs the level loop of ../lprank.py and prints the class transitions left,
with a shortest half-tape for each side state, so that the abstract loop the
labelling cannot rule out can be read off.
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from lprank import load, transitions, level


def reps(n, k, d):
    rep = [None] * k
    rep[0] = ""
    queue = [0]
    for a in queue:
        for x in range(n):
            b = d[a * n + x]
            if rep[b] is None:
                rep[b] = rep[a] + str(x)
                queue.append(b)
    return rep


def main():
    spec, m, n, kl, kr, dl, dr, nonhalt = load(sys.argv[1])
    live = transitions(spec, m, n, kl, kr, dl, dr, nonhalt)
    nc, nl, nr = len(nonhalt), kl * n, kr * n
    k = 0
    while live:
        strict, x = level(live, nc, nl, nr)
        if not strict:
            break
        k += 1
        gone = set(strict)
        live = [t for i, t in enumerate(live) if i not in gone]
    print(f"{spec}: sides {kl}x{kr}, {k} levels, {len(live)} left")
    lrep, rrep = reps(n, kl, dl), reps(n, kr, dr)
    def name(c):
        b = c % kr; c //= kr
        s = c % n; c //= n
        q = c % m; a = c // m
        return f"{lrep[a]:>6}[{chr(65+q)}{s}]{rrep[b][::-1]:<6}"
    for src, dst, near, far in sorted(live):
        print("  ", name(src), "->", name(dst))


if __name__ == "__main__":
    main()
