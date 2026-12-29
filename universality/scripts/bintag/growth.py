"""How long Neary's binary tag word gets per simulated cyclic tag step.

Runs `simulate_objects` (run-length chunks) and records, at each data read,
the number of letters in the binary tag word.  Usage: python3 growth.py
"""
import bintag
from collections import deque


def lengths(prog, word, nsteps):
    u, d, s = bintag.neary_u(prog)
    tr = bintag.tracks_of(u, d)
    q = deque()

    def push(item):
        if item == 'B' or not q or q[-1] == 'B':
            q.append(item)
        else:
            q[-1] += item

    for x in word:
        for c in bintag.OBJ[x]:
            push('B' if c == 'B' else 1)
    z = 0
    left = 0
    out = []
    L = len(u)
    while q and len(out) < nsteps:
        if left == 0:
            if q[0] != 'B':
                left = 1
            else:
                a = 0
                while q[a] == 'B':
                    a += 1
                left = 5
                if a in (2, 3):
                    letters = sum(1 if it == 'B' else it * L for it in q)
                    out.append(letters)
        left -= 1
        item = q.popleft()
        if item == 'B':
            if z > 0:
                z -= 1
            else:
                push('B')
                z = d - 1
        else:
            t = tr[z]
            if all(x == 'c' for x in t):
                push(item * len(t))
            else:
                for _ in range(item):
                    for x in t:
                        push('B' if x == 'b' else 1)
    return d, len(u), out


if __name__ == '__main__':
    for prog, word in [([[1], [0, 1]], [1, 1]),
                       ([[0, 1, 1], [1], [], [1, 0]], [1, 0, 1]),
                       ([[1, 1], [0]], [1])]:
        d, U, out = lengths(prog, word, 14)
        print(prog, word, 'd =', d, '|u| =', U)
        print('   letters at each data read:',
              ' '.join(f'{x:.2e}' for x in out))
