"""Single units (dipoles) in each placed domain: outcome and speed.

    python3 dipoles2.py QS B NCOPIES GENS
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dipoles import track  # noqa: E402
from walls import placed  # noqa: E402


def canon(u, p, P):
    """Placed domain up to rotation by multiples of... any rotation with the phase."""
    B = len(u)
    return min((tuple(u[i:] + u[:i]), (p + i) % P) for i in range(B))


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    P = len(qs)
    B, n, ngen = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    seen = set()
    for u, p, m in placed(qs, B):
        c = canon(list(u), p, P)
        if c in seen:
            continue
        seen.add(c)
        word = list(u) * n
        out = []
        for i in range(B * (n // 4), B * (n // 4) + B):
            for s in (1, -1):
                r = track(qs, word, m, p, [(i, s)], ngen)
                if r is None:
                    out.append('.')
                    continue
                end, hist = r
                if end[0] == 'halt':
                    out.append('h%d' % end[1])
                    continue
                pts = [(g, h[0][0]) for g, h in enumerate(hist) if h]
                if not pts:
                    out.append('0')   # annihilated / absorbed
                    continue
                g1, x1 = pts[-1]
                v = (x1 - i) / g1 if g1 else 0
                out.append(('+' if s > 0 else '-') + '%.2f' % v + ('/%d' % g1 if g1 < ngen - 1 else ''))
        print(''.join(map(str, u)), 'p', p, 'tail', m, ' '.join(out))
