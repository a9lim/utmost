"""Crossing streaks at a fresh char for a periodic leader word [hand,
arithmetic only].  After an A crosses at class c (in S = {10,24,66,80}),
the next A, at phase gap g behind it, meets the char at eps(c) + 35 - g
(mod 84).  For a leader word (g_1, ..., g_p) repeated, a streak starting
at class c with gap index i ends when the class leaves S (absorbed) or
repeats a (class, index) state (a ghost: every later leader crosses).

python3 streaks.py p     (all words of length p over the six ether classes)
"""
import sys
from itertools import product

EPS = {10: 35, 24: 21, 66: 63, 80: 21}
G6 = [4, 18, 32, 46, 60, 74]


def streak(word, c, i):
    seen = set()
    n = 0
    while c in EPS:
        if (c, i) in seen:
            return None          # ghost
        seen.add((c, i))
        c = (EPS[c] + 35 - word[i]) % 84
        i = (i + 1) % len(word)
        n += 1
    return n


if __name__ == '__main__':
    p = int(sys.argv[1])
    best = {}
    for word in product(G6, repeat=p):
        if any(word[k:] + word[:k] < word for k in range(1, p)):
            continue             # one rotation per necklace
        ghost = False
        mx = 0
        for c in EPS:
            for i in range(p):
                s = streak(word, c, i)
                if s is None:
                    ghost = True
                else:
                    mx = max(mx, s)
        if not ghost:
            best.setdefault(mx, []).append(word)
    for mx in sorted(best):
        print('max streak %d with no ghost: %d words, e.g. %s' % (mx, len(best[mx]), best[mx][:6]))
