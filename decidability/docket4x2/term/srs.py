"""Plain string rewriting: parse a rule file, rewrite leftmost-innermost, and
check an encoding against a reference map.

Rule file format (one rule per line, '#' comments):
    V 0 1 0 -> S 0
    S 0 0 0 1 -> S          # rhs may be empty: '->' alone at the end
Symbols are whitespace-separated names.
"""
import sys


def parse(path):
    rules = []
    for line in open(path):
        line = line.split('#')[0].strip()
        if not line:
            continue
        lhs, rhs = line.split('->')
        rules.append((tuple(lhs.split()), tuple(rhs.split())))
    return rules


def step(rules, w):
    """One rewrite step at the leftmost position where some rule matches."""
    n = len(w)
    for i in range(n):
        for l, r in rules:
            if tuple(w[i:i + len(l)]) == l:
                return w[:i] + list(r) + w[i + len(l):]
    return None


def normal(rules, w, fuel=100000):
    for _ in range(fuel):
        w2 = step(rules, w)
        if w2 is None:
            return w
        w = w2
    return 'long'


if __name__ == '__main__':
    rules = parse(sys.argv[1])
    w = sys.argv[2].split()
    k = 0
    while w is not None and k < 200:
        print(' '.join(w))
        w = step(rules, w)
        k += 1
