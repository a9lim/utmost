#!/usr/bin/env python3
"""pcheck.py SPEC PATTERNFILE: sampled closure check of a pattern union. Each `(X)*` is expanded
0..2 times, each `.*` with a few words; the instance is stepped once and looked up in the union.
Prints the patterns with an instance that halts or leaves the union, with the instance."""
import re, sys, itertools, random

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

def split(p):
    q, rest = p.split(':', 1)
    i = rest.index('['); j = rest.index(']', i)
    return q, rest[:i], int(rest[i + 1:j]), rest[j + 1:]

def compile_pat(p):
    q, L, h, R = split(p)
    return q, re.compile('(?:%s)' % L), h, re.compile('(?:%s)' % R)

def member(cp, q, left, h, right):
    """left: tape-order word (leading zeros stripped), right: trailing zeros stripped."""
    for (pq, Lr, ph, Rr) in cp:
        if pq != q and q not in pq: continue
        if ph != h: continue
        if not any(Lr.fullmatch('0' * n + left) for n in range(0, 8)): continue
        if not any(Rr.fullmatch(right + '0' * n) for n in range(0, 8)): continue
        return True
    return False

WORDS = ['', '0', '1', '01', '10', '11', '011', '110', '0110', '1101', '10011', '11011']

def expand(rx, rnd):
    """Instances of a simple regex made of literals, (X)* groups and .* ."""
    toks = re.findall(r'\.\*|\([01]+\)\*|[01]', rx)
    assert ''.join(toks) == rx, (rx, toks)
    opts = []
    for t in toks:
        if t == '.*': opts.append(WORDS)
        elif t.startswith('('): u = t[1:-2]; opts.append([u * k for k in range(3)])
        else: opts.append([t])
    for combo in itertools.product(*opts):
        yield ''.join(combo)

def main():
    spec, pf = sys.argv[1], sys.argv[2]
    T = parse(spec)
    pats = [l.strip() for l in open(pf) if l.strip() and not l.startswith('#')]
    cp = [compile_pat(p) for p in pats]
    rnd = random.Random(1)
    bad = 0
    for p in pats:
        q, L, h, R = split(p)
        for qq in q:
            for l in expand(L, rnd):
                for r in expand(R, rnd):
                    a = T[(ord(qq) - 65, h)]
                    if a is None:
                        print('HALT', p, '%s:%s[%d]%s' % (qq, l, h, r)); bad += 1; break
                    w, d, nq = a
                    cells = list(l) + [str(w)] + list(r)
                    hp = len(l) + d
                    if hp < 0: cells.insert(0, '0'); hp = 0
                    if hp >= len(cells): cells.append('0')
                    nl = ''.join(cells[:hp]).lstrip('0'); nh = int(cells[hp]); nr = ''.join(cells[hp + 1:]).rstrip('0')
                    if not member(cp, 'ABCD'[nq], nl, nh, nr):
                        print('LEAVES', p, '%s:%s[%d]%s -> %s:%s[%d]%s' % (qq, l, h, r, 'ABCD'[nq], nl, nh, nr)); bad += 1
                        break
                else:
                    continue
                break
    print('bad', bad)
main()
