"""M5's D in tokens a = 1, b = 01 (near first). usage: m5tok.py EXPR...  (EXPR evaluates to a
list of token strings)"""
import sys
from m5chain import D
def untok(t): return tuple(int(c) for c in t.replace('a', '1').replace('b', '01'))
def tok(w):
    s = ''.join(map(str, w)); out = ''; i = 0
    while i < len(s):
        if s[i] == '1': out += 'a'; i += 1
        elif s[i:i + 2] == '01': out += 'b'; i += 2
        else: out += '0'; i += 1
    return out
for e in sys.argv[1:]:
    for t in eval(e):
        r, u = D(untok(t))
        print('%-24s -> %s %s' % (t, r, tok(u) if u is not None else ''))
    print()
