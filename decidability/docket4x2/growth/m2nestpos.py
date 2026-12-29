# how far right do calls of each kind start, relative to the input's far end?
# nest: the nested call F(u) at q+2 (u's first cell); report max (q+2) - far0 and
# also the max start of any call (sub-calls of tokens / 00) - far0.
import sys
from m2ev import run, words, strip
N = int(sys.argv[1])
for n in range(1, N+1):
    bn = (-99, None); bl = (-99, None)
    for x in words(n):
        o, v, log = run(x)
        f0 = len(strip(x)) - 1
        for e, q in log:
            if e == 'nest' and q + 2 - f0 > bn[0]: bn = (q + 2 - f0, x)
            if e in ('leaf','land','drop') and q - f0 > bl[0]: bl = (q - f0, x)
    sx = lambda w: ''.join('1' if c else '.' for c in w) if w else '-'
    print(n, 'nest', bn[0], sx(bn[1]), ' leaf', bl[0], sx(bl[1]))
