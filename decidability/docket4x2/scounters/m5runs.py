"""M5's D in run-length form: a no-00 word is 1^c0 0 1^c1 0 ... 0 1^cr (c0 >= 0, ci >= 1),
written (c0;c1;...;cr). Prints D on families given as python expressions of runs."""
import sys
from m5chain import D
def runs(w):
    s = ''.join(map(str, w)); return tuple(len(r) for r in s.split('0')) if s else ()
def word(rs):
    return tuple(int(c) for c in '0'.join('1' * r for r in rs))
def show(rs):
    r, u = D(word(rs))
    return '%-22s -> %s %s' % (';'.join(map(str, rs)), r, ';'.join(map(str, runs(u))) if u else '')
for e in sys.argv[1:]:
    for rs in eval(e): print(show(rs))
    print()
