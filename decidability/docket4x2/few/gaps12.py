"""#12: the pass map on gap lists. w = 1 0^g1 1 0^g2 1 ... 0^gn 1 (nearest first), then blanks.
Prints gaps -> result gaps (ret), or the outcome. Few lane, 4x2-few.md section 12."""
import itertools, sys
from pass12 import onepass
def word(gs, tail='1'):
    return '1' + ''.join('0' * g + '1' for g in gs)
def gaps(w):
    w = w.rstrip('0')
    assert w[0] == '1'
    out, k = [], 0
    for c in w[1:]:
        if c == '0':
            k += 1
        else:
            out.append(k); k = 0
    return out
def classify(gs):
    w = word(gs)
    r, nw, sh, t = onepass(w + '0' * 4, 20000)
    if r != 'ret':
        return r
    return gaps(nw)
if __name__ == '__main__':
    mx = int(sys.argv[1]); n = int(sys.argv[2])
    for gs in itertools.product(range(mx + 1), repeat=n):
        if gs[0] == 0:
            continue
        print(gs, '->', classify(list(gs)))
