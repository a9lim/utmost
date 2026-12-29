"""A long unary tape of pairs read by the g = 606 read point, exact CA
against the clean model: a word over {0, 1} with 0 -> within-pair n in
{5, 7, 9} (cycled), 1 -> n = 6 (n counted from L = 273), the spacing
between pairs drawn from `between`.  Prints, per pair, the route and the
data that cross the rest of the tape, and whether the exact run agrees.

python3 longtape.py WORD [seed]
"""
import sys
import random
import slib
import readpt
import multi

ZERO = [5, 7, 9]


def tape(word, seed=1, between=range(5, 30)):
    rnd = random.Random(seed)
    ns, z = [], 0
    for i, b in enumerate(word):
        if b == '1':
            ns.append(6)
        else:
            ns.append(ZERO[z % 3])
            z += 1
        if i + 1 < len(word):
            ns.append(rnd.choice(list(between)))
    return [273 + 42 * n for n in ns]


if __name__ == '__main__':
    word = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    Ls = tape(word, seed)
    K = 9 * len(word) + 6
    f, out, items = readpt.run(606, 38, K, Ls, extra=1200)
    evs, objs, ok = multi.replay(items, K, maxev=20000)
    pred = [(nm, v) for nm, v, tg in objs]
    same = bool(ok and slib.matches(f, pred))
    nd, ds, left, stay = readpt.summary(out, items)
    print('word %s  chars %d  leaders %d  exact %s  leftover stay=%s left=%s' % (
        word, 2 * len(word), K, 'agrees' if same else 'DIFFERS', ' '.join(stay) or '-', ' '.join(left) or '-'))
    # per pair: D1 + c(2j) event and data crossing the last char
    last = 'c%d' % (2 * len(word))
    crossers = []
    for e in evs:
        tm, t1, g1, t2, g2, cls, new = e
        if g1 == 'D1' and g2 == 'Ebar':
            print('  pair %-3s t=%6d  %s' % (t2, tm, ' '.join(n for tg, n in new)))
        if t2 == last and g1 == 'A' and 'A' in [n for tg, n in new]:
            crossers.append((tm, t1))
    print('  data reaching the last char (time, tag):', crossers)
