"""Spacing of an Ebar tape after n crossings, exact CA: X world is rigid,
Y world closes a (21, 63) adjacency by 84/15 = 5.6 cells per crossing.

python3 drift.py
"""
import tlib  # sets sys.path
import st


def spacing(c1, g, nA, word, gapE):
    spec = [('A', (nA - 1 - k) * g, 0) for k in range(nA)]
    P = c1
    spec.append(('Ebar', P % 84, 60))
    for d in word:
        P += d
        spec.append(('Ebar', P % 84, gapE))
    items, t0 = tlib.build(spec)
    span = items[-1][1][1] - items[0][1][1]
    T = int(span / 0.9) + 800
    f = st.Field(items, t0, margin=2 * T + 1200)
    f.run(T)
    out = f.identify()
    eb = [ab[0] for n, v, ab in out if n == 'Ebar']
    names = [n for n, v, ab in out]
    if names.count('Ebar') != len(word) + 1 or names.count('A') != nA:
        return None
    return [b - a for a, b in zip(eb, eb[1:])]


if __name__ == '__main__':
    for label, c1, g, word in (('X', 80, 228, [21, 35, 21, 35]),
                               ('Y', 24, 284, [21, 63, 21, 63])):
        print(label, 'world, word', word)
        for nA in (0, 1, 2, 4, 8, 12, 16, 20, 24):
            if nA == 0:
                # spacing at t0 of the same layout
                spec = [('Ebar', c1 % 84, 0)]
                P = c1
                for d in word:
                    P += d
                    spec.append(('Ebar', P % 84, 150))
                items, t0 = tlib.build(spec)
                xs = [st.core_at(st.LIB[n], v, t0)[0] for n, v in items]
                print('   n=0 ', [b - a for a, b in zip(xs, xs[1:])])
                continue
            print('   n=%-3d' % nA, spacing(c1, g, nA, word, 150))
