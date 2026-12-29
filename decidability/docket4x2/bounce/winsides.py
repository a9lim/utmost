"""winsides.py R [wall] : side automata knowing the R nearest cells exactly (B beyond the support),
and optionally whether the support holds a wall (two equal neighbours). Prints `kl kr dl dr`."""
import sys
def side(r, wall, n=2):
    start = ('B' * r, False, False)  # (window nearest first, seen, wall)
    idx = {start: 0}; order = [start]; d = []; i = 0
    while i < len(order):
        win, seen, wl = order[i]
        for x in range(n):
            if not seen and x == 0:
                nxt = (win, False, False)
            else:
                nw = (str(x) + win)[:r]
                w2 = wl or (seen and win[0] == str(x)) if wall else False
                nxt = (nw, True, w2)
            if nxt not in idx: idx[nxt] = len(order); order.append(nxt)
            d.append(idx[nxt])
        i += 1
    return len(order), d, order
r = int(sys.argv[1]); wall = len(sys.argv) > 2
k, d, order = side(r, wall)
print('%d\t%d\t%s\t%s' % (k, k, ','.join(map(str, d)), ','.join(map(str, d))))
print(order, file=sys.stderr)
