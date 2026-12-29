import itertools, collections, sys
import fm
from red import red
def cap(W, c=3):
    out = []; z = 0
    for x in W:
        if x == 0: z += 1
        else:
            out += [0] * min(z, c); z = 0; out.append(x)
    return tuple(out + [0] * min(z, c))
def norm(q):
    if q is fm.HALT: return 'H'
    return (cap(red(q[0])), q[1])
def s(q):
    if q == 'H': return 'HALT'
    return (''.join(map(str, q[0])) or 'e') + ('|' + str(q[1]) if q[1] else '')
start = ((), None)
seen = {start}; todo = [start]; table = {}
while todo:
    q = todo.pop()
    for x in range(3):
        r = norm(fm.OPS[x](q))
        table[(q, x)] = r
        if r != 'H' and r not in seen: seen.add(r); todo.append(r)
print(len(seen), 'reduced capped states')
for q in sorted(seen, key=lambda q: (len(q[0]), q[0], str(q[1]))):
    print('%-10s' % s(q), '  '.join('%s->%-10s' % (x, s(table[(q, x)])) for x in range(3)))
