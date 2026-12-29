import sys, collections, re
import gm
def red(U):
    U = tuple(U); i = 0
    while True:
        if i < len(U) and U[i] == 0: i += 1
        elif i + 1 < len(U) and U[i] == 1 and U[i+1] == 1: i += 2
        else: return U[i:]
def norm(q):
    if q in ('H', 'I'): return q
    return (red(q[0]), q[1])
def op(m, q): return gm.R(m + 2, 1, q)
def s(q):
    if q in ('H','I'): return q
    w = ''.join(map(str, q[0])) if q[0] else 'e'
    return w + ('|' + str(q[1]) if q[1] else '')
K = 14; ZMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
start = ((), None)
seen = {start}; todo = [start]; table = {}
while todo:
    q = todo.pop()
    for x in range(K + 1):
        r = norm(op(x, q))
        table[(q, x)] = r
        if r not in ('H', 'I') and r not in seen and r[0].count(0) <= ZMAX:
            seen.add(r); todo.append(r)
def pat(w):  # zero runs -> 0*
    return re.sub(r'0+', '0+', w)
groups = collections.defaultdict(list)
for q in seen: groups[(pat(s(q)))].append(s(q))
for k in sorted(groups, key=lambda k: (len(k), k)): print(k, sorted(groups[k], key=len)[:6])
print(len(seen))
