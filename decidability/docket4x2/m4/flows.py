"""Signal counts per cell over M4's A visit, run on the machine.  For each cell k: N_k (head crossings
k -> k+1 going deeper), U_k (bounce-ups: B arriving from above on a 0), Dn_k (bounce-downs: B
arriving from below on a 1), the cell's first value.  usage: flows.py WORD"""
import sys, collections
T = {(0,0):(0,1,0),(0,1):(1,1,1),(1,0):(1,-1,2),(1,1):(0,1,0),(2,0):(1,-1,1),(2,1):(0,-1,3),(3,0):(0,-1,1),(3,1):None}
def flows(w, fuel=10**6):
    t = [int(c) for c in w] + [0] * 120
    x0 = list(t)
    p = 0; q = 0; came = 'above'
    N = collections.Counter(); U = collections.Counter(); Dn = collections.Counter()
    for _ in range(fuel):
        if p < 0: return ('BCD'[q-1] if q else 'A'), N, U, Dn, x0, t
        if p > len(w) + 100: return 'G', N, U, Dn, x0, t
        a = T[(q, t[p])]
        if a is None: return 'H', N, U, Dn, x0, t
        x, d, q2 = a
        if q == 1 and t[p] == 0 and came == 'above': U[p] += 1
        if q == 1 and t[p] == 1 and came == 'below': Dn[p] += 1
        t[p] = x
        if d == 1: N[p] += 1
        came = 'above' if d == 1 else 'below'
        p += d; q = q2
    return '?', N, U, Dn, x0, t
if __name__ == '__main__':
    r, N, U, Dn, x0, t = flows(sys.argv[1])
    m = max(N) + 2
    print('result', r)
    print('k   ', ' '.join('%2d' % k for k in range(m)))
    print('x0  ', ' '.join('%2d' % x0[k] for k in range(m)))
    print('N   ', ' '.join('%2d' % N[k] for k in range(m)))
    print('U   ', ' '.join('%2d' % U[k] for k in range(m)))
    print('Dn  ', ' '.join('%2d' % Dn[k] for k in range(m)))
