"""Frame simulator for M4 with stack dumps. usage: fr.py WORD"""
import sys
sys.setrecursionlimit(100000)
class Glide(Exception): pass
class Esc(Exception): pass
def visit(w, log=None, cap=None, ev=None):
    T = [int(c) for c in w] + [0] * 400
    cap = cap or len(w) + 300
    stack = []   # list of [s, q]
    hits = [0]
    def far():
        i = len(T) - 1
        while i >= 0 and T[i] == 0: i -= 1
        return i
    def call(s):
        q = s
        f0 = far()
        while T[q] == 0:
            q += 1
            if q > f0: raise Esc()
        fr = [s, q]; stack.append(fr)
        while True:
            fr[1] = q
            if q > cap: raise Glide()
            f = far()
            if T[q + 1] == 0:
                if q == f:
                    hits[0] += 1
                    if log is not None:
                        log.append(('hit', q, [tuple(x) for x in stack], ''.join(map(str, T[:f+2]))))
                T[q] = 0; T[q + 1] = 1; break
            T[q + 1] = 0
            r = call(q + 2)
            if ev is not None: ev.append((q+2, r))
            if r == 'B': T[q] = 0; T[q + 1] = 1; break
            if r == 'C': T[q] = 0; T[q + 1] = 1; q += 1; continue
            T[q] = 0; T[q + 1] = 0; q += 3
        stack.pop()
        for i in range(s, q - 1): T[i] = 1
        if q > s: T[q - 1] = 0
        n = q - s
        return 'D' if n == 0 else ('B' if n % 2 else 'C')
    try:
        r = call(0)
    except Glide: return 'G', hits[0], None
    except Esc: return 'E', hits[0], None
    out = ''.join(map(str, T)).rstrip('0')
    return r, hits[0], out
if __name__ == '__main__':
    log = []
    print(visit(sys.argv[1], log))
    for e in log:
        print(e[0], e[1], ' '.join('%d:%d' % x for x in e[2]))
        print('   ', e[3])
