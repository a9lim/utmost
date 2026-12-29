"""M4's left visit as frames (decidability/targets/4x2-m4.md section 5).  Call(s): skip 0s to the
first 1, then frames q: base when T[q+1] = 0 (write 01, final); else T[q+1] := 0, sub Call(q+2),
then B: write 01, final; C: T[q] := 0, T[q+1] := 1, next frame q+1; D: T[q], T[q+1] := 0, 0,
next frame q+3.  On return the cells s .. q_m - 2 become 1 and q_m - 1 becomes 0; the state is D
(q_m = s), B (q_m - s odd), C (even).  Far frames (a frame at q with T[q+1..] = 1 0^a 1 $) are
logged.  usage: frames.py WORD [-v]"""
import sys
sys.setrecursionlimit(100000)
class Glide(Exception): pass
class Esc(Exception): pass
def visit(w, log=None, depthcap=None):
    T = [int(c) for c in w] + [0] * 400
    cap = depthcap or len(w) + 300
    hits = [0]
    def far():
        i = len(T) - 1
        while i >= 0 and T[i] == 0: i -= 1
        return i
    def call(s, d):
        q = s
        f0 = far()
        while T[q] == 0:
            q += 1
            if q > f0: raise Esc()
        while True:
            if q > cap: raise Glide()
            f = far()
            if log is not None and T[q + 1] == 1:
                j = q + 2
                while j <= f and T[j] == 0: j += 1
                if j == f: log.append(('far', q, f, f - q - 2, d, ''.join(map(str, T[max(0, q - 8):f + 1]))))
            if T[q + 1] == 0:
                if q == f:
                    hits[0] += 1
                    if log is not None: log.append(('hit', q, f, d))
                T[q] = 0; T[q + 1] = 1; break
            T[q + 1] = 0
            r = call(q + 2, d + 1)
            if r == 'B': T[q] = 0; T[q + 1] = 1; break
            if r == 'C': T[q] = 0; T[q + 1] = 1; q += 1; continue
            T[q] = 0; T[q + 1] = 0; q += 3
        for i in range(s, q - 1): T[i] = 1
        if q > s: T[q - 1] = 0
        n = q - s
        return 'D' if n == 0 else ('B' if n % 2 else 'C')
    try:
        r = call(0, 0)
    except Glide: return 'G', hits[0], None
    except Esc: return 'E', hits[0], None
    out = ''.join(map(str, T)).rstrip('0')
    return r, hits[0], out
if __name__ == '__main__':
    log = []
    r, h, out = visit(sys.argv[1], log)
    print(r, 'hits', h, out)
    for e in log: print(*e)
