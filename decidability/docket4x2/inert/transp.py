# Which near prefixes P are transparent: A(P X) = (tau(q), P' u) whenever A(X) = (q, u)?
import sys, itertools
import a4
from a4 import A, strip
def words(n): return (''.join(p) for p in itertools.product('01', repeat=n))
LP = int(sys.argv[1]); LX = int(sys.argv[2])
def main():
    Xs = [x for l in range(0, LX+1) for x in words(l) if (l == 0 or x[-1] == '1')]
    for lp in range(1, LP+1):
        for P in words(lp):
            ok = True; tab = {}
            for X in Xs:
                r = A(X)
                if isinstance(r, str): continue
                q, u = r
                s = A(P + X)
                if isinstance(s, str):
                    key = (q, s, None)
                else:
                    q2, v = s
                    if not v.endswith(u) and u != '':
                        ok = False; break
                    key = (q, q2, v[:len(v)-len(u)] if u else v)
                tab.setdefault(q, set()).add(key[1:])
            if ok:
                print(P, {q: sorted(map(str, t))[:4] for q, t in tab.items()})
a4.run(main)
