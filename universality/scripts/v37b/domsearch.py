"""v37b-mean2.md section 4: every in-place domain of B groups, by a pruned search.

A domain is a cyclic word u of B groups (B a multiple of P, sum B) at
alignment p (u_0 read at phase p) whose emission is u again rotated by r:
E_j = u_{(j + r) mod B}, E_0 the first child of u_0.  Then u is in place at
every lag = r (mod P).  We rotate so that u_0 emits at least one t, guess the
s that wrap onto E_0 (one more than the emissions with no t at the end), and
assign u_0, u_1, ... in order: an output E_j fixes u_{(j + r) mod B}, so the
search is a recurrence with ~|r| free entries; r runs over (-B/2, B/2].

    python3 domsearch.py QS B           (prints every domain once)
"""
import sys


def search(qs, B, verbose=False):
    P = len(qs)
    qmax = max(qs)
    sols = set()
    for p in range(P):
        q = [qs[(p + k) % P] for k in range(B)]
        for r in range(-(B // 2) + 1, B // 2 + 1):
            for w0 in range(1, qmax + 2):   # E_0 = w0 = 1 + emissions with no t at the end
                u = [None] * B
                forced = {}
                out = []

                def emit(k, a, L):
                    b = q[k] - a
                    new = []
                    if b >= 1:
                        new.append(w0 if k == 0 else L + 1)
                        new.extend([0] * (b - 1))
                        L = 0
                    else:
                        L += 1
                    return new, L

                def dfs(k, L, s):
                    if k == B:
                        if len(out) != B or L != w0 - 1 or s != B:
                            return
                        sols.add((p, r, tuple(u)))
                        return
                    rem = B - k
                    if k in forced:
                        choices = [forced[k]]
                    else:
                        choices = range(0, q[k] + 1)
                    for a in choices:
                        if a > q[k]:
                            continue
                        if k == 0 and q[0] - a < 1:
                            continue
                        if s + a > B or s + a + (rem - 1) * qmax < B:
                            continue
                        u[k] = a
                        new, L2 = emit(k, a, L)
                        j0 = len(out)
                        ok = True
                        added = []
                        for i, v in enumerate(new):
                            j = j0 + i
                            if j >= B:
                                ok = False
                                break
                            t = (j + r) % B
                            if t <= k:
                                if u[t] != v:
                                    ok = False
                                    break
                            else:
                                if t in forced:
                                    if forced[t] != v:
                                        ok = False
                                        break
                                else:
                                    forced[t] = v
                                    added.append(t)
                        if ok:
                            out.extend(new)
                            dfs(k + 1, L2, s + a)
                            del out[j0:]
                        for t in added:
                            del forced[t]
                        u[k] = None

                dfs(0, 0, 0)
    return sols


def canon(qs, p, r, u):
    """Least rotation of (u, p) with the lag of its new first group, mod P.
    Rotating by i moves the reference group to u_i, whose first child is
    D(i - 1) places on: r_i = r + D(i - 1) - i."""
    P, B = len(qs), len(u)
    best = None
    D = 0
    for i in range(B):
        cand = (tuple(u[i:] + u[:i]), (p + i) % P, (r + D - i) % P)
        if best is None or cand[:2] < best[:2]:
            best = cand
        D += qs[(p + i) % P] - u[i]
    return best


def classes(qs, B):
    out = {}
    for p, r, u in search(qs, B):
        w, pp, rr = canon(qs, p, r, list(u))
        out.setdefault((w, pp), set()).add(rr)
    return out


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    B = int(sys.argv[2])
    cl = classes(qs, B)
    print(qs, 'B', B, 'domains', len(cl))
    for (u, p), rs in sorted(cl.items()):
        print('  ', ''.join(map(str, u)), 'p', p, 'lag mod P', sorted(rs))
