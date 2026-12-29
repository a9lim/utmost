"""A uniform leader stream against a multi-char unary tape, exact CA and
clean model, with the clean event log compressed per char.

python3 multi.py g c1 K n1,n2,...  [Lbase]
  char k+1 sits at L = Lbase + 42 n_k from char k (d = 21); Lbase 1281
  (85 cells) by default.
"""
import sys
import slib
import st
import readpt


def replay(items, K, maxev=2000):
    """Clean model with tags: leaders a0.. (a0 first to arrive), chars
    c1..; products inherit tags.  Returns ([(t, tag1, g1, tag2, g2, phi
    class, [(tag, name)])], final objects, ok)."""
    objs = []
    for i, (n, v) in enumerate(items):
        tg = ('a%d' % (K - 1 - i)) if n == 'A' else ('c%d' % (i - K + 1))
        objs.append((n, st.canon(n, v), tg))
    t = 0
    evs = []
    for _ in range(maxev):
        best = None
        for i in range(len(objs) - 1):
            (g1, v1, _), (g2, v2, _) = objs[i], objs[i + 1]
            if g1 not in st.LIB or g2 not in st.LIB or slib.vel(g1) <= slib.vel(g2):
                continue
            tm = slib.meet_time(g1, v1, g2, v2, t)
            if best is None or tm < best[0]:
                best = (tm, i)
        if best is None:
            return evs, objs, True
        tm, i = best
        (g1, v1, t1), (g2, v2, t2) = objs[i], objs[i + 1]
        outs, ok = slib.isolated(g1, v1, g2, v2)
        new = []
        for n, v in outs:
            fam = st.LIB[n].fam if n in st.LIB else '?'
            if fam == 'A':
                tg = t1 if st.LIB[g1].fam == 'A' else t1 + '*'
            elif n in st.LIB and slib.vel(n) < -0.3:
                tg = t2 if slib.vel(g2) < -0.3 else t1 + '<' if st.LIB[g1].fam != 'A' else t2 + '<'
            else:
                tg = t2 if st.LIB[g1].fam == 'A' else t1 + '+' + t2
            new.append((n, v, tg))
        cls = (slib.phi(v2) - slib.phi(v1)) % slib.m_of(g2) if st.LIB[g1].fam == 'A' else None
        evs.append((int(tm), t1, g1, t2, g2, cls, [(tg, n) for n, v, tg in new]))
        objs[i:i + 2] = new
        t = max(t, int(tm))
        if not ok:
            return evs, objs, False
    return evs, objs, False


if __name__ == '__main__':
    g, c1, K = map(int, sys.argv[1:4])
    ns = [int(z) for z in sys.argv[4].split(',')]
    Lb = int(sys.argv[5]) if len(sys.argv) > 5 else 1281
    Ls = [Lb + 42 * n for n in ns]
    f, out, items = readpt.run(g, c1, K, Ls, extra=900)
    nd, ds, left, stay = readpt.summary(out, items)
    print('exact: data=%d left=%s stay=%s' % (nd, ' '.join(left), ' '.join(stay)))
    pred, ev, status = slib.clean(items, maxev=2000)
    m = slib.matches(f, pred) if status == 'ok' else None
    print('clean %s, %s, %d events' % (status, 'same' if m else 'DIFF', len(ev)))
    evs, objs, ok = replay(items, K)
    for (tm, t1, g1, t2, g2, cls, new) in evs:
        print('t=%6d  %s:%s + %s:%s%s -> %s' % (tm, t1, g1, t2, g2,
              '' if cls is None else ' [%d]' % cls,
              ' '.join('%s:%s' % (tg, n) for tg, n in new) or '()'))
    print('final:', ' '.join('%s:%s' % (tg, n) for n, v, tg in objs))
