"""Holes in a two-gun cavity: run the cavity to steady state, delete k
consecutive A's of gun 1's internal stream (k = 7: width 42 = 0 mod 14, so
the edit is ether-consistent) or k consecutive B's of gun 2's (k = 7: 56),
then follow the gun-frame meeting zone and the two external streams.

python3 -I holes.py L T_settle A|B k first [periods]
  first: index (from gun 1 for A's, from gun 2 for B's) of the first deleted
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav


def external(run, g1, g2, span=900):
    """Defect widths/positions left of gun 1 and right of gun 2 (gun frame)."""
    p1 = int(g1 - 20 * run.t / 77)
    p2 = int(g2 - 20 * run.t / 77)
    L = run.defects(p1 - span, p1 - 60)
    R = run.defects(p2 + 60, p2 + span)
    return ([(a - p1, w) for a, b, w in L], [(a - p2, w) for a, b, w in R])


def main():
    L, Ts, kind, k, first = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    P = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    T = Ts + 77 * (P + 2)
    row, lead = cav.build([('g', 'gun', 0, 0), ('g', 'gun', 0, L)], T)
    g1, g2 = cav.gun_cores(row, 2)
    r = cav.Run(row)
    r.go(Ts)
    base_ext = external(r, g1, g2)
    print('before', cav.meet(r, g1, g2))
    # find the stream objects
    p1 = int(g1 - 20 * r.t / 77)
    p2 = int(g2 - 20 * r.t / 77)
    objs = r.objects(p1 + 40, p2 + 400)
    s, off = r.string()
    if kind == 'A':
        As = [ab for nm, v, ab in objs if nm == 'A' and ab[0] < p2 - 60]
        sel = As[first:first + k]
        assert len(sel) == k, (len(As), As)
        lo, hi = sel[0][0], sel[-1][1]
    else:
        # gun 2's B's merge into width-4 defects of four B's each (4 x 8 =
        # 32 = 4 mod 14); k such clumps, counted from gun 2 leftward, are
        # deleted (k = 7: 28 B's, width 0 mod 14)
        ds = [d for d in r.defects(p1 + 40, p2 - 60) if d[2] == 4]
        ds = ds[::-1][first:first + k]
        assert len(ds) == k, ds
        lo, hi = ds[-1][0], ds[0][1]
        k = 4 * k
    s2 = cav.delete_run(s, lo + off, hi + off)
    r.x = int(s2, 2)
    s2 = s2  # noqa
    print('deleted %d %s at %d..%d (gun frame %d..%d)' % (k, kind, lo, hi, lo - p1, hi - p1))
    for i in range(P):
        m = cav.meet(r, g1, g2)
        ext = external(r, g1, g2)
        print(r.t, m, 'extL', 'same' if ext[0] == base_ext[0] else ext[0][:6],
              'extR', 'same' if ext[1] == base_ext[1] else ext[1][:6], flush=True)


if __name__ == '__main__':
    main()
