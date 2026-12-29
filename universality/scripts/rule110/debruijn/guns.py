"""Stationary guns emitting A's or B's, by the de Bruijn diagram of F^P.

A lab-stationary gun of period (P, 0) has a (P, 0)-periodic stream on each
side.  At a fixed cell right of the gun the ether phase moves by -4P per
period and each A passing it by -6 (st.py's widths), so the A's emitted per
period number n_A = 4P (mod 7); left of it each B passing moves the phase by
+8, so n_B = 4P (mod 7) too.  Equivalently, consecutive A's (or B's) differ
by a time increment t = 2 (mod 7) along the gun's world line, with t >= 9
for A's (Martinez et al.'s staircase, A's 6 cells apart) and t >= 16 for B's
(B's 8 cells apart; t = 9 overlaps).  A stream with one ether-consistent
increment pattern is one necklace of increments summing to P.

For each such necklace this builds the stream's ring (streams.py, checked
by simulation) and asks dbd:
  A stream: --back from it, with source = target = the stream.  NONE means
    no (P, 0)-periodic row has this A stream on its right and anything else
    (ether, B's, any other stream, a defect A's pass through) on its left:
    no gun at period P emits it, whatever it emits leftward.
  B stream: forward from it.  NONE means nothing but the stream itself can
    lie right of it: no gun at period P emits it, whatever it emits
    rightward.

python3 -I guns.py Pmin Pmax [--threads T] [--only A|B] [--dry]
    single-glider streams (one per increment necklace), as above
python3 -I guns.py Pmin Pmax --rings [--threads T] [--only A|B] [--dry]
    every stream of the family: all rings invariant under the glider's
    period and (P, 0) (rings.c), compact packings and non-ether backgrounds
    of the family included
"""
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import streams

BIN = os.environ.get('DBL_BIN', '/private/tmp/claude-501/s/108434598446/scratchpad/dbl')


def necklaces(P, tmin):
    """Necklaces (tuples, canonical rotation) of increments t = 2 mod 7,
    t >= tmin, summing to P."""
    out = set()

    def rec(rem, cur):
        if rem == 0:
            if cur:
                r = tuple(cur)
                out.add(min(r[i:] + r[:i] for i in range(len(r))))
            return
        t = tmin
        while t <= rem:
            rec(rem - t, cur + [t])
            t += 7

    rec(P, [])
    return sorted(out)


def run(P, word, back, threads):
    exe = 'dbd' if P <= 31 else ('dbdm' if P == 32 else 'dbdw')
    cmd = [os.path.join(BIN, exe), str(P), '0', word, word, '--threads', str(threads)]
    if back:
        cmd.append('--back')
    t = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True)
    lines = [l for l in r.stdout.splitlines() if l.startswith(('RESULT', 'HIT', 'DEEP'))]
    return lines, time.time() - t


def family_rings(P, g):
    """All rings of the glider family g ('A': (3, 2), 'B': (4, -2)) that are
    (P, 0)-periodic, one per stream (rings.c), zeros and pure ether left
    out."""
    from math import gcd
    gp, gd = (3, 2) if g == 'A' else (4, -2)
    S = 2 * P // gcd(P, 3) if g == 'A' else 2 * P // gcd(P, 4)
    r = subprocess.run([os.path.join(BIN, 'rings'), str(gp), str(gd), str(P), str(S)],
                       capture_output=True, text=True)
    out = []
    ES2 = ES * 20
    for line in r.stdout.split():
        if set(line) <= {'0'}:
            continue
        if len(line) % 14 == 0 and line in ES2:
            continue   # ether itself
        out.append(line)
    return out


ES = '00010011011111'


def main_rings(P0, P1, threads, only, dry):
    for P in range(P0, P1 + 1):
        for g, back in (('A', True), ('B', False)):
            if only and g != only:
                continue
            for ring in family_rings(P, g):
                if dry:
                    print('P=%d %s ring %s' % (P, g, ring), flush=True)
                    continue
                lines, dt = run(P, ring, back, threads)
                print('P=%d %s ring %s: %s [%.1f s]' % (P, g, ring, ' | '.join(lines), dt), flush=True)


if __name__ == '__main__' and '--rings' in sys.argv:
    a = sys.argv[1:]
    threads = int(a[a.index('--threads') + 1]) if '--threads' in a else 8
    only = a[a.index('--only') + 1] if '--only' in a else None
    main_rings(int(a[0]), int(a[1]), threads, only, '--dry' in a)
    sys.exit(0)

if __name__ == '__main__':
    a = sys.argv[1:]
    P0, P1 = int(a[0]), int(a[1])
    threads = int(a[a.index('--threads') + 1]) if '--threads' in a else 8
    only = a[a.index('--only') + 1] if '--only' in a else None
    dry = '--dry' in a
    for P in range(P0, P1 + 1):
        for g, tmin, back in (('A', 9, True), ('B', 16, False)):
            if only and g != only:
                continue
            for neck in necklaces(P, tmin):
                ring, S = streams.stream_ring(g, list(neck), P)
                if dry:
                    print('P=%d %s %s ring %d cells' % (P, g, neck, len(ring)), flush=True)
                    continue
                lines, dt = run(P, ring, back, threads)
                print('P=%d %s increments %s (ring %d cells): %s [%.1f s]'
                      % (P, g, neck, len(ring), ' | '.join(lines), dt), flush=True)
