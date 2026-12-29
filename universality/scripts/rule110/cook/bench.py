"""Bench: run Cook's weak Rule 110 configuration for a cyclic tag system and
check it against a cyclic tag reference.

Readout. In Cook's construction every symbol ever written to the tape (the
initial tape included, since Cook 2009 starts it as moving data) becomes
tape data exactly once, when an ossifier (four A4s) turns its four moving Ebar
gliders into four stationary C2 gliders, and the newest tape data is always
the leftmost. So the sequence of tape characters in order of creation is the
word W the cyclic tag system writes (initial tape, then every appendant it
appends, in order). The bench finds C2s (cells that are non-ether and
repeat with period 7, the C2's period, over several samples), groups them in
fours, reads Y/N from the middle gap, and logs each new leftmost character.

    python3 -I bench.py                      # a random-system smoke test
    python3 -I bench.py --aps YYYYYY,,NNNNNN, --tape Y --chars 12
"""
import argparse, random, sys, time
import numpy as np

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cook import compile_ct
from sim import Sim


def ct_reference(appendants, tape, nchars, max_steps=10 ** 7):
    """The written word W (initial tape + appended) up to nchars symbols, and
    the number of CT steps taken to write it; None if the tape empties."""
    W = list(tape)
    i = k = 0
    steps = 0
    while len(W) < nchars and steps < max_steps:
        if i >= len(W):
            return ''.join(W), steps, 'empty'
        if W[i] == 'Y':
            W += appendants[k]
        i += 1
        k = (k + 1) % len(appendants)
        steps += 1
    return ''.join(W[:nchars]), steps, 'ok'


# The C2 glider in ether as a 7-row space-time template (20 cells wide, rows
# at consecutive times). Row 1 holds a run of eight 1s at offset 6, which
# ether never has (ether's runs: 1s up to 5, 0s up to 3); that column is the
# C2's position, the same in all seven phases since the C2 is stationary.
C2_TEMPLATE = [
    '#...###.##.#.#####..',
    '#..##.########...#..',
    '#.#####......#..##.#',
    '###...#.....##.#####',
    '..#..##....#####...#',
    '.##.###...##...#..##',
    '#####.#..###..##.###',
]
C2_P = np.array([[1 if ch == '#' else 0 for ch in r] for r in C2_TEMPLATE], np.uint8)


def capture(sim, n=7):
    """n consecutive rows (the current one first) on a common x range;
    returns (rows, x0). Advances the sim by n - 1 steps."""
    snaps = []
    for k in range(n):
        snaps.append((sim.x0, sim.cells()))
        if k + 1 < n:
            sim.run(1)
    lo = max(x for x, _ in snaps)
    hi = min(x + len(c) for x, c in snaps)
    return np.array([c[lo - x:hi - x] for x, c in snaps]), lo


def find_c2(rows, x0):
    """Exact C2 matches in 7 consecutive rows: sorted list of (pos, phase),
    pos = absolute column of the eight-1 run, phase = which captured row
    shows it."""
    n = rows.shape[1]
    out = []
    ar = np.arange(20)
    for j in range(7):
        r = rows[j].astype(np.int32)
        cs = np.concatenate([[0], np.cumsum(r)])
        s = np.nonzero(cs[8:] - cs[:-8] == 8)[0]          # starts of 8 ones
        s = s[(s >= 6) & (s + 14 <= n)]
        s = s[r[s - 1] == 0]
        if not len(s):
            continue
        ok = np.ones(len(s), bool)
        idx = (s - 6)[:, None] + ar[None, :]
        for i in range(7):
            ok &= (rows[(j - 1 + i) % 7][idx] == C2_P[i][None, :]).all(axis=1)
        out += [(x0 + int(p), j) for p in s[ok]]
    return sorted(set(out))


def tape_chars(c2s, maxgap=70):
    """Group C2 positions into characters; returns a list of
    (left, gaps, count) from left to right."""
    groups, cur = [], []
    for p, _ in c2s:
        if cur and p - cur[-1] > maxgap:
            groups.append(cur)
            cur = []
        cur.append(p)
    if cur:
        groups.append(cur)
    return [(g[0], tuple(g[i + 1] - g[i] for i in range(len(g) - 1)), len(g)) for g in groups]


def classify(gaps):
    """Y or N from a four-C2 character's middle gap. Measured (notes):
    Y = gaps 45 45 37, N = 45 29 37 in cells (Cook's C2 18 C2 18 C2 14 C2 and
    C2 18 C2 10 C2 14 C2, one over-unit = 2 cells); a passing Ebar moves a C2
    7 cells right, so mid-crossing a gap can be off by 7."""
    return 'Y' if gaps[1] > 37 else 'N'


def run_bench(appendants, tape, nchars, probe_every=150, max_t=None, v=None,
              verbose=False, cfg=None, stall_t=None):
    """Run until nchars characters of tape data have been created (or
    max_t); compare with the CT reference's written word."""
    cfg = cfg or compile_ct(appendants, tape, v=v)
    sim = Sim(cfg)
    want, steps, status = ct_reference(cfg.appendants, cfg.tape, nchars)
    got, log = [], []
    last_left = None
    interval = probe_every
    t0 = time.time()
    stall = stall_t or 6 * 30 * (len(cfg.left) // 3 + 5000) // 28
    while len(got) < len(want):
        if max_t and sim.t > max_t:
            break
        if log and sim.t - log[-1][0] > stall:
            break
        sim.run(interval)
        rows, x0 = capture(sim)
        interval = probe_every
        groups = tape_chars(find_c2(rows, x0))
        if not groups:
            continue
        left = groups[0]
        right_c2 = left[0] + sum(left[1])     # its rightmost C2 forms first
        if last_left is not None and right_c2 >= last_left - 200:
            continue
        if left[2] < 3:
            interval = 20                      # a character is forming: look closely
            continue
        # a forming character shows its right three C2s first, so with
        # three the middle gap is the first one
        s = classify(left[1] if left[2] == 4 else (0,) + left[1])
        got.append(s)
        log.append((sim.t, int(left[0]), tuple(int(g) for g in left[1]), s))
        if verbose:
            print(f't={sim.t} char {len(got)} at x={left[0]} gaps={tuple(int(g) for g in left[1])}'
                  f' -> {s} (want {want[len(got) - 1]}) window {sim.x1 - sim.x0}', flush=True)
        last_left = right_c2
    got = ''.join(got)
    return dict(want=want, got=got, ok=got == want[:len(got)] and len(got) == len(want),
                t=sim.t, secs=time.time() - t0, ct_steps=steps, status=status, log=log,
                window=(sim.x0, sim.x1), v=cfg.v)


def random_ct(rng, n_aps=None, maxlen=2, empty=False):
    """A random CT system whose appendant lengths are multiples of 6 (Cook's
    condition). Empty appendants only if empty=True: Cook's short leader (block
    L) fails as extracted (notes), so the default avoids it."""
    n = n_aps or rng.choice([2, 3, 4])
    aps = []
    for _ in range(n):
        L = 6 * rng.randint(0 if empty else 1, maxlen)
        aps.append(''.join(rng.choice('YN') for _ in range(L)))
    if not aps[0]:
        aps[0] = ''.join(rng.choice('YN') for _ in range(6))
    tape = ''.join(rng.choice('YN') for _ in range(rng.randint(1, 4)))
    return aps, 'Y' + tape


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--aps', help='comma-separated appendants, e.g. YYYYYY,,NNNNNN,')
    ap.add_argument('--tape', default='Y')
    ap.add_argument('--chars', type=int, default=10)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--n', type=int, default=1, help='random systems to test')
    ap.add_argument('-v', action='store_true')
    ap.add_argument('--empty', action='store_true', help='allow empty appendants')
    a = ap.parse_args()
    if a.aps is not None:
        tests = [(a.aps.split(','), a.tape)]
    else:
        rng = random.Random(a.seed)
        tests = [random_ct(rng, empty=a.empty) for _ in range(a.n)]
    for aps, tape in tests:
        r = run_bench(aps, tape, a.chars, verbose=a.v)
        print(f"{'OK ' if r['ok'] else 'BAD'} aps={aps} tape={tape} v={r['v']} "
              f"want={r['want']} got={r['got']} t={r['t']} ({r['secs']:.1f}s) "
              f"ct_steps={r['ct_steps']} {r['status']}", flush=True)
