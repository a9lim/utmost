"""Rule 110 on a finite window, bit-parallel through Python big ints.

Cell p of a row of width W is bit p of an int; p grows to the right.
Outside the window the row is 0 (both sides), so a configuration placed with
room on the left behaves as one on an all-zero background as long as the
left front (speed 1) has not reached bit 0.

Ether: the 14-cell word E below, stationary (period 7 in time), each row a
rotation of E: ether(t+1, x-4) = ether(t, x).  Phase phi at a time means
cell i is E[(i - phi) % 14].  A defect's width is phi(right) - phi(left)
mod 14, independent of time; A = 6, A^n = 6n, B = 8 as in Cook 2004 Fig. 5
(checked on the canonical strings below).
"""
E = [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]
ES = ''.join(map(str, E))
EROT = {}
for r in range(14):
    EROT[(ES * 2)[r:r + 14]] = r          # window starting at i is E rotated by r
# a window starting at i equal to rotation r means s[i+j] = E[(j + r) % 14],
# i.e. phase phi = (i - r) mod 14 ... s[k] = E[(k - phi) % 14] with phi = i - r.

# Cook 2004 Fig. 5: A 6, A^n 6n, B 8, C1 9, C2 3, C3 11, D1 11, D2 5,
# Ebar 7, F 1, H 11.
# Canonical gliders (Martinez et al.'s strings): in ether written as EM
# repeated (a rotation of E), EM*k + '111110'*n + EM*k is n packed As (A^n),
# and EM*k + '11111010' + EM*k one B.  Each B annihilates one A.
EM = '11111000100110'
A_STR = '111110'
B_STR = '11111010'


def step(x, mask):
    a = x << 1
    c = x >> 1
    return (x | c) & ~(a & x & c) & mask


def run(x, W, T, keep=None):
    """Advance T steps; keep: optional set of times to return snapshots."""
    mask = (1 << W) - 1
    snaps = {}
    for t in range(1, T + 1):
        x = step(x, mask)
        if keep is not None and t in keep:
            snaps[t] = x
    return x, snaps


def to_str(x, W):
    return format(x, '0%db' % W)[::-1]


def from_str(s):
    return int(s[::-1], 2) if s else 0


def ether(n, phase=0):
    """n cells of ether with cell k = E[(k - phase) % 14] (k counted from 0)."""
    return ''.join(ES[(k - phase) % 14] for k in range(n))


def leftmost(x):
    """position of the lowest set bit (the leftmost 1)."""
    return (x & -x).bit_length() - 1


def rightmost(x):
    return x.bit_length() - 1


def phases(s, lo, hi):
    """Ether phase map: for each window start i in [lo, hi-14], phase or None."""
    out = [None] * len(s)
    for i in range(lo, hi - 13):
        r = EROT.get(s[i:i + 14])
        if r is not None:
            out[i] = (i - r) % 14
    return out


def defects(s, lo, hi, minrun=8):
    """Defects between ether patches.

    A patch is a maximal run of >= minrun consecutive window starts in
    [lo, hi-14] whose 14-cell windows are ether of one phase.  Between two
    consecutive patches lies a defect.  Returns a list of
    (start, end, phase_left, phase_right, width): cells start..end-1 are
    the cells not inside either patch's windows (possibly empty when a
    narrow glider sits on a seam), width = phase_right - phase_left mod 14,
    the right ether shifted width cells right: Cook 2004 Fig. 5's sign,
    checked on the canonical gliders below (A = 6, A^n = 6n, B = 8)."""
    ph = phases(s, lo, hi)
    patches = []
    i = lo
    while i <= hi - 14:
        if ph[i] is None:
            i += 1
            continue
        j = i
        while j + 1 <= hi - 14 and ph[j + 1] == ph[i]:
            j += 1
        if j - i + 1 >= minrun:
            patches.append((i, j, ph[i]))
        i = j + 1
    out = []
    for (a1, b1, p1), (a2, b2, p2) in zip(patches, patches[1:]):
        out.append((b1 + 14, a2, p1, p2, (p2 - p1) % 14))
    return out


def patches(s, lo, hi, minrun=8):
    ph = phases(s, lo, hi)
    out = []
    i = lo
    while i <= hi - 14:
        if ph[i] is None:
            i += 1
            continue
        j = i
        while j + 1 <= hi - 14 and ph[j + 1] == ph[i]:
            j += 1
        if j - i + 1 >= minrun:
            out.append((i, j + 14, ph[i]))
        i = j + 1
    return out


# Cook 2004 Fig. 5 gliders, as the word w that ES*k + w + ES*k (ES-phase
# ether on both sides) evolves into (found by gliders.py; width with Cook's
# sign, period (t, x)).  The same glider can be inserted in ether of any
# phase at a position where the next 14 cells read ES.
GLIDERS = {
    'A': '000000',          # width 6, (3, 2)
    'A3': '0001',           # width 4
    'A4': '0000000101',     # width 10
    'B': '00000011',        # width 8, (4, -2)
    'Bbar': '00001010',     # width 8, (12, -6)
    'C1': '000000000',      # width 9, (7, 0)
    'C2': '000',            # width 3
    'C3': '00000000000',    # width 11
    'D1': '00000000011',    # width 11, (10, 2)
    'D2': '00010',          # width 5
    'E': '00000',           # width 5, (15, -4)  (E^1)
    'Ebar': '0000000',      # width 7, (30, -8)
    'F': '0',               # width 1, (36, -4)
    'G': '0000000000',      # width 10, (42, -14)
}
