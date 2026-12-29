"""Rule 110 near a right wall, bit-parallel on Python big ints.

Coordinates: bit b of the integer is the cell at x = -b, so bit 0 is the
rightmost cell of the window and higher bits lie to the left. Cells to the
right of bit 0 are 0 (the zero background beyond the wall); if the row's
rightmost 1 is at bit w >= 0 it stays there for ever (F(., 1, 0) = 1,
F(1, 0, 0) = 0), so the integer never needs negative bits.

The left side is semi-infinite ether: bits >= W - K are overwritten every
step with the ether row, which is exact for the window (light cone) and
absorbs whatever leaves to the left (an absorbed glider can kick junk back
to the right, so keep W large compared with what you look at).

Ether: e(x, t) = ETHER[(x + 4 t) mod 14]; row t + 1 is row t moved 4
cells left (lattice vectors A = (3, 2), B = (4, -2) in (t, x)).
"""

ETHER = [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]


def F(a, b, c):
    return (110 >> (a * 4 + b * 2 + c)) & 1


def step(x, mask):
    """One Rule 110 step. Left neighbour of bit b is bit b + 1 (x >> 1),
    right neighbour is bit b - 1 (x << 1); zero comes in on the right."""
    return (((x ^ (x << 1)) | (x & ~(x >> 1))) & mask)


def ether_rows(W, x0=0):
    """The 7 ether rows over bits [0, W) as ints; row t % 7 is the ether at
    time t, with cell x = x0 - b."""
    rows = []
    for t in range(7):
        v = 0
        for b in range(W):
            if ETHER[((x0 - b) + 4 * t) % 14]:
                v |= 1 << b
        rows.append(v)
    return rows


class Wall:
    """Ether on the left of the window, forced on bits >= W - K."""

    def __init__(self, W, K=40, x0=0):
        self.W, self.K = W, K
        self.mask = (1 << W) - 1
        self.low = (1 << (W - K)) - 1
        self.high = self.mask ^ self.low
        self.eth = ether_rows(W, x0)
        self.t = 0

    def run(self, x, steps, hook=None):
        for _ in range(steps):
            x = step(x, self.mask)
            self.t += 1
            x = (x & self.low) | (self.eth[self.t % 7] & self.high)
            if hook:
                hook(self.t, x)
        return x


def bits(x, lo, hi):
    """Cells from left (bit hi - 1) to right (bit lo) as a string."""
    return ''.join('1' if (x >> b) & 1 else '0' for b in range(hi - 1, lo - 1, -1))


def is_ether_word(w):
    """w is a string of cells (left to right) of length >= 14."""
    E = ''.join(map(str, ETHER))
    return all(w[i] == w[i + 14] for i in range(len(w) - 14)) and w[:14] in E + E


def defects(x, lo, hi, win=28):
    """Maximal stretches of bits in [lo, hi) between ether windows (width
    `win`) of different alignment, or covered by none. A glider can be a
    bare phase junction whose two ethers overlap by a few cells (A, C2, D1
    are), so alignment changes count, not only uncovered cells.
    Returns (left_bit, right_bit) pairs, left to right, bit coordinates."""
    s = bits(x, lo, hi)          # s[0] is bit hi-1
    n = len(s)
    E = ''.join(map(str, ETHER))
    EE = E + E
    iv = []
    prev = None                  # (k, class) of the previous good window
    for k in range(max(0, n - win + 1)):
        w = s[k:k + win]
        ph = EE.find(w[:14])
        if ph < 0 or ph >= 14 or w[14:] != w[:win - 14]:
            continue
        c = (ph - k) % 14
        if prev is not None:
            pk, pc = prev
            if c != pc or k > pk + 1:
                a, b = min(k, pk + win), max(pk + win - 1, k - 1)
                if c != pc or k > pk + win - 1 + 1:
                    if c != pc or k - 1 >= pk + win:
                        iv.append([a, b])
        prev = (k, c)
    merged = []
    for a, b in sorted(iv):
        if merged and a <= merged[-1][1] + 1:
            merged[-1][1] = max(merged[-1][1], b)
        else:
            merged.append([a, b])
    return [(hi - 1 - a, hi - 1 - b) for a, b in merged]


def ether_phase(x, b):
    """Rotation k with cells x[b+13..b] (left to right) == ETHER[k:k+14]
    (cyclic), or None."""
    w = bits(x, b, b + 14)
    E = ''.join(map(str, ETHER))
    k = (E + E).find(w)
    return None if k < 0 or k >= 14 else k
