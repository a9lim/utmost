"""Exact Rule 110 on Cook's weak configurations: a window that follows the
action, with the backgrounds outside it computed in closed form.

Cook's left side is built from blocks A and B, which repeat every 3 rows
shifted 2 cells right, and his right side from blocks H-L, which repeat every
30 rows shifted 8 cells left. So (checked here when a Sim is made)

    left_bg(t, x)  = Lrows[t % 3][(x - 2 (t // 3)) mod PL]
    right_bg(t, x) = Rrows[t % 30][(x - c + 8 (t // 30)) mod PR]

with Lrows/Rrows the first 3/30 rows of the periodic words evolved on a ring
and c = len(center). The window [x0, x1) is advanced by r110.c with one guard
bit per step per side taken from these; every `check` steps the edges are
compared with the background and the window grows (or, on the right, shrinks)
so that every cell that differs from the background stays at least `margin`
cells inside. That keeps the simulation exact for all time.

Coordinates: cell x at t = 0 is center[x - 0] for 0 <= x < len(center),
left[x mod PL] for x < 0, right[(x - c) mod PR] for x >= c.
"""
import ctypes, os, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
_LIB = os.path.join(HERE, 'libr110.so')


def _lib():
    src = os.path.join(HERE, 'r110.c')
    if not os.path.exists(_LIB) or os.path.getmtime(_LIB) < os.path.getmtime(src):
        subprocess.check_call(['cc', '-O3', '-march=native', '-shared', '-fPIC',
                               '-o', _LIB, src])
    lib = ctypes.CDLL(_LIB)
    P = ctypes.POINTER
    lib.r110_run.argtypes = [P(ctypes.c_uint64), ctypes.c_size_t, ctypes.c_size_t,
                             P(ctypes.c_uint8), P(ctypes.c_uint8)]
    lib.r110_run.restype = None
    return lib


LIB = _lib()


def step_ring(x, n=1):
    """n steps of Rule 110 on a ring (numpy uint8 0/1)."""
    for _ in range(n):
        l = np.roll(x, 1)
        r = np.roll(x, -1)
        x = (x ^ r) | (x & (1 - l))
    return x


def to_arr(s):
    return np.frombuffer(s.encode(), dtype=np.uint8) - 48


class Sim:
    def __init__(self, cfg, margin=3000, check=1000):
        assert check < margin
        self.cfg = cfg
        self.c = len(cfg.center)
        L = to_arr(cfg.left)
        R = to_arr(cfg.right)
        self.PL, self.PR = len(L), len(R)
        self.Lrows = np.zeros((3, self.PL), np.uint8)
        x = L.copy()
        for j in range(3):
            self.Lrows[j] = x
            x = step_ring(x)
        assert np.array_equal(x, np.roll(L, 2)), 'left side does not translate by (3, +2)'
        self.Rrows = np.zeros((30, self.PR), np.uint8)
        x = R.copy()
        for j in range(30):
            self.Rrows[j] = x
            x = step_ring(x)
        assert np.array_equal(x, np.roll(R, -8)), 'right side does not translate by (30, -8)'
        self.margin, self.check = margin, check
        self.t = 0
        # initial window: center plus margins, word aligned
        x0 = -2 * margin
        x0 -= (x0 % 64)
        x1 = self.c + 2 * margin
        nw = -(-(x1 - x0) // 64)
        self.x0 = x0
        cells = np.concatenate([self.bg_left(0, np.arange(x0, 0)),
                                to_arr(cfg.center),
                                self.bg_right(0, np.arange(self.c, x0 + 64 * nw))])
        self.w = np.packbits(cells.reshape(-1, 64), axis=1, bitorder='little').view('<u8').ravel().copy()

    # backgrounds, vectorised over x (numpy int arrays)
    def bg_left(self, t, x):
        return self.Lrows[t % 3][(x - 2 * (t // 3)) % self.PL]

    def bg_right(self, t, x):
        return self.Rrows[t % 30][(x - self.c + 8 * (t // 30)) % self.PR]

    @property
    def x1(self):
        return self.x0 + 64 * len(self.w)

    def cells(self):
        """Current row of the window as a uint8 array; cell x is at x - x0."""
        return np.unpackbits(self.w.view(np.uint8), bitorder='little')

    def _raw(self, n):
        ts = self.t + np.arange(n)
        lg = self.Lrows[ts % 3, (self.x0 - 1 - 2 * (ts // 3)) % self.PL].astype(np.uint8)
        rg = self.Rrows[ts % 30, (self.x1 - self.c + 8 * (ts // 30)) % self.PR].astype(np.uint8)
        P = ctypes.POINTER
        LIB.r110_run(self.w.ctypes.data_as(P(ctypes.c_uint64)), len(self.w), n,
                     lg.ctypes.data_as(P(ctypes.c_uint8)), rg.ctypes.data_as(P(ctypes.c_uint8)))
        self.t += n

    def deviation(self):
        """(first, last) x where the row differs from the left / right
        background, or None."""
        x = self.cells()
        xs = np.arange(self.x0, self.x1)
        dl = np.nonzero(x != self.bg_left(self.t, xs))[0]
        dr = np.nonzero(x != self.bg_right(self.t, xs))[0]
        first = self.x0 + dl[0] if len(dl) else None
        last = self.x0 + dr[-1] if len(dr) else None
        return first, last

    def _fix_edges(self):
        first, last = self.deviation()
        m = self.margin
        if first is not None and first - self.x0 < m:
            k = -(-(2 * m - (first - self.x0)) // 64)
            xs = np.arange(self.x0 - 64 * k, self.x0)
            add = np.packbits(self.bg_left(self.t, xs).reshape(-1, 64), axis=1,
                              bitorder='little').view('<u8').ravel()
            self.w = np.concatenate([add, self.w])
            self.x0 -= 64 * k
        if last is not None:
            gap = self.x1 - 1 - last
            if gap < m:
                k = -(-(2 * m - gap) // 64)
                xs = np.arange(self.x1, self.x1 + 64 * k)
                add = np.packbits(self.bg_right(self.t, xs).reshape(-1, 64), axis=1,
                                  bitorder='little').view('<u8').ravel()
                self.w = np.concatenate([self.w, add])
            elif gap > 4 * m:
                k = (gap - 2 * m) // 64
                self.w = self.w[:len(self.w) - k].copy()

    def run(self, n):
        while n > 0:
            k = min(n, self.check)
            self._raw(k)
            self._fix_edges()
            n -= k
