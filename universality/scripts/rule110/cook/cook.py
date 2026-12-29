"""Cook's Rule 110 compiler (Cook 2009, arXiv:0906.3248, §1.4), from the
blocks of his Figs. 1-2 (blocks.txt.gz, made by extract_blocks.py).

A cyclic tag (CT) system is a list of appendants over {Y, N} and a tape over
{Y, N}. compile_ct(appendants, tape) returns a Config: the t = 0 row of Rule
110 as a left periodic word, a central word, and a right periodic word,

    ... L L L  center  R R R ...

where L is the left period (read right to left from the center it runs
through Cook's ossifier sequence backwards) and R the right period.

Blocks (Cook's names): A ether, B ether holding one A4; C start of the central
region; E moving data N, F moving data Y, D glue, G prepared leader;
H primary component, I and J standard components (II = table Y, IJ = table N),
K raw leader, L raw short leader. Blocks A and B repeat every 3 rows with
shift +2 (in forward time), the others every 30 rows with shift -8.

Image coordinates: row y of a block, time runs upward (row y - 1 is Rule
110 of row y). Gluing keeps the seam's phase: the next block is entered at the
row whose seam has the same shape as the previous block's seam at the
current row.
"""
import gzip, os
from dataclasses import dataclass, field

HERE = os.path.dirname(os.path.abspath(__file__))


@dataclass
class Block:
    name: str
    rows: list            # rows[y] = (left, bits)
    period: int = 0       # 3, 30, or 0 (C)
    shift: int = 0        # left(y + period) - left(y)
    t0: int = None

    def L(self, y):
        """Left seam column at image row y (periodic extension)."""
        if self.period:
            k, r = divmod(y - 30, self.period)
            a, _ = self.rows[30 + r]
            return a + k * self.shift
        a, _ = self.rows[y]
        return a

    def R(self, y):
        if self.period:
            k, r = divmod(y - 30, self.period)
            a, b = self.rows[30 + r]
            return a + len(b) + k * self.shift
        a, b = self.rows[y]
        return a + len(b)

    def bits(self, y):
        if self.period:
            return self.rows[30 + (y - 30) % self.period][1]
        return self.rows[y][1]

    def has(self, y):
        return bool(self.period) or 0 <= y < len(self.rows)


def load_blocks(path=os.path.join(HERE, 'blocks.txt.gz')):
    raw = {}
    t0 = {}
    with gzip.open(path, 'rt') as f:
        for line in f:
            p = line.split()
            if p[1] == 't0':
                t0[p[0]] = int(p[2])
                continue
            raw.setdefault(p[0], []).append((int(p[2]), p[3]))
    blocks = {}
    for name, rows in raw.items():
        b = Block(name, rows, t0=t0.get(name))
        for P in (3, 30):
            if all(rows[y][1] == rows[y + P][1] for y in range(len(rows) - P)):
                sh = {rows[y + P][0] - rows[y][0] for y in range(len(rows) - P)}
                assert len(sh) == 1
                b.period, b.shift = P, sh.pop()
                break
        blocks[name] = b
    return blocks


def _match(seam_prev, r, has_prev, seam_next, has_next, period, window=45):
    """Rows q (mod period) of the next block whose seam has the same shape as
    the previous block's seam around row r."""
    out = []
    for q in range(30, 30 + period):
        ok, n = True, 0
        for k in range(-window, window + 1):
            if not (has_prev(r + k) and has_next(q + k)):
                continue
            n += 1
            if seam_next(q + k) - seam_next(q) != seam_prev(r + k) - seam_prev(r):
                ok = False
                break
        if ok and n >= 2 * period:
            out.append(q)
    return out


def step_right(blocks, X, r, Yname):
    Y = blocks[Yname]
    qs = _match(X.R, r, X.has, Y.L, Y.has, Y.period)
    assert len(qs) == 1, (X.name, r, Yname, qs)
    return Y, qs[0]


def step_left(blocks, X, r, Yname):
    Y = blocks[Yname]
    qs = _match(X.L, r, X.has, Y.R, Y.has, Y.period)
    assert len(qs) == 1, (X.name, r, Yname, qs)
    return Y, qs[0]


def norm(ap):
    return ''.join(ap).upper()


def center_seq(tape):
    seq = ['C']
    for s in tape:
        seq += ['E' if s == 'N' else 'F', 'D']
    seq[-1] = 'G'
    return seq


def right_seq(appendants):
    seq = []
    for a in appendants:
        if not a:
            seq.append('L')
            continue
        part = []
        for s in a:
            part += ['I', 'I'] if s == 'Y' else ['I', 'J']
        part[0:1] = ['K', 'H']
        seq += part
    assert seq[0] == 'K', 'the first appendant must be nonempty (Cook 2009 §1.5)'
    return seq[1:] + ['K']


def v_of(appendants):
    nY = sum(a.count('Y') for a in appendants)
    nN = sum(a.count('N') for a in appendants)
    ne = sum(1 for a in appendants if a)
    e = len(appendants) - ne
    return 76 * nY + 80 * nN + 60 * ne + 43 * e


def left_unit(v, gaps=(13, 11, 12)):
    """Left-to-right block sequence of one ossifier period:
    A^v B A^g0 B A^g1 B A^g2 B."""
    seq = ['A'] * v + ['B']
    for g in gaps:
        seq += ['A'] * g + ['B']
    return seq


@dataclass
class Config:
    appendants: list
    tape: str
    left: str            # left period (as written, left to right)
    center: str
    right: str           # right period
    v: int
    left_passes: int     # block-sequence passes per left period
    right_passes: int
    # absolute column of center[0] is 0; left copies end at -1, right copies
    # start at len(center)
    pieces: list = field(default_factory=list)   # (block, row, start, len) of the center
    # (block, image row) of every piece: one left period (left to right), the
    # center, one right period
    lstates: list = field(default_factory=list)
    cstates: list = field(default_factory=list)
    rstates: list = field(default_factory=list)

    def row(self, nl, nr):
        """The t = 0 row with nl left and nr right periods; returns
        (bits, offset) where bits[offset] is center[0]."""
        return self.left * nl + self.center + self.right * nr, len(self.left) * nl

    def row_at(self, t, nl, nr, blocks=None):
        """Row t (t <= 51) assembled from the blocks' rows y - t; returns
        (bits, offset of the first cell relative to center[0] at t = 0).
        Equals Rule 110 run t steps on row(nl, nr) away from the ends."""
        blocks = blocks or load_blocks()
        st = self.lstates * nl + self.cstates + self.rstates * nr
        parts = [blocks[n].bits(y - t) for n, y in st]
        C = blocks['C']
        t0 = self.cstates[0][1]
        nleft = len(self.lstates) * nl
        dx = C.L(t0 - t) - C.L(t0) - sum(len(p) for p in parts[:nleft])
        return ''.join(parts), dx


def compile_ct(appendants, tape, v=None, gaps=(13, 11, 12), blocks=None, hook=None,
               left_seq=None):
    """hook(prev_name, name, bits) -> bits, if given, rewrites each right-side
    piece (for experiments with block variants). left_seq, if given, is the
    left-to-right block sequence ('A'/'B') of one left period, in place of
    left_unit(v, gaps): e.g. several ossifiers with unequal gaps."""
    appendants = [norm(a) for a in appendants]
    tape = norm(tape)
    blocks = blocks or load_blocks()
    C = blocks['C']
    # central region, rightward from C's t0 row
    X, r = C, C.t0
    center = [C.bits(r)]
    cst = [('C', r)]
    pieces = [('C', r, 0, len(center[0]))]
    pos = len(center[0])
    for nm in center_seq(tape)[1:]:
        X, r = step_right(blocks, X, r, nm)
        center.append(X.bits(r))
        cst.append((nm, r))
        pieces.append((nm, r, pos, len(center[-1])))
        pos += len(center[-1])
    # right period: passes through right_seq until the entry row of its
    # first block repeats (mod 30)
    rs = right_seq(appendants)
    entries, passes, rst = [], [], []
    while True:
        out, sts = [], []
        for i, nm in enumerate(rs):
            prev = X.name
            X, r = step_right(blocks, X, r, nm)
            if i == 0:
                e = (r - 30) % X.period
            out.append(hook(prev, nm, X.bits(r)) if hook else X.bits(r))
            sts.append((nm, r))
        if entries and e == entries[0]:
            break
        entries.append(e)
        passes.append(''.join(out))
        rst += sts
    right = ''.join(passes)
    # left period: leftward from C through Cook's sequence backwards
    if v is None:
        v = v_of(appendants)
    lu = list(reversed(left_seq if left_seq is not None else left_unit(v, gaps)))
    X, r = C, C.t0
    entries, lpasses, lst = [], [], []
    while True:
        out, sts = [], []
        for i, nm in enumerate(lu):
            X, r = step_left(blocks, X, r, nm)
            if i == 0:
                e = (r - 30) % X.period
            out.append(X.bits(r))
            sts.append((nm, r))
        if entries and e == entries[0]:
            break
        entries.append(e)
        lpasses.append(''.join(reversed(out)))
        lst = list(reversed(sts)) + lst
    left = ''.join(reversed(lpasses))
    return Config(appendants, tape, left, ''.join(center), right, v,
                  len(lpasses), len(passes), pieces, lst, cst, rst)


if __name__ == '__main__':
    import sys
    aps = ['YYYYYY', '', 'NNNNNN', '']
    cfg = compile_ct(aps, 'Y')
    print('v', cfg.v, 'left period', len(cfg.left), 'passes', cfg.left_passes,
          'center', len(cfg.center), 'right period', len(cfg.right),
          'passes', cfg.right_passes)
