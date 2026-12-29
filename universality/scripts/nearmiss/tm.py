"""Table strings and a fast run loop (C, through ctypes) for the near-miss bench.

A table is a list of entries indexed q * nsym + a; an entry is (write, move,
next) with move +1 or -1, or None for the halt. Standard format as in
`utmost`: rows separated by `_`, entries `wDn` or `---`.
"""
import ctypes
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
_LIB = None


def lib():
    global _LIB
    if _LIB is None:
        so = os.path.join(HERE, 'tmcore.so')
        src = os.path.join(HERE, 'tmcore.c')
        if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):
            subprocess.check_call(['cc', '-O2', '-shared', '-fPIC', '-o', so, src])
        L = ctypes.CDLL(so)
        L.tm_run.restype = ctypes.c_int
        _LIB = L
    return _LIB


def parse(spec):
    rows = spec.split('_')
    nsym = len(rows[0]) // 3
    tab = []
    for row in rows:
        assert len(row) == 3 * nsym, spec
        for a in range(nsym):
            e = row[3 * a: 3 * a + 3]
            tab.append(None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65))
    return tab, len(rows), nsym


def fmt(tab, nst, nsym):
    rows = []
    for q in range(nst):
        row = ''
        for a in range(nsym):
            e = tab[q * nsym + a]
            row += '---' if e is None else f'{e[0]}{"R" if e[1] > 0 else "L"}{chr(65 + e[2])}'
        rows.append(row)
    return '_'.join(rows)


def actions(nst, nsym):
    """Every instruction of a (nst, nsym) table, the halt not included."""
    return [(w, d, n) for w in range(nsym) for d in (1, -1) for n in range(nst)]


class Machine:
    def __init__(self, tab, nst, nsym):
        self.nst, self.nsym = nst, nsym
        flat = []
        for e in tab:
            flat += [0, 1, -1] if e is None else [e[0], e[1], e[2]]
        self.ctab = (ctypes.c_int * len(flat))(*flat)
        self.used = (ctypes.c_ubyte * (nst * nsym))()

    def run(self, tape, head, state, left, turnmask, maxsteps, lo=0, hi=None, arrive=-1, lowest=None):
        """Runs on `tape` (a bytearray, changed in place). Returns
        (status, head, state, steps, haltkey, hiwater)."""
        L = lib()
        buf = (ctypes.c_ubyte * len(tape)).from_buffer(tape)
        h, q = ctypes.c_int(head), ctypes.c_int(state)
        steps, hk, hw = ctypes.c_long(0), ctypes.c_int(-1), ctypes.c_int(head)
        if lowest is None:
            lowest = len(tape)
        lw = ctypes.c_int(lowest)
        st = L.tm_run(self.ctab, self.nsym, buf, lo, len(tape) if hi is None else hi,
                      ctypes.byref(h), ctypes.byref(q), ctypes.c_long(maxsteps), ctypes.byref(steps),
                      left, ctypes.c_uint(turnmask), self.used, ctypes.byref(hk), ctypes.byref(hw), arrive, ctypes.byref(lw))
        del buf
        self.lowest = lw.value
        return st, h.value, q.value, steps.value, hk.value, hw.value

    def used_set(self):
        return {i for i in range(self.nst * self.nsym) if self.used[i]}

    def clear_used(self):
        ctypes.memset(self.used, 0, self.nst * self.nsym)
