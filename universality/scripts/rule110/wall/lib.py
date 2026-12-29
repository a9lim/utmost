"""A small library of Rule 110 glider words and a composer.

Each glider is stored as a word: 28 cells of ether (left phase 0), a core,
28 cells of ether (phase pr). Found by gliders.find; verified here on
import (periodicity with the glider's own (p, d) and not with a smaller
one where Cook lists one: E-bar is (30, -8) but not (15, -4)).

compose(items) builds a row (left to right) from items:
  ('g', name, j, gap)  glider `name` evolved j steps, at least `gap` ether
                       cells after the previous item
  ('wall', q)          ether up to and including a cell of phase q, then
                       the row ends (zeros beyond: the wall). q must be a
                       phase whose ether cell is 1: 3 6 7 9 10 11 12 13.
The first item's left ether is extended by `lead` cells.
"""
from gliders import ether_word, phase_of, is_periodic, evolve_both, E

# name: (p, d, width, core, pr)
SPEC = {
    'A':    (3, 2, 6, '0'),
    'B':    (4, -2, 8, '0'),
    'Bbar': (12, -6, 4, '010111001100'),
    'C1':   (7, 0, 9, '000'),
    'C2':   (7, 0, 3, '1'),
    'C3':   (7, 0, 11, '0110'),
    'D1':   (10, 2, 11, '1'),
    'D2':   (10, 2, 5, '010'),
    'E1':   (15, -4, 5, '1'),
    'E2':   (15, -4, 13, '0110000'),
    'E3':   (15, -4, 7, '1111100011'),
    'Ebar': (30, -8, 7, '100'),
    'F':    (36, -4, 1, '0011'),
    'G1':   (42, -14, 10, '0010110000'),
}


def _make(name):
    p, d, w, core = SPEC[name]
    L = len(core)
    for pr in range(14):
        if ((0 + 28 + L) - pr) % 14 != w:
            continue
        s = ether_word(0, 28) + core + ether_word(pr, 28)
        if is_periodic(s, p, d):
            return s
    raise ValueError(name)


WORDS = {n: _make(n) for n in SPEC}
assert not is_periodic(WORDS['Ebar'], 15, -4)


def glider_word(name, j=0):
    """The glider's word after j steps, trimmed to 28 ether cells each side."""
    s = WORDS[name]
    if j == 0:
        return s
    out, pad = evolve_both(s, j)
    p, d, w, core = SPEC[name]
    # the glider moved about d * j / p; keep a generous window and re-trim
    lo = pad - 28
    hi = pad + len(s) + 28
    win = out[lo:hi]
    return trim(win)


def _is_eth(w):
    return phase_of(w[:14]) is not None and all(w[i] == w[i + 14] for i in range(len(w) - 14))


def trim(s, margin=28):
    i = 0
    while i + margin + 1 <= len(s) and _is_eth(s[i:i + margin + 1]):
        i += 1
    j = len(s)
    while j - margin - 1 >= 0 and _is_eth(s[j - margin - 1:j]):
        j -= 1
    # s[i-1 : i-1+margin] ... keep exactly `margin` ether cells each side
    a = max(0, i - 1)
    b = min(len(s), j + 1)
    return s[a:b]


def compose(items, lead=0):
    row = ''
    r = None            # phase of the next cell after `row`
    for it in items:
        if it[0] == 'g':
            _, name, j, gap = it
            g = glider_word(name, j)
            pl = phase_of(g[:14])
            if r is None:
                row = ether_word((pl - lead) % 14, lead) + g
            else:
                f = gap
                while (r + f) % 14 != pl:
                    f += 1
                row += ether_word(r, f) + g
            r = (phase_of(g[-14:]) + 14) % 14
        elif it[0] == 'wall':
            _, q, gap = it
            f = gap
            while (r + f) % 14 != q:
                f += 1
            row += ether_word(r, f + 1)
            assert row[-1] == '1'
            r = None
        elif it[0] == 'ether':
            _, ph, n = it
            row = ether_word(ph, n)
            r = (ph + n) % 14
    return row
