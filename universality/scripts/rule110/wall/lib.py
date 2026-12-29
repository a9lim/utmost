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

# Cook's glider gun, period (77, -20): one A right and one B left per cycle.
# Phase gun(A, f1_1) from Martinez et al., arXiv:0706.3348 App. A.16, in
# their ether rotation 11111000100110.
_e = '11111000100110'
SPEC['gun'] = (77, -20, None, None)
WORDS['gun'] = _e * 2 + '11111010110011101001100101111100000100110' + _e * 2
assert not is_periodic(WORDS['Ebar'], 15, -4)


def glider_word(name, j=0):
    """The glider's word after j steps, with 28 ether cells each side."""
    s = WORDS[name]
    if j == 0:
        return s
    if name == 'gun':
        out, pad = evolve_both(s, j, pad=14 * (j // 14 + 8))
        return out
    out, pad = evolve_both(s, j, pad=14 * (j // 14 + 8))
    return trim(out[j + 2:len(out) - j - 2])


def _is_eth(w):
    return phase_of(w[:14]) is not None and all(w[i] == w[i + 14] for i in range(len(w) - 14))


def core_span(s, win=28):
    """(first, last+1) of the non-ether part of s (alignment-aware)."""
    from r110 import defects
    n = len(s)
    d = defects(int(s, 2), 0, n, win)
    if not d:
        return (n // 2, n // 2)
    # defects gives bit pairs (left_bit, right_bit); string index = n-1-bit
    return (n - 1 - d[0][0], n - d[-1][1])


def trim(s, margin=28):
    a, b = core_span(s)
    return s[a - margin:b + margin]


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
