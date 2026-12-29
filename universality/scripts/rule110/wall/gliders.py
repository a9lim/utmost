"""Glider words in ether, found by a direct periodicity search.

A glider word is a string of cells (left to right) whose first and last 14
cells are ether. `find(p, d, Lmax)` inserts every string u of length
L <= Lmax into ether (left phase fixed, right phase free) and keeps those
whose configuration repeats after p steps moved d cells right (d < 0: left).
Both sides of the field are forced ether (exact inside the light cone).
"""
from r110 import ETHER, step

E = ''.join(map(str, ETHER))


def ether_word(phase, n):
    """n cells of ether starting at rotation `phase` (left to right)."""
    return ((E * (n // 14 + 3))[phase:phase + n])


def phase_of(w14):
    k = (E + E).find(w14)
    return k if 0 <= k < 14 else None


def to_int(s):
    """Cells left to right -> int with bit 0 = rightmost cell."""
    return int(s, 2) if s else 0


def to_str(x, n):
    return format(x, '0%db' % n)[-n:] if n else ''


def evolve_both(s, steps, pad=None):
    """Evolve a word whose two ends are ether, keeping both ends exact by
    extending them with ether far enough. Returns the word (same length as
    the extended field) after `steps` steps and the pad used."""
    pad = pad if pad is not None else 14 * (steps // 14 + 2)
    pl = phase_of(s[:14])
    pr = phase_of(s[-14:])
    # extend left: ether ending at phase pl - ... so that it continues into s
    left = ether_word((pl - pad) % 14, pad)
    right = ether_word((pr + 14) % 14, pad)   # continues s[-14:]
    full = left + s + right
    n = len(full)
    x = to_int(full)
    m = (1 << n) - 1
    for _ in range(steps):
        x = step(x, m)
    return to_str(x, n), pad


def is_periodic(s, p, d):
    """Does word s (ether at both ends) repeat after p steps moved d right?"""
    out, pad = evolve_both(s, p)
    n = len(s)
    # the original s sits at [pad, pad + n); after the move it is at pad + d
    a = pad + d
    return out[a:a + n] == s


def find(p, d, Lmax, Lmin=1, pl=0, want=None):
    found = {}
    for L in range(Lmin, Lmax + 1):
        for u in range(1 << L):
            us = format(u, '0%db' % L)
            for pr in range(14):
                s = ether_word(pl, 28) + us + ether_word(pr, 28)
                if is_periodic(s, p, d):
                    # width: right ether offset relative to left continued
                    w = ((pl + 28 + L) - pr) % 14   # Cook's width: right ether moved w cells right
                    found.setdefault(w, []).append(us)
        if want and len(found) >= want:
            break
    return found


def strip(s):
    """Trim ether margins to 14 cells each side (keeps the phases)."""
    # find the leftmost i where s[i:i+28] is not ether-periodic
    def eth(w):
        return phase_of(w[:14]) is not None and all(w[i] == w[i + 14] for i in range(len(w) - 14))
    i = 0
    while i + 29 <= len(s) and eth(s[i + 1:i + 29]):
        i += 1
    j = len(s)
    while j - 29 >= 0 and eth(s[j - 29:j - 1]):
        j -= 1
    return s[i:j]
