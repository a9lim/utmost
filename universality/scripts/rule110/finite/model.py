"""The clean collision system read from fullcat pickles.

Base gliders: Cook's named ones plus H, Bhat and the E^n, G^n families.
Auto-registered products are renamed when their family and width identify
them (G~w4 from G1 + B is G2, E~w13 from E5 + Bbar is E9, ...).  Pure
trains: an auto type of family A (period (3, 2)) or B (period (4, -2)) is
n A's or n B's at fixed small spacing, n = width * 6^-1 mod 7 for A's
(A has width 6) and width * 8^-1 = width * 2 mod 7 for B's (B has width 8),
taking the smallest such n.

rules(pkls) -> list of Rule(x, y, cls, prods, ok)
kind(rule) -> 'strict' | 'train' | 'other' | 'unsettled'
"""
import pickle
from collections import Counter

ENS = {(5 + 8 * (n - 1)) % 14: n for n in range(1, 8)}   # E^n width -> n (mod 7 ambiguity)
VEL = {'A': 2 / 3, 'B': -1 / 2, 'Bbar': -1 / 2, 'C': 0.0, 'D': 1 / 5, 'E': -4 / 15,
       'Ebar': -4 / 15, 'F': -1 / 9, 'G': -1 / 3, 'H': -18 / 92}

BASE_NAMED = {'A', 'B', 'Bbar', 'Bhat', 'C1', 'C2', 'C3', 'D1', 'D2', 'Ebar', 'F', 'H'}


def is_base(n):
    if n in BASE_NAMED:
        return True
    if n[0] in 'EG' and n[1:].isdigit():
        return True
    return False


class Rule:
    __slots__ = ('x', 'y', 'cls', 'prods', 'ok', 'raw')

    def __init__(self, x, y, cls, prods, ok, raw):
        self.x, self.y, self.cls, self.prods, self.ok, self.raw = x, y, cls, prods, ok, raw

    def __repr__(self):
        return '%s + %s %s -> %s' % (self.x, self.y, self.cls, ' '.join(self.prods) or '0')


def rename_map(lib):
    """auto name -> canonical name for E^n, G^n identified by width."""
    m = {}
    for n, (fam, w, core, p, d) in lib.items():
        if '~' not in n:
            continue
        if fam == 'G':
            # G^n width 8n + 2 (G1 = 10)
            for k in range(1, 8):
                if (8 * k + 2) % 14 == w:
                    m[n] = 'G%d' % k if k > 1 else 'G1'
        if fam == 'E':
            for k in range(1, 8):
                if (8 * k - 3) % 14 == w:
                    m[n] = 'E?%d' % k     # E^k mod 7: resolve below
    return m


def train(n, lib):
    """('A', k) / ('B', k) if auto type n is a pure train, else None."""
    if n == 'A4':
        return ('A', 4)
    if n.startswith('A') and n[1:2].isdigit() and n.endswith('s'):
        return ('A', int(n[1]))
    if '~' not in n or n not in lib:
        return None
    fam, w, core, p, d = lib[n]
    if fam == 'A' and (p, d) == (3, 2):
        k = (w * 6) % 7
        return ('A', k if k else 7)
    if fam == 'B' and (p, d) == (4, -2):
        k = w % 7
        return ('B', k if k else 7)
    return None


def load(pkls, fixes=None):
    rules = []
    lib = {}
    for pk in pkls:
        d = pickle.load(open(pk, 'rb'))
        lib.update(d['lib'])
        for (x, y), seen in d['data'].items():
            for c, (v1, v2, o, ok) in sorted(seen.items()):
                prods = [n for n, v in o]
                rules.append(Rule(x, y, c, prods, ok, (v1, v2, o)))
    fixes = fixes or {}
    for r in rules:
        r.prods = [fixes.get(n, n) for n in r.prods]
    return rules, lib


def kind(r, lib):
    if not r.ok or any(n.startswith('?') for n in r.prods):
        return 'unsettled'
    if all(is_base(n) for n in r.prods):
        return 'strict'
    if all(is_base(n) or train(n, lib) for n in r.prods):
        return 'train'
    return 'other'


def dilute(r, lib):
    """Products with pure trains split into their members."""
    out = []
    for n in r.prods:
        t = train(n, lib)
        if t and not is_base(n):
            out += [t[0]] * t[1]
        else:
            out.append(n)
    return out


def crossing(r, prods=None):
    prods = r.prods if prods is None else prods
    return Counter(prods) == Counter([r.x, r.y])
