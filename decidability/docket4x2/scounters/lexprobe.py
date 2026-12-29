"""The lex probe for the S-counters (4x2-scounters.md section 1).

A left visit (visits go deeper = L; R sides mirrored) on a tail w (cell 0 nearest) in
state q, simulated cell by cell. A snapshot of the tail is taken at every reversal of the
chosen kind ('nd': the head was moving near-ward and now moves deeper, i.e. a bounce;
'dn': the other way, a turn), and consecutive snapshots are compared at their nearest
differing cell. If every change there goes the same way (0->1 or 1->0), the snapshots fall
in the lex order with the near cell most significant, and a visit whose tail stays in G
cells has at most 2^G rounds.

usage: lexprobe.py SPEC SIDE N [nd|dn] [lang]   lang: all | no00 | no000
"""
import sys, itertools, collections

def table(spec, side):
    if side == 'R':
        spec = spec.translate(str.maketrans('LR', 'RL'))
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), +1 if c[1] == 'L' else -1, ord(c[2]) - 65)
    return T

def visit(T, q, w, kind='nd', fuel=100000):
    """returns (outcome, snapshots); outcome is a state letter, 'H', 'E' (deeper for ever
    over blanks) or '?'."""
    t = list(w) + [0] * 4
    p = 0; last = None; snaps = [tuple(w)]
    for _ in range(fuel):
        if p >= len(t) - 1: t += [0] * 16
        a = T[(q, t[p])]
        if a is None: return 'H', snaps
        x, d, q2 = a
        t[p] = x
        if last is not None and ((kind == 'nd' and last == -1 and d == +1) or
                                 (kind == 'dn' and last == +1 and d == -1)):
            snaps.append(strip(t))
        last = d; p += d; q = q2
        if p < 0:
            snaps.append(strip(t))
            return 'ABCD'[q], snaps
        if p > len(w) + 60 and not any(t[p:]): return 'E', snaps
    return '?', snaps

def strip(t):
    t = list(t)
    while t and t[-1] == 0: t.pop()
    return tuple(t)

def first_diff(a, b):
    n = max(len(a), len(b)); a = a + (0,) * (n - len(a)); b = b + (0,) * (n - len(b))
    for i in range(n):
        if a[i] != b[i]: return i, (a[i], b[i])
    return None, None

def lang_ok(w, lang):
    s = ''.join(map(str, w)) + '0' * 3
    if lang == 'no00': return '00' not in ''.join(map(str, w))
    if lang == 'no000': return '000' not in ''.join(map(str, w))
    return True

def enter_states(T):
    return sorted({a[2] for a in T.values() if a and a[1] == +1})

if __name__ == '__main__':
    spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
    kind = sys.argv[4] if len(sys.argv) > 4 else 'nd'
    lang = sys.argv[5] if len(sys.argv) > 5 else 'all'
    T = table(spec, side)
    import os; START = int(os.environ.get("START", "0"))
    qs = enter_states(T)
    print('visit states', ''.join('ABCD'[q] for q in qs))
    for q in qs:
        cnt = collections.Counter(); outc = collections.Counter(); ex = {}
        for n in range(0, N + 1):
            for w in itertools.product((0, 1), repeat=n):
                if n and w[-1] == 0: continue
                if not lang_ok(w, lang): continue
                r, sn = visit(T, q, w, kind)
                outc[r] += 1
                inner = (sn[1:-1] if r in "ABCD" else sn[1:]) if START == 0 else (sn[:-1] if r in "ABCD" else sn)
                for a, b in zip(inner, inner[1:]):
                    i, c = first_diff(a, b)
                    cnt[c] += 1
                    if c not in ex: ex[c] = (''.join(map(str, w)), ''.join(map(str, a)), ''.join(map(str, b)), i)
        print('ABCD'[q], dict(outc), dict(cnt))
        for c, e in ex.items():
            print('   ', c, 'w=%s  %s -> %s at %s' % e)
