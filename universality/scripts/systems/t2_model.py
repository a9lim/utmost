"""Second tied class (every unit token is also a marker), prefix form, token by token.

Program: a string over U (unit, counted) and S (separator, not counted), index 0 next to
the data.  Address n: cut at the n-th U; emit the tokens from the cut back to the data end
(U adds one to the open tail, S closes it).  An address past the last U is terminal.

Check of the cell rule.  With separators after sig[0] < sig[1] < ... units and every gap at
most sig[0] (so every constant is a pulse), a queue of own numbers obeys

    m_i(new) = fl(m_{i-1}(two rounds back)) + fr(m_i)

with fl(m) the largest separator position below m and fr(m) = m - fl(m)."""
import random

def step_tokens(prog, n, z):
    """returns (closed numbers appended, new open tail) or None if terminal"""
    pos = [i for i, c in enumerate(prog) if c == 'U']
    if n > len(pos): return None
    cut = pos[n - 1] if n >= 1 else -1
    out = []
    for i in range(cut, -1, -1):
        if prog[i] == 'U': z += 1
        else: out.append(z); z = 0
    return out, z

def build(sig, top):
    """separators after sig[k] units; `top` more units above the last separator"""
    prog = []; done = 0
    for s in sig:
        prog += ['U'] * (s - done) + ['S']; done = s
    prog += ['U'] * top
    return ''.join(prog)

def fl(sig, m): return max(s for s in sig if s < m)

def trial(rng):
    J = rng.randint(2, 6)
    t = rng.randint(3, 8)
    sig = [t]
    for _ in range(J - 1): sig.append(sig[-1] + rng.randint(1, t))
    top = t + 2
    prog = build(sig, top); N = sig[-1] + top
    cells = rng.randint(2, 5)
    m = [rng.randint(t + 1, sig[-1] + 1) for _ in range(cells)]
    # queue: each cell's number followed by the constants it emitted a round earlier
    prev_fl = [fl(sig, rng.randint(t + 1, sig[-1] + 1)) for _ in range(cells)]
    def consts(f):                                 # gaps below the separator f, top down
        i = sig.index(f)
        return [sig[k] - sig[k - 1] for k in range(i, 0, -1)]
    queue = []
    for c in range(cells): queue += [('own', c, m[c])] + [('k', c, g) for g in consts(prev_fl[c])]
    z = fl(sig, rng.randint(t + 1, sig[-1] + 1))   # weight left by the cell before the first
    first_in = z
    for rnd in range(6):
        new = []; new_m = list(m); new_fl = list(prev_fl)
        carry_in = [None] * cells
        for kind, c, n in queue:
            r = step_tokens(prog, n, z)
            if r is None: return True              # terminal: nothing more to compare
            out, z2 = r
            if kind == 'own':
                carry_in[c] = z
                assert out[0] == z + (n - fl(sig, n)), (sig, n, z, out)
                assert out[1:] == consts(fl(sig, n)) and z2 == t
                new_m[c] = out[0]; new_fl[c] = fl(sig, n)
                new += [('own', c, out[0])] + [('k', c, g) for g in out[1:]]
            else:
                assert out == [] and z2 == z + n   # a constant is a pulse of its own weight
            z = z2
        for c in range(1, cells):
            assert carry_in[c] == prev_fl[c - 1], (carry_in, prev_fl)
            assert new_m[c] == prev_fl[c - 1] + (m[c] - fl(sig, m[c]))
        m, prev_fl, queue = new_m, new_fl, new
    return True

if __name__ == '__main__':
    rng = random.Random(1)
    print('trials agreeing with the cell rule:', sum(trial(rng) for _ in range(3000)))
