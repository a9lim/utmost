"""visit probes. visit(T, q, u): ('H'|'E'|'?', None) or (r, word left); u cell 0 at the head.
python3 vp.py SPEC SIDE grow N         max real growth per (state, prefix of 3) over all words <= N
python3 vp.py SPEC SIDE v Q WORD       one visit, with the sub-visits of its top cell
"""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from walkabs import table, mirror, left_forever

def norm(t):
    t = list(t)
    while t and t[-1] == 0: t.pop()
    return tuple(t)

def mach(spec, side):
    sp = mirror(spec) if side == 'R' else spec
    T, m = table(sp)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    return T, m, lent

def visit(T, q0, u, steps=100000, subs=False):
    tape = list(u) + [0] * 4; pos = 0; q = q0; sv = []; cur = None; maxpos = 0
    for i in range(steps):
        if pos >= len(tape): tape += [0] * 32
        if pos >= len(u) and all(x == 0 for x in tape[pos:]) and left_forever(T, q):
            return ('E', None, sv, maxpos) if subs else ('E', None)
        a = T[(q, tape[pos])]
        if a is None: return ('H', None, sv, maxpos) if subs else ('H', None)
        tape[pos] = a[0]
        npos = pos + (1 if a[1] == 'L' else -1); q = a[2]
        if subs:
            if pos == 0 and npos == 1: cur = (q, norm(tape[1:]))
            if pos == 1 and npos == 0: sv.append(cur + (q, norm(tape[1:]))); cur = None
        pos = npos; maxpos = max(maxpos, pos)
        if pos < 0:
            return (q, norm(tape), sv, maxpos) if subs else (q, norm(tape))
    return ('?', None, sv, maxpos) if subs else ('?', None)

S = 'ABCDEFGH'
def w2s(w): return ''.join(map(str, w)) if w is not None else '-'

if __name__ == '__main__':
    spec, side, cmd = sys.argv[1:4]
    T, m, lent = mach(spec, side)
    if cmd == 'v':
        q = S.index(sys.argv[4]); u = tuple(int(c) for c in sys.argv[5])
        r = visit(T, q, u, subs=True)
        print(S[r[0]] if isinstance(r[0], int) else r[0], w2s(r[1]), 'maxpos', r[3])
        for s in r[2]: print('   sub', S[s[0]], w2s(s[1]), '->', S[s[2]] if isinstance(s[2], int) else s[2], w2s(s[3]))
    elif cmd == 'grow':
        N = int(sys.argv[4]); P = int(sys.argv[5]) if len(sys.argv) > 5 else 3
        best = {}
        for n in range(1, N + 1):
            for u in itertools.product((0, 1), repeat=n):
                if u[-1] == 0: continue
                for q in lent:
                    r = visit(T, q, u)
                    key = (S[q], w2s(u[:P]) + ('+' if n > P else '$'))
                    g = len(r[1]) - n if isinstance(r[0], int) else r[0]
                    b = best.setdefault(key, {})
                    b[g] = b.get(g, 0) + 1
        for k in sorted(best): print(k, sorted(best[k].items(), key=lambda t: str(t[0])))
