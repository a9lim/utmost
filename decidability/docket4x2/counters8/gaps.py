"""T10 in the gap formalism.  A configuration at a B-start: sorted 1-positions S and the start s.
parse(S, s): returns ('halt',) or ('stop', S', inserted, next_start or None).
Phase 0 at p: skip; gap 1 -> (p',0), 2 -> (p',1), >=3 -> insert p+2.
Phase 1 at p: clear; gap 1 -> halt, 2 -> (p',0), 3 -> (p',1), >=4 -> insert p+3.
Start at s: phase 0 at s-1 if s-1 in S else phase 1 at s.
Next start: the highest phase-0 1 of the parse (still present), else the highest 1 below the
parse's first 1."""
import bisect

def parse(S, s):
    S = sorted(S)
    Sset = set(S)
    if s - 1 in Sset: p, ph = s - 1, 0
    else: p, ph = s, 1
    first = p
    i = bisect.bisect_left(S, p)
    kept = []; cleared = []
    while True:
        nxt = S[i + 1] if i + 1 < len(S) else None
        g = (nxt - p) if nxt is not None else 10**9
        if ph == 0:
            kept.append(p)
            if g == 1: p, ph = nxt, 0
            elif g == 2: p, ph = nxt, 1
            else: ins = p + 2; break
        else:
            if g == 1: return ('halt', p)
            cleared.append(p)
            if g == 2: p, ph = nxt, 0
            elif g == 3: p, ph = nxt, 1
            else: ins = p + 3; break
        i += 1
    S2 = (Sset - set(cleared)) | {ins}
    if kept: nxt_start = kept[-1]
    else:
        below = [q for q in S2 if q < first]
        nxt_start = max(below) if below else None
    top_before = S[-1]
    return ('stop', S2, ins, nxt_start, ins > top_before, ph, kept, cleared)

def gapword(S, base=None):
    S = sorted(S)
    return ' '.join(str(b - a) for a, b in zip(S, S[1:]))
