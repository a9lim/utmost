"""Virtual types of the 1s above a floor wall top w: run the parse's phase recursion from w
(phase 0), filling every gap too big to pass with virtual digits (phase 1, spacing 3).
Types: D digit (phase 1 at a virtual-digit position), Z zone (phase 0, gap 2 after a digit or
virtual digit), W wall cell (gap 1 after a phase-0 element), X check (gap 1 after a phase-1
element: the parse would halt there).  After an X the recursion continues as if phase 0."""

def vtypes(S, w):
    rest = sorted(x for x in S if x > w)
    out = []
    p, ph = w, 0          # last element (real or virtual) and its phase
    for x in rest:
        # fill virtual digits: from (p, ph) the next stop-insertion is at p+2+ph
        g = x - p
        while True:
            if ph == 0:
                if g == 1: t = 'W'; nph = 0; break
                if g == 2: t = 'D'; nph = 1; break
                # virtual digit at p+2
                p, ph = p + 2, 1; g = x - p; continue
            else:
                if g == 1: t = 'X'; nph = 0; break
                if g == 2: t = 'Z'; nph = 0; break
                if g == 3: t = 'D'; nph = 1; break
                p, ph = p + 3, 1; g = x - p; continue
        out.append((x, t)); p, ph = x, nph
    return out

def vstr(S, w, top=True):
    v = vtypes(S, w)
    # compress: digits D as '1', virtual zero digits not shown; show types
    return ''.join(t for x, t in v)
