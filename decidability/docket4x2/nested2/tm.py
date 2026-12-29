"""Shared helpers for the family 1LA0LB_?LC0RD_?LA---_0RB1RD (decidability/targets/4x2-nested.md).
Machine simulation by cells, with the right-frontier visit as the unit."""
MEMBERS = {
    'A':   '1LA0LB_1LC0RD_1LA---_0RB1RD',
    'AT1': '1LA0LB_0LC0RD_1LA---_0RB1RD',
    'AT2': '1LA0LB_1LC0RD_0LA---_0RB1RD',
}

def parse(spec):
    T = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(2):
            a = part[3 * s:3 * s + 3]
            T[(q, s)] = None if a == '---' else (int(a[0]), a[1], ord(a[2]) - 65)
    return T

def visit(T, w, q=3, cap=10**7):
    """From state q on the blank right of word w (list of 0/1, blanks beyond both ends), run until
    the head is next on a blank with only blanks right of it (a frontier visit), halt, or the closed
    set (A on a blank, only blanks left). Returns ('V', word, state) / ('H',) / ('C',) / ('CAP',)."""
    tape = dict(enumerate(w))
    pos = len(w)
    lo = 0
    while tape.get(lo, 0) == 0 and lo < pos: lo += 1
    hi = max([k for k, v in tape.items() if v] + [-1])
    steps = 0
    first = True
    while steps < cap:
        s = tape.get(pos, 0)
        if not first and s == 0 and pos > hi:
            l2 = min([k for k, v in tape.items() if v] + [pos])
            word = [tape.get(i, 0) for i in range(l2, pos)]
            return ('V', word, q, steps)
        first = False
        a = T[(q, s)]
        if a is None: return ('H', steps)
        wv, d, nq = a
        tape[pos] = wv
        if wv: hi = max(hi, pos)
        pos += 1 if d == 'R' else -1
        q = nq; steps += 1
        if q == 0 and tape.get(pos, 0) == 0:
            l2 = min([k for k, v in tape.items() if v] + [pos + 1])
            if pos < l2: return ('C', steps)
    return ('CAP', steps)

def runs(word):
    """word (list, starting and ending with 1) -> [(gap_before, run)], first gap None."""
    out = []; i = 0; n = len(word); gap = None
    while i < n:
        j = i
        while j < n and word[j] == 0: j += 1
        if j > i: gap = j - i
        i = j
        while j < n and word[j] == 1: j += 1
        out.append((gap if out else None, j - i))
        i = j
    return out

def unruns(pairs):
    w = []
    for g, r in pairs:
        if g: w += [0] * g
        w += [1] * r
    return w
