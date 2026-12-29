"""Reference systems on raw queue cells, as functions f(cmd, q) -> q2, or
'halt', or None where the system says nothing (a key it never meets).

Besides the rule tables of the parents (read off by infer.py), a few systems
written down directly, so that a neighbour on a layout can be matched with a
system no parent on that layout runs.

(7, 3) cells: 1 and 2 (the bits 0 and 1 in the plain code).
(3, 7) cells: s t (3 4) behind the gate, S T (5 6) the gate.
"""
import infer as IF


def from_rules(res, syms):
    name, rules, halts, runs, clash = res
    kf = dict(IF.keyfuns(syms))[name]

    def f(cmd, q):
        k = kf(cmd, q)
        if k in rules:
            j, W, V = rules[k]
            return W + q[j:] + V
        if k in halts:
            return 'halt'
        if k in runs:
            return 'runaway'
        return None
    return f


# ---- (7, 3), one cell a bit ------------------------------------------------------
def bq73(cmd, q):
    """The bit queue of the (14, 2): 0 appends 1 on a front 0 and 0 1 on a
    front 1; 1 deletes the front bit. (Raw 1 = bit 0, raw 2 = bit 1.)"""
    if not q:
        return None
    if cmd == 0:
        return q + (b'\x02' if q[0] == 1 else b'\x01\x02')
    return q[1:]


def pq73(cmd, q):
    """The parity queue of the (13, 2), whole push: 1 pops, 0 pushes 1 0 1 on
    an even number of zeros and 0 1 0 1 on an odd number."""
    if cmd == 1:
        return q[1:] if q else 'halt'
    return q + (b'\x02\x01\x02' if q.count(1) % 2 == 0 else b'\x01\x02\x01\x02')


def gt73(cmd, q):
    """Grill Tag in the machine's order (strict.py's Strict without the
    halt): 0 on a front 1 appends 1 0, on a front 0 nothing; 1 removes the
    front cell and appends 0 if it was a 1."""
    if not q:
        return None
    if cmd == 0:
        return q + b'\x02\x01' if q[0] == 2 else q
    return q[1:] + (b'\x01' if q[0] == 2 else b'')


# ---- (3, 7), a letter a cell: s = 1, t = 0 1; upper case = the front cell -----------
def bq37front(cmd, q):
    """The bit queue on letters, the front letter in upper case: 0 appends t
    on a front bit 1 (S) and s on a front bit 0 (T); 1 deletes the front bit
    (T -> S, S goes and the next letter is raised)."""
    if not q:
        return None
    g = q[0]
    if cmd == 0:
        return q + (b'\x04' if g == 5 else b'\x03')
    if g == 6:
        return b'\x05' + q[1:]
    if len(q) == 1:
        return b''
    return bytes([q[1] + 2]) + q[2:]


# ---- (12, 2), raw bits 0 and 1 (the queue of the (13, 2)) ---------------------------
def pq122(cmd, q):
    """The parity queue of the (13, 2): 1 pops (halt on the empty queue), 0
    pushes 1 0 1 on an even number of zeros and 0 1 0 1 on an odd number."""
    if cmd == 1:
        return q[1:] if q else 'halt'
    return q + (b'\x01\x00\x01' if q.count(0) % 2 == 0 else b'\x00\x01\x00\x01')


def bq122(cmd, q):
    if not q:
        return None
    if cmd == 0:
        return q + (b'\x01' if q[0] == 0 else b'\x00\x01')
    return q[1:]


# ---- (4, 4), raw cells 1 and 2 (bits 0 and 1), the queue front first ---------------
def pq44(cmd, q):
    """Upstream's parity queue on IPQ44's cells: 1 deletes (halt on the
    empty queue), 0 pushes 1 0 1 or 0 1 0 1 by the parity of the zeros."""
    if cmd == 1:
        return q[1:] if q else 'halt'
    return q + (b'\x02\x01\x02' if q.count(1) % 2 == 0 else b'\x01\x02\x01\x02')


def ipq44sys(cmd, q):
    """IPQ44's own system: the push integrates the queue first."""
    if cmd == 1:
        return q[1:] if q else 'halt'
    out, p = bytearray(), 0
    for c in q:
        p ^= c - 1
        out.append(1 + p)
    return bytes(out) + (b'\x01\x02' if p == 0 else b'\x02')


ABSTRACT = {
    '(4, 4)': {'PQ': pq44, 'IPQ': ipq44sys},
    '(12, 2)': {'PQ': pq122, 'BQ': bq122},
    '(7, 3)': {'BQ': bq73, 'PQ': pq73, 'GT': gt73},
    '(3, 7)': {'BQfront': bq37front},
}
