"""The two tape layouts of the (7, 3) and (3, 7) near misses, as encoders and
decoders, and a run loop that turns a table into a sequence of
(command delivered, queue at the turn) records.

(7, 3), the layout of INV, FOLD, FH73, N1 ... (../after-14x2/strict.py):

    _  reverse(register)  zeros  _  queue  _          columns _ 0 1

  states L0 L1 R0 R1 E0 E1 W = A..G; the turn is L0 or L1 on the blank left
  of the register; the command is the state (R0 = C or R1 = D) that first
  stands on the separator blank; the queue is the raw cells after it up to
  the next blank.

(3, 7), the layout of the (3, 8) without W (G37, X37, T37PQ, SG37, ...):

    _  register  garbage  gate  queue  _              columns _ 0 1 s t S T

  (garbage: consumed cells, left as lower-case s t, which the sweep passes)

  states L R0 R1 = A B C; the turn is L on the blank left of the register;
  the command is the state (R0 = B or R1 = C) that first stands on the gate
  (the first upper-case cell); the queue is the raw cells from the gate to
  the next blank, gate first.

A record is (cmd, queue bytes). The run ends with one of
  ('halt', key, k)   the halt entry `key` read during command k
  ('limit',)         `limit` commands done
  ('long',)          the queue passed `maxq` cells
  ('runaway', k, cmd, q)  command k from queue q did not come back to the
                     turn within the step budget (or ran off the tape)
  ('empty', k) / ('empty-halt', k, k2, key)  the queue was b'' at command k,
                     and the table ran on / halted within a few commands
  ('broken', why, k) the tape stopped being the layout, or the head ran off.
"""
import random

import tm

BL = 0


def enc(n, s):
    if n == 0:
        return list(s)
    h = 2 ** (n - 1)
    a, b = s[:h], s[h:]
    return enc(n - 1, [x ^ y for x, y in zip(a, b)]) + enc(n - 1, b)


def register(c):
    e = len(c).bit_length() - 1
    assert 2 ** e == len(c)
    return enc(e, list(c))


class L73:
    name = '(7, 3)'
    nst, nsym = 7, 3
    turnmask = 0b11
    cmd_states = {2: 0, 3: 1}
    start_turn = True

    @staticmethod
    def tape(c, word):
        reg = register(c)
        left = 4
        t = bytearray([BL] * (left + 1) + [1 + b for b in reversed(reg)] + [BL] + list(word))
        return t, left + len(reg), 0, left, len(reg)

    @staticmethod
    def arrival(t, left, R):
        i = t.find(BL, left + 1)
        return i

    @staticmethod
    def decode(t, left, R, hw):
        if t[left] != BL:
            return None, 'left end'
        s = t.find(BL, left + 1)
        if s < 0 or s < left + 1 + R:
            return None, 'register'
        if t[left + 1: s].translate(None, b'\x01\x02'):
            return None, 'register cells'
        if t[left + 1 + R: s].translate(None, b'\x01'):
            return None, 'garbage'
        e = t.find(BL, s + 1)
        if e < 0:
            return None, 'no end'
        q = bytes(t[s + 1: e])
        if t[e: hw + 2].translate(None, b'\x00'):
            return None, 'debris right'
        return q, None

    @staticmethod
    def random_word(rng, n):
        return [rng.randint(1, 2) for _ in range(n)]


class L37:
    name = '(3, 7)'
    nst, nsym = 3, 7
    turnmask = 0b1
    cmd_states = {1: 0, 2: 1}
    start_turn = False

    @staticmethod
    def tape(c, word):
        reg = register(c)
        left = 4
        t = bytearray([BL] * (left + 1) + [1 + b for b in reg] + list(word))
        return t, left, 0, left, len(reg)

    @staticmethod
    def arrival(t, left, R):
        i = left + 1 + R
        while i < len(t) and t[i] in (3, 4):
            i += 1
        while i < len(t) and t[i] not in (5, 6):
            if t[i] == BL:
                return -1
            i += 1
        return i if i < len(t) else -1

    @staticmethod
    def decode(t, left, R, hw):
        if t[left] != BL:
            return None, 'left end'
        if t[left + 1: left + 1 + R].translate(None, b'\x01\x02'):
            return None, 'register cells'
        g = left + 1 + R
        while t[g] in (3, 4):
            g += 1
        if t[g] == BL:
            if t[g: hw + 2].translate(None, b'\x00'):
                return None, 'no gate'
            return b'', None
        if t[g] not in (5, 6):
            return None, 'no gate'
        e = t.find(BL, g + 1)
        if e < 0:
            return None, 'no end'
        if t[g + 1: e].translate(None, b'\x03\x04'):
            return None, 'queue cells'
        q = bytes(t[g: e])
        if t[e: hw + 2].translate(None, b'\x00'):
            return None, 'debris right'
        return q, None

    @staticmethod
    def random_word(rng, n):
        return [rng.randint(5, 6)] + [rng.randint(3, 4) for _ in range(n - 1)]


class L122:
    """(12, 2), the layout of the (13, 2) and the 22 halt-free tables of
    ../../12x2.md (../lab122/out/s2_nohalt.txt, rows U V W X L M A D B I E F
    here renamed A..L in that order):

        _  pairs 1 b (register)  0 (delimiter)  1^g (gap)  0 (marker)  queue

    The turn is L (here E) on a blank left of everything written; the reader
    writes a neutral pair 1 0 at the left end every command, so the left end
    moves and the turn is detected as such (left = -1 in the run loop). The
    command is the state on the delimiter: U (A) = push 0, W (C) = pop 1.
    The queue is the bits after the marker up to the last 1."""
    name = '(12, 2)'
    nst, nsym = 12, 2
    turnmask = 1 << 4
    cmd_states = {0: 0, 2: 1}
    start_turn = False
    moving_left = True
    PAD = 400

    @staticmethod
    def tape(c, word, gap=2):
        def enc2(bits):
            if len(bits) == 1:
                return list(bits)
            h = len(bits) // 2
            u, v = bits[:h], bits[h:]
            return enc2([a ^ b for a, b in zip(u, v)]) + enc2(v)
        t = bytearray(L122.PAD)
        for b in enc2(list(c)):
            t += bytes([1, b])
        R = len(t)          # the delimiter's cell
        t += bytes([0] + [1] * gap + [0] + list(word))
        return t, L122.PAD - 1, 4, -1, R

    @staticmethod
    def arrival(t, left, R):
        return R

    @staticmethod
    def decode(t, left, R, hw, lowest=None):
        i = lowest
        while i < R and t[i] == 1:
            i += 2
        if i != R or t[R] != 0:
            return None, 'register'
        if any(t[:lowest]):
            return None, 'left debris'
        j = R + 1
        while j < len(t) and t[j] == 1:
            j += 1
        if j == R + 1:
            return None, 'no gap'
        if j >= len(t) - 1:
            return None, 'no marker'
        end = max(j + 1, hw + 2)
        last = t.rfind(b'\x01', j + 1, end + 1)
        q = bytes(t[j + 1: last + 1]) if last >= 0 else b''
        return q, None

    @staticmethod
    def random_program(rng, e):
        """Upstream's discipline, which the 22 tables were searched under:
        every push follows a pop (groups of 1 to 5 pops and a push)."""
        n = 2 ** e
        while True:
            c = []
            while len(c) < n:
                c += [1] * rng.randint(1, 5) + [0]
            if len(c) == n:
                return c

    @staticmethod
    def random_word(rng, n):
        q = []
        for _ in range(max(1, (n + 1) // 2)):
            q += [1] if rng.random() < 0.5 else [0, 1]
        return q


class L44:
    """(4, 4), the layout of IPQ44 (../../5x4-architectures.md section 5,
    ../lab54arch/ipq44.py):

        _  q[n-1] .. q[0]  x^j  r[N-1] .. r[0]  _       columns _ 0 1 x

    with the head on the right blank in C, which is also the turn. The
    command is the state that first stands on the cell left of the register
    (A = push 0, B = delete 1 for IPQ44). The queue is read front first
    (q[0], next to the x's), so appends are at its far left end."""
    name = '(4, 4)'
    nst, nsym = 4, 4
    turnmask = 1 << 2
    cmd_states = {0: 0, 1: 1}
    start_turn = False
    PAD = 300

    @staticmethod
    def tape(c, word):
        t = bytearray(L44.PAD) + bytes(1 + b for b in reversed(word)) + bytes([3]) + bytes(1 + b for b in reversed(c)) + bytes([0])
        P = len(t) - 1
        return t, P, 2, P, len(c)

    @staticmethod
    def arrival(t, left, R):
        return left - R - 1

    @staticmethod
    def decode(t, left, R, hw):
        P = left
        if t[P] != 0 or t[P + 1: hw + 2].translate(None, b'\x00'):
            return None, 'debris right'
        if t[P - R: P].translate(None, b'\x01\x02'):
            return None, 'register'
        i = P - R - 1
        while t[i] == 3:
            i -= 1
        j = i
        while t[j] in (1, 2):
            j -= 1
        if t[j] != 0 or any(t[:j]):
            return None, 'left debris'
        return bytes(reversed(t[j + 1: i + 1])), None

    @staticmethod
    def random_word(rng, n):
        return [rng.randint(0, 1) for _ in range(n)]


def run(machine, L, c, word, limit=60, maxq=200, pad=64, empty_grace=4):
    """Records of one instance, and how it ended."""
    t, head, state, left, R = L.tape(c, word)
    t += bytearray(pad + 8 * limit)
    nz = [i for i in range(len(t)) if t[i]]
    recs, hw = [], max([head] + nz[-1:])
    moving = getattr(L, 'moving_left', False)
    low = [t.find(b'\x01')] if moving else [None]
    dec = (lambda t, left, R, hw: L.decode(t, left, R, hw, low[0])) if moving else L.decode
    def mrun(*a, **k):
        if moving:
            k['lowest'] = low[0]
        out = machine.run(*a, **k)
        if moving:
            low[0] = machine.lowest
        return out
    q, why = dec(t, left, R, len(t) - 2)
    if q is None:
        return recs, ('broken', 'start ' + why, 0)
    budget = lambda: 6 * (hw + 10) + 200
    if L.start_turn:
        st, head, state, _, hk, h2 = mrun(t, head, state, left, L.turnmask, budget())
        if st != 0:
            return recs, ('broken', 'no first turn', 0)
    empty_at = None
    for k in range(limit + 1):
        if not q and empty_at is None:
            empty_at = k
        if empty_at is not None and k >= empty_at + empty_grace:
            return recs, ('empty', empty_at)
        if k == limit:
            return recs, ('limit',)
        if len(q) > maxq:
            return recs, ('long',)
        if len(t) < hw + 3 * len(q) + 64:
            t += bytearray(len(t))
        arr = L.arrival(t, left, R)
        st, head, state, _, hk, h2 = mrun(t, head, state, left, L.turnmask, budget(), arrive=arr)
        hw = max(hw, h2)
        cmd = None
        if st == 4:
            cmd = L.cmd_states.get(state, ('s', state))
            st, head, state, _, hk, h2 = mrun(t, head, state, left, L.turnmask, budget())
            hw = max(hw, h2)
        if st == 1:
            if empty_at is not None:
                return recs, ('empty-halt', empty_at, k, hk)
            return recs, ('halt', hk, k, cmd, q)
        if empty_at is not None and st != 0:
            return recs, ('empty', empty_at)
        if st in (2, 3):
            return recs, ('runaway', k, cmd, q)
        if st != 0:
            return recs, ('broken', 'status %d' % st, k)
        if cmd is None:
            return recs, ('broken', 'no arrival', k)
        q2, why = dec(t, left, R, hw)
        if q2 is None:
            return recs, ('broken', why, k)
        recs.append((cmd, q, q2))
        q = q2
    return recs, ('limit',)


def instances(L, seed, n, maxlog=4, wmax=8):
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        e = rng.randint(1, maxlog)
        p = rng.choice((0.3, 0.5, 0.7))
        c = [int(rng.random() < p) for _ in range(2 ** e)]
        if hasattr(L, 'random_program'):
            c = L.random_program(rng, e)
        word = L.random_word(rng, rng.randint(1, wmax))
        out.append((c, word))
    return out
