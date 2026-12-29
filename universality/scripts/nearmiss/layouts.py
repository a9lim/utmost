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


def run(machine, L, c, word, limit=60, maxq=200, pad=64, empty_grace=4):
    """Records of one instance, and how it ended."""
    t, head, state, left, R = L.tape(c, word)
    t += bytearray(pad + 8 * limit)
    recs, hw = [], head
    q, why = L.decode(t, left, R, len(t) - 2)
    if q is None:
        return recs, ('broken', 'start ' + why, 0)
    budget = lambda: 6 * (hw + 10) + 200
    if L.start_turn:
        st, head, state, _, hk, h2 = machine.run(t, head, state, left, L.turnmask, budget())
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
        st, head, state, _, hk, h2 = machine.run(t, head, state, left, L.turnmask, budget(), arrive=arr)
        hw = max(hw, h2)
        cmd = None
        if st == 4:
            cmd = L.cmd_states.get(state, ('s', state))
            st, head, state, _, hk, h2 = machine.run(t, head, state, left, L.turnmask, budget())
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
        q2, why = L.decode(t, left, R, hw)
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
        word = L.random_word(rng, rng.randint(1, wmax))
        out.append((c, word))
    return out
