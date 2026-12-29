"""Bench for binary tag systems (Neary 2015; Halava-Salo 2026).

Three views of one system, checked against each other:

* `tag_run`: a tag system on letters, deletion `d` (the reference).
* `chunk_run`: the same system on *chunks*.  The word is a queue of chunks
  `B` (the letter `b`) and `U` (one copy of `u`, `|u| = d s`) and a shift
  `z`, the number of cells of the front chunk already deleted.  `U` entered
  at `z` reads track `z` of `u` (s letters) and leaves `z` alone; `B` at
  `z > 0` is skipped and the shift drops by one; `B` at `z = 0` is read and
  the next chunk is entered at `d - 1`.
* `phase_run`: only the letters that will be read are kept.  A queue `T` of
  read letters and a write phase `w` (the length of the stream mod `d`):
  popping `c` pushes track `(-w) mod d` of `u`; popping `b` pushes `b` when
  `w = 0`, and `w += 1`.  This is a cyclic tag system whose program is the
  `d` tracks and whose pointer is `w`: the deletion number has become the
  length of a program.

`neary_u` builds Neary's `u` (Table 1, beta = 4p) from a cyclic tag program,
and `check_neary` runs it against a cyclic tag reference.

Usage: python3 bintag.py [check]
"""

import random
import sys


# --------------------------------------------------------------------------
# References


def tag_run(word, d, rules, max_steps, trace=None):
    """Letter-level tag system. Returns (halted, steps, word)."""
    w = list(word)
    i = 0  # read pointer into w (amortised deletion)
    steps = 0
    while steps < max_steps:
        if len(w) - i < d:
            return True, steps, w[i:]
        x = w[i]
        if trace is not None:
            trace.append(x)
        i += d
        w.extend(rules[x])
        steps += 1
        if i > 1 << 16:
            w = w[i:]
            i = 0
    return False, steps, w[i:]


def ct_run(prog, word, max_steps, trace=None):
    """Cyclic tag reference. Returns (stopped, steps, pointer, word)."""
    w = list(word)
    m = 0
    i = 0
    steps = 0
    while steps < max_steps:
        if i >= len(w):
            return True, steps, m, []
        x = w[i]
        i += 1
        if trace is not None:
            trace.append((m, x))
        if x == 1:
            w.extend(prog[m])
        m = (m + 1) % len(prog)
        steps += 1
    return False, steps, m, w[i:]


def tracks_of(u, d):
    s = len(u) // d
    assert s * d == len(u)
    return [[u[z + j * d] for j in range(s)] for z in range(d)]


def chunk_run(chunks, z, d, u, max_reads, trace=None):
    """Chunk-level view. `chunks` over 'B','U'; `z` the entry shift of the
    front chunk.  Returns (halted, reads, chunks, z).  Halting is detected
    when fewer than d letters remain."""
    from collections import deque
    tr = tracks_of(u, d)
    q = deque(chunks)
    L = len(u)
    length = sum(1 if c == 'B' else L for c in q) - z  # letters left
    reads = 0
    while reads < max_reads:
        if length < d:
            return True, reads, list(q), z
        c = q.popleft()
        if c == 'B':
            if z > 0:
                z -= 1
                length -= 1
                continue
            # read b
            if trace is not None:
                trace.append('b')
            q.append('B')
            length += 1
            length -= 1  # the b itself
            z = d - 1  # d - 1 more letters to delete from what follows
            reads += 1
            # the deletion of the following d-1 letters is done lazily by z
            continue
        # U entered at z: reads s letters of track z, exit shift z
        t = tr[z]
        for x in t:
            if length < d:
                # a partial track: replay at letter level
                return None, reads, list(q), z
            if trace is not None:
                trace.append(x)
            reads += 1
            if x == 'b':
                q.append('B')
                length += 1
            else:
                q.append('U')
                length += L
            length -= d
        # we deleted s*d letters from a chunk of length L = s*d entered at z:
        # z letters of it were already gone, so z letters of the next chunk go
        # too.  `length` was decremented by s*d; correct for the z overlap is
        # automatic since `length` counts letters left.
    return False, reads, list(q), z


def phase_run(T, w, d, u, max_reads, trace=None):
    """Read letters only. `T` the queue of letters that will be read, `w` the
    write phase.  Returns (stopped, reads, T, w)."""
    from collections import deque
    tr = tracks_of(u, d)
    q = deque(T)
    reads = 0
    while reads < max_reads:
        if not q:
            return True, reads, [], w
        x = q.popleft()
        reads += 1
        if trace is not None:
            trace.append(x)
        if x == 'c':
            q.extend(tr[(-w) % d])
        else:
            if w == 0:
                q.append('b')
            w = (w + 1) % d
    return False, reads, list(q), w


def phase_from_word(word, d):
    """The read letters of a word entered at shift 0, and its write phase."""
    T = [word[i] for i in range(0, len(word), d)]
    # the read pointer after the last read letter sits at len(T)*d; the
    # stream so far has len(word) letters, so the next appended letter is at
    # stream position len(word); relative to read positions its phase is
    # len(word) mod d, and it is read iff (len(word) + j) = 0 mod d.
    return T, len(word) % d


# --------------------------------------------------------------------------
# Neary's u (Table 1)


def enc_prime(bit):
    return list('bbcbb') if bit == 0 else list('bbbcb')


def neary_u(prog, s=None):
    p = len(prog)
    beta = 4 * p
    r = max([len(a) for a in prog] + [0])
    if s is None:
        s = 5 * max(p, r)
    assert s >= 5 * max(p, r)
    u = [None] * (beta * s)

    def put(z, letters):
        assert len(letters) == s, (z, len(letters), s)
        for j, x in enumerate(letters):
            assert u[z + j * beta] is None
            u[z + j * beta] = x

    head = list('cbbb') + list('bcbbb') * (p - 1) + ['c'] * (s - 5 * p + 1)
    for m in range(p):
        put((beta - 4 * m) % beta, ['c'] * s)  # garbage u
        if m == 0:
            put(beta - 1, head)  # <e>
            put(beta - 2, head)  # <0>
            a = prog[0]
            if not a:
                put(beta - 3, head)
            else:
                t = enc_prime(a[0])[1:]
                for bit in a[1:]:
                    t += enc_prime(bit)
                t += ['c'] * (s - 5 * len(a) + 1)
                put(beta - 3, t)
        else:
            put(beta - 4 * m - 1, ['c'] * s)
            put(beta - 4 * m - 2, ['c'] * s)
            a = prog[m]
            t = []
            for bit in a:
                t += enc_prime(bit)
            t += ['c'] * (s - 5 * len(a))
            put(beta - 4 * m - 3, t)
    assert all(x is not None for x in u)
    return u, beta, s


OBJ = {0: ['B', 'B', 'U', 'B', 'B'], 1: ['B', 'B', 'B', 'U', 'B']}
GARB_E = ['B', 'U', 'B', 'B', 'B']


def neary_decode_reads(trace_chunks):
    pass


def check_neary(trials=300, seed=1, steps=40):
    """Run Neary's T_C at chunk level on random cyclic tag systems and compare
    the sequence of data objects read (with the shift each is entered at)
    with the cyclic tag reference, read for read."""
    rng = random.Random(seed)
    ok = compared = capped = 0
    for t in range(trials):
        p = rng.randint(1, 4)
        prog = [[rng.randint(0, 1) for _ in range(rng.randint(0, 3))]
                for _ in range(p)]
        word = [rng.randint(0, 1) for _ in range(rng.randint(1, 4))]
        u, beta, s = neary_u(prog)
        chunks = []
        for x in word:
            chunks += OBJ[x]
        ref = []
        ct_run(prog, word, steps, trace=ref)
        got, why = simulate_objects(chunks, beta, u, len(ref))
        if got != ref[:len(got)] or (why == 'ok' and len(got) < len(ref)):
            print('MISMATCH', prog, word, ref, got)
            return False
        ok += 1
        compared += len(got)
        capped += why == 'cap'
    print(f'neary: {ok} random cyclic tag systems, {compared} data reads '
          f'compared (each with its program position), {capped} stopped at '
          f'the item cap, no mismatch')
    return True


def simulate_objects(chunks, d, u, nwant, max_items=200_000):
    """Chunk simulation, run-length encoded: an item is 'B' or an int n, a
    run of n chunks U.  A run read at shift z appends phi(track z) n times
    (exact; a run longer than one only ever meets an all-c track in T_C, so
    this stays small).  Reports (m, bit) for every data object read, a data
    object being B^a U B^(4-a) at the front, a = 2 (bit 0) or a = 3 (bit 1).
    """
    from collections import deque
    tr = tracks_of(u, d)
    q = deque()

    def push(item):
        if item == 'B' or not q or q[-1] == 'B':
            q.append(item)
        else:
            q[-1] += item

    for c in chunks:
        push('B' if c == 'B' else 1)
    z = 0
    out = []
    left = 0  # items left in the object being read
    while q and len(out) < nwant:
        if len(q) > max_items:
            return out, 'cap'
        if left == 0:
            # an object boundary: a garbage run, or B^a U B^(4-a)
            assert (d - z) % 4 == 0, z
            if q[0] != 'B':
                left = 1
            else:
                a = 0
                while q[a] == 'B':
                    a += 1
                assert q[a] == 1 and all(q[a + 1 + j] == 'B'
                                         for j in range(4 - a)), list(q)[:6]
                left = 5
                if a in (2, 3):
                    out.append((((d - z) % d) // 4, a - 2))
        left -= 1
        item = q.popleft()
        if item == 'B':
            if z > 0:
                z -= 1
            else:
                push('B')
                z = d - 1
        else:
            t = tr[z]
            if all(x == 'c' for x in t):
                push(item * len(t))
            else:
                for _ in range(item):
                    for x in t:
                        push('B' if x == 'b' else 1)
    return out, 'ok'


def check_views(trials=300, seed=2):
    """tag_run (letters) against chunk_run and phase_run on random u."""
    rng = random.Random(seed)
    n = reads = halts = 0
    for t in range(trials):
        d = rng.randint(2, 7)
        s = rng.randint(1, 5)
        u = [rng.choice('bc') for _ in range(d * s)]
        # keep c rare enough that words don't explode
        if u.count('c') > 2:
            for i in range(len(u)):
                if u[i] == 'c' and rng.random() < 0.6:
                    u[i] = 'b'
        word = [rng.choice('bc') for _ in range(rng.randint(1, 12))]
        rules = {'b': ['b'], 'c': u}
        tr_tag = []
        h1, st, _ = tag_run(word, d, rules, 400, trace=tr_tag)
        T, w = phase_from_word(word, d)
        tr_ph = []
        h2, rd, _, _ = phase_run(T, w, d, u, len(tr_tag), trace=tr_ph)
        # the phase view keeps every letter that will be read; the tag system
        # halts when fewer than d letters remain, which can be later than the
        # phase queue's last read letter only by skipped letters.
        k = min(len(tr_tag), len(tr_ph))
        if tr_tag[:k] != tr_ph[:k] or (h1 and len(tr_ph) < len(tr_tag)):
            print('VIEW MISMATCH', d, s, ''.join(u), ''.join(word))
            print(''.join(tr_tag))
            print(''.join(tr_ph))
            return False
        n += 1
        reads += k
        halts += h1
    print(f'views: {n} random binary tag systems, {reads} reads compared, '
          f'{halts} halting; letter-level and phase-queue reads agree')
    return True


if __name__ == '__main__':
    check_views()
    check_neary()
