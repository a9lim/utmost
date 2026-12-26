"""Shared harness for the recut designs in ../../../grill/recut-4-5-states.md.

A design is a `Design`: a table in a readable syntax, an encoder from a Grill
Tag system to a start tape, and a reader that recovers the word at the moment
the machine is about to dequeue. `test_design` compares the machine with the
Grill Tag reference word by word, on halting and on non-halting systems.

Model: the repository's. Moves are left and right, symbol 0 is the blank,
the start tape is finite, and the machine halts by an explicit halt entry.
"""
import random

BLANK = '_'


class Design:
    def __init__(self, name, states, symbols, rules, start, encode, watch, read,
                 note=''):
        """states: names, the start state first. symbols: names, blank first.
        rules: text, one `state sym -> write dir next` or `state sym -> halt`
        per line; `#` starts a comment. encode(runs, word) -> (tape, head) or
        None when the design cannot take the program. watch: the set of
        (state, sym) entries at which the word is read. read(tape, head) ->
        tuple of bits."""
        self.name = name
        self.states = states
        self.symbols = symbols
        self.start = start
        self.encode = encode
        self.watch = watch
        self.read = read
        self.note = note
        self.delta = {}
        for line in rules.split('\n'):
            line = line.split('#')[0].strip()
            if not line:
                continue
            lhs, rhs = line.split('->')
            q, s = lhs.split()
            assert q in states and s in symbols, line
            assert (q, s) not in self.delta, 'duplicate ' + line
            f = rhs.split()
            if f == ['halt']:
                self.delta[(q, s)] = None
            else:
                w, d, nq = f
                assert w in symbols and d in 'LR' and nq in states, line
                self.delta[(q, s)] = (w, -1 if d == 'L' else 1, nq)
        assert states[0] == start, 'the start state must be state A'
        assert symbols[0] == BLANK

    def entries(self):
        return len(self.delta)

    def cell(self):
        return len(self.states), len(self.symbols)

    def spec(self):
        """The table in the repository's format."""
        digits = '0123456789abcdefghij'
        rows = []
        for q in self.states:
            row = ''
            for s in self.symbols:
                d = self.delta.get((q, s))
                if d is None:
                    row += '---'
                else:
                    row += (digits[self.symbols.index(d[0])] + ('L' if d[1] < 0 else 'R')
                            + 'ABCDEFGH'[self.states.index(d[2])])
            rows.append(row)
        return '_'.join(rows)

    def unused(self):
        return [(q, s) for q in self.states for s in self.symbols
                if (q, s) not in self.delta]

    def run(self, tape, head, max_steps, max_words):
        """Return (status, steps, words). status is 'halt', 'steps', 'words'
        or an error string."""
        tape = list(tape)
        state = self.start
        words = []
        steps = 0
        delta, watch = self.delta, self.watch
        while steps < max_steps:
            if head == len(tape):
                tape.append(BLANK)
            if head < 0:
                return 'left the tape to the left', steps, words
            key = (state, tape[head])
            if key in watch:
                words.append(self.read(tape, head))
                if len(words) > max_words:
                    return 'words', steps, words
            if key not in delta:
                return f'undefined entry {key} at step {steps}', steps, words
            d = delta[key]
            if d is None:
                return 'halt', steps + 1, words
            tape[head] = d[0]
            head += d[1]
            state = d[2]
            steps += 1
        return 'steps', steps, words

    def trace(self, tape, head, max_steps, every=None):
        """Print configurations (for looking at a design by eye)."""
        tape = list(tape)
        state = self.start
        for step in range(max_steps):
            if head == len(tape):
                tape.append(BLANK)
            key = (state, tape[head])
            if every is None or key in every:
                print(f'{step:6d} {state:>3} ' + ''.join(tape[:head]) + '[' + tape[head] + ']'
                      + ''.join(tape[head + 1:]))
            d = self.delta.get(key)
            if d is None:
                print('halt' if key in self.delta else f'undefined {key}')
                return
            tape[head] = d[0]
            head += d[1]
            state = d[2]


# ---- Grill Tag reference (lean/Utmost/GrillTag.lean) ---------------------
def grill_steps(runs, word):
    """Yield the word before each dequeue; stop when it is empty."""
    word = list(word)
    k = 0
    while word:
        yield tuple(word)
        b = word.pop(0)
        if b:
            word += [0] + [1, 0] * runs[k % len(runs)]
        k += 1


# ---- the prefix-XOR register ---------------------------------------------
def xor_encode(seq):
    """Register whose prefix-XOR orbit has `seq` as its last-cell outputs
    (the output of a sweep is the value the last cell takes in it)."""
    if len(seq) == 1:
        return list(seq)
    h = len(seq) // 2
    a, b = seq[:h], seq[h:]
    return xor_encode([x ^ y for x, y in zip(a, b)]) + xor_encode(b)


def xor_outputs(reg, count):
    reg = list(reg)
    out = []
    for _ in range(count):
        acc = 0
        for i, c in enumerate(reg):
            acc ^= c
            reg[i] = acc
        out.append(reg[-1])
    return out


def register(cmds):
    """Cells of a register that puts out `cmds` forever; len a power of two."""
    n = len(cmds)
    assert n & (n - 1) == 0, 'command string must have length 2^m'
    reg = xor_encode(cmds)
    assert xor_outputs(reg, 2 * n) == list(cmds) * 2
    return reg


def pow2_at_least(n):
    p = 1
    while p < n:
        p *= 2
    return p


# ---- the test of point 3 -------------------------------------------------
def check(design, runs, word, ref_limit=300, max_steps=3 * 10 ** 6):
    """Compare one system. Returns ('halt'|'run'|'skip', steps, dequeues)."""
    enc = design.encode(runs, word)
    if enc is None:
        return 'skip', 0, 0
    tape, head = enc
    ref = []
    halts = True
    for w in grill_steps(runs, word):
        ref.append(w)
        if len(ref) >= ref_limit:
            halts = False
            break
    status, steps, words = design.run(tape, head, max_steps, ref_limit)
    ctx = (design.name, runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words[:-1] == ref and words[-1] == (), ctx + ('trace differs', words[:6], ref[:6])
        return 'halt', steps, len(ref)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(ref))
    assert n > 0 and words[:n] == ref[:n], ctx + ('trace differs', words[:6], ref[:6])
    return 'run', steps, n


def test_design(design, trials=400, seed=45, verbose=True):
    rng = random.Random(seed)
    nh = nr = ns = 0
    deq = 0
    done = 0
    while done < trials:
        runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 6))]
        word = [rng.randint(0, 1) for _ in range(rng.randint(0, 8))]
        kind, steps, n = check(design, runs, word)
        if kind == 'skip':
            ns += 1
            if ns > 50 * trials:
                break
            continue
        done += 1
        nh += kind == 'halt'
        nr += kind == 'run'
        deq += n
    if verbose:
        m, n = design.cell()
        print(f'{design.name}: ({m}, {n}), {design.entries()} entries of {m * n}; '
              f'{done} random systems, {nh} halt with the same word at every dequeue, '
              f'{nr} run on and agree on every word reached ({deq} dequeues compared); '
              f'{ns} programs skipped as not encodable')
        print('  spec:', design.spec())
        print('  unused:', ' '.join(q + ',' + s for q, s in design.unused()) or 'none')
    return nh, nr, ns
