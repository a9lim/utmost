"""Bench for the (2, 12) recut (notes: ../../../grill/recut-2x12.md).

Self-contained: a two-state machine from a readable table, a tape that
grows on both sides (the blank is a working symbol and the left end
creeps), a Grill Tag reference, the prefix-XOR register.

    python3 bench.py            # the (2, 13) of ../../../2x13.md
"""
import random

DIGITS = '0123456789abcdefghij'


class Machine:
    def __init__(self, name, symbols, rules, start='1'):
        """symbols: names, the blank first. rules: `state sym -> write dir
        next` or `state sym -> halt`, one per line, `#` comments. States
        are '0' and '1' (A and B of the repository's format)."""
        self.name, self.symbols, self.start = name, symbols, start
        self.blank = symbols[0]
        self.delta = {}
        for line in rules.split('\n'):
            line = line.split('#')[0].strip()
            if not line:
                continue
            lhs, rhs = line.split('->')
            q, s = lhs.split()
            assert q in '01' and s in symbols, line
            assert (q, s) not in self.delta, 'duplicate ' + line
            f = rhs.split()
            if f == ['halt']:
                self.delta[(q, s)] = None
            else:
                w, d, nq = f
                assert w in symbols and d in 'LR' and nq in '01', line
                self.delta[(q, s)] = (w, -1 if d == 'L' else 1, nq)

    def spec(self):
        rows = []
        for q in '01':
            row = ''
            for s in self.symbols:
                if (q, s) not in self.delta:
                    row += '???'
                    continue
                d = self.delta[(q, s)]
                row += '---' if d is None else (DIGITS[self.symbols.index(d[0])]
                                                + ('L' if d[1] < 0 else 'R') + 'AB'[int(d[2])])
            rows.append(row)
        return '_'.join(rows)

    def missing(self):
        return [(q, s) for q in '01' for s in self.symbols if (q, s) not in self.delta]

    def run(self, tape, head, max_steps, watch=None, read=None, max_words=10 ** 9,
            used=None, state=None):
        """Return (status, steps, words). status: 'halt', 'steps', 'words',
        or 'undefined (q, s)'. `watch`: set of (state, sym); at each, read(
        tape, head) is appended to words unless it returns None. `used`: a
        set that collects the entries taken. The halt counts as a step."""
        margin = 64
        tape = [self.blank] * margin + list(tape)
        head += margin
        state = state or self.start
        delta, blank = self.delta, self.blank
        words, steps = [], 0
        while steps < max_steps:
            if head == len(tape):
                tape.append(blank)
            elif head < 0:
                tape[0:0] = [blank] * 1024
                head += 1024
            key = (state, tape[head])
            if watch and key in watch:
                w = read(tape, head)
                if w is not None:
                    words.append(w)
                    if len(words) >= max_words:
                        return 'words', steps, words
            if used is not None:
                used.add(key)
            if key not in delta:
                return f'undefined {key}', steps, words
            d = delta[key]
            if d is None:
                self.last = (key, ''.join(tape).strip(blank))
                return 'halt', steps + 1, words
            tape[head] = d[0]
            head += d[1]
            state = d[2]
            steps += 1
        return 'steps', steps, words

    def trace(self, tape, head, max_steps, every=None, state=None):
        margin = 8
        tape = [self.blank] * margin + list(tape)
        head += margin
        state = state or self.start
        for step in range(max_steps):
            if head == len(tape):
                tape.append(self.blank)
            if head < 0:
                tape[0:0] = [self.blank] * 8
                head += 8
            key = (state, tape[head])
            if every is None or key in every:
                s = ''.join(tape[:head]) + '[' + tape[head] + ']' + ''.join(tape[head + 1:])
                print(f'{step:6d} {state} ' + s.strip(self.blank))
            if key not in self.delta:
                print('undefined', key)
                return
            d = self.delta[key]
            if d is None:
                print('halt at', key)
                return
            tape[head] = d[0]
            head += d[1]
            state = d[2]


# ---- Grill Tag reference (lean/Utmost/GrillTag.lean) ----------------------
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


def grill_trace(runs, word, limit):
    """(words before each dequeue, halts within `limit` dequeues)."""
    out = []
    for w in grill_steps(runs, word):
        out.append(w)
        if len(out) >= limit:
            return out, False
    return out, True


# ---- the prefix-XOR register ----------------------------------------------
def xor_encode(seq):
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


def pow2_at_least(n):
    p = 1
    while p < n:
        p *= 2
    return p


def reg_cells(cmds):
    """Register (as p/P, with the creeping left end `P P`) that leaves in
    state c for each c of `cmds` in turn, for ever; len(cmds) a power of
    two. A state-0 exit is followed by a spurious state-1 exit, which is
    not in `cmds`."""
    n = len(cmds)
    assert n & (n - 1) == 0, 'command string must have length 2^m'
    inv = [1 - c for c in cmds]
    reg = xor_encode(inv)
    assert xor_outputs(reg, 2 * n) == inv * 2
    return ['P', 'P'] + ['P' if c else 'p' for c in reg]


# ---- the (2, 13) of 2x13.md ------------------------------------------------
SYM213 = ['q', 'o', '<', '>', 'i', 'I', 'a', 'A', 'x', 'X', 'e', 'p', 'P']
REG = """
0 P -> p L 0
1 P -> p R 1
0 p -> P L 0
1 p -> q R 0
0 q -> P R 1
"""
WORD213 = """
0 > -> < R 0
1 > -> < R 1
0 < -> > L 0
1 < -> < L 0
0 i -> a R 0
1 i -> < L 1
0 I -> A R 0
1 I -> < R 0
0 a -> x L 0
1 a -> i L 1
0 A -> X L 0
1 A -> I L 1
0 X -> a R 0
1 X -> a R 1
0 x -> A R 0
1 x -> A R 1
0 e -> o L 0
1 e -> halt
0 o -> e L 1
1 o -> A R 1
1 q -> o L 0
"""
M213 = Machine('M213', SYM213, REG + WORD213)
SPEC213 = 'cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB'


def cmds214(runs):
    """Run n is 1^(2n+1) 0 1^j 0 (the j pad to a power of two)."""
    base = sum(2 * n + 3 for n in runs)
    pad = pow2_at_least(base) - base
    out = []
    for i, n in enumerate(runs):
        j = pad if i == len(runs) - 1 else 0
        out += [1] * (2 * n + 1) + [0] + [1] * j + [0]
    return out


def enc213(runs, word):
    left = reg_cells(cmds214(runs))
    return left + ['>'] + ['iI'[b] for b in word] + ['e'], len(left)


def read213(tape, head):
    if tape[head - 1] not in 'pP':
        return None
    rest = ''.join(tape[head:]).rstrip('q')
    body = rest.lstrip('>')
    if '<' in rest or not body.endswith('e') or not set(body[:-1]) <= {'i', 'I'}:
        return None
    return tuple(1 if c == 'I' else 0 for c in body[:-1])


def compare(machine, enc, watch, read, runs, word, limit=150, max_steps=3 * 10 ** 6,
            used=None, final_empty=True):
    """Compare with Grill Tag at every read. Returns ('halt'|'run', n)."""
    ref, halts = grill_trace(runs, word, limit)
    tape, head = enc(runs, word)
    status, steps, words = machine.run(tape, head, max_steps, watch, read, limit + 2, used)
    ctx = (machine.name, runs, word)
    if halts:
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps, words[-3:])
        want = ref + [()] if final_empty else ref
        assert words == want, ctx + ('trace differs', words[:6], want[:6])
        return 'halt', len(ref)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(ref))
    assert n > 0 and words[:n] == ref[:n], ctx + ('trace differs', words[:6], ref[:6])
    return 'run', n


def random_system(rng):
    runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 6))]
    word = [rng.randint(0, 1) for _ in range(rng.randint(0, 8))]
    return runs, word


if __name__ == '__main__':
    assert M213.spec() == SPEC213, M213.spec()
    tape = list('PPppPpPPpP>Ie')
    print('(2, 13) example:', M213.run(tape, tape.index('>'), 10 ** 6)[:2])
    rng = random.Random(13)
    used, nh, nr, deq = set(), 0, 0, 0
    watch = {('1', '>')}
    for _ in range(300):
        runs, word = random_system(rng)
        kind, n = compare(M213, enc213, watch, read213, runs, word, used=used)
        nh += kind == 'halt'
        nr += kind == 'run'
        deq += n
    print(f'(2, 13): 300 random systems, {nh} halt, {nr} run on, {deq} dequeues compared, '
          f'{len(used)} entries used')
