"""ais523's (2, 14) machine against a Grill Tag reference.

The encoder is written from the prose of
https://codegolf.stackexchange.com/a/265539, not from the author's Jelly
program, so agreement here is a check of the description as well as of the
table. See ../../2x14.md.

    python3 probe.py            # the wiki example, then random systems
"""
import random
import sys

# ---- the table, as printed in the answer -------------------------------
RULES = """
0 e e r 1
0 P p l 0
1 P p r 1
0 p P l 0
1 p q r 0
0 q P r 1
* > < r *
0 < > l 0
1 < < l 0
0 i a r 0
1 i < l 1
0 I A r 0
1 I < r 0
0 a x l 0
1 a i l 1
0 A X l 0
1 A I l 1
* X a r *
* x A r *
0 _ o l 0
1 _ _ l halt
0 o _ l 1
1 o A r 0
"""
DELTA = {}
for line in RULES.split('\n'):
    f = line.split()
    if not f:
        continue
    for s in ('01' if f[0] == '*' else f[0]):
        nxt = s if f[4] == '*' else f[4]
        DELTA[(s, f[1])] = (f[2], -1 if f[3] == 'l' else 1, nxt)
assert len(DELTA) == 26

ORDER = '_o<>iIaAxXepPq'          # symbol i of the repository's format
DIGITS = '0123456789abcd'


def repo_spec():
    rows = []
    for s in '01':
        row = ''
        for c in ORDER:
            d = DELTA.get((s, c))
            if d is None or d[2] == 'halt':
                row += '---'
            else:
                row += DIGITS[ORDER.index(d[0])] + ('L' if d[1] < 0 else 'R') + 'AB'[int(d[2])]
        rows.append(row)
    return '_'.join(rows)


# ---- Grill Tag reference -----------------------------------------------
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


# ---- encoding ----------------------------------------------------------
def xor_encode(seq):
    """Register whose prefix-XOR orbit has `seq` as its last-cell outputs."""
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


def commands(runs):
    """Command string for a Grill Tag program: 1 = invert and append a 1,
    0 = invert and stop. A run n is 1^(2n+1) 0 1^j 0; the j pad the whole
    to a power of two."""
    base = sum(2 * n + 3 for n in runs)
    size = 1
    while size < base:
        size *= 2
    pad = size - base
    out = []
    for i, n in enumerate(runs):
        j = pad if i == len(runs) - 1 else 0
        out += [1] * (2 * n + 1) + [0] + [1] * j + [0]
    assert len(out) == size
    return out


def encode(runs, word):
    cmds = commands(runs)
    # the register stores a command inverted: a 1 in the last cell leaves
    # in state 0
    reg = xor_encode([1 - c for c in cmds])
    assert xor_outputs(reg, 2 * len(cmds)) == [1 - c for c in cmds] * 2
    left = 'e' + ''.join('P' if c else 'p' for c in reg)
    tape = left + '>' + ''.join('I' if b else 'i' for b in word)
    return list(tape), len(left)           # head on the '>', state 1


# ---- machine -----------------------------------------------------------
def run(tape, head, state, max_steps):
    """Run; return (halted, steps, words), `words` being the word each time
    the machine is idle with the head on the first cell right of the
    program in state 1 (the moment before a dequeue)."""
    words = []
    base = head
    steps = 0
    while steps < max_steps:
        if head == len(tape):
            tape.append('_')
        if head < 0:
            raise RuntimeError('left the tape to the left')
        sym = tape[head]
        if state == '1' and head == base:
            rest = ''.join(tape[base:]).rstrip('_')
            body = rest.lstrip('><')
            if set(rest[:len(rest) - len(body)]) <= {'>'} and set(body) <= {'i', 'I'}:
                words.append(tuple(1 if c == 'I' else 0 for c in body))
        d = DELTA.get((state, sym))
        if d is None:
            raise RuntimeError(f'undefined entry {(state, sym)} at step {steps}')
        if d[2] == 'halt':
            return True, steps + 1, words
        tape[head] = d[0]
        head += d[1]
        state = d[2]
        steps += 1
    return False, steps, words


def check(runs, word, ref_limit, max_steps):
    ref = []
    halts = True
    for w in grill_steps(runs, word):
        ref.append(w)
        if len(ref) >= ref_limit:
            halts = False
            break
    tape, head = encode(runs, word)
    halted, steps, words = run(tape, head, '1', max_steps)
    if halts:
        assert halted, (runs, word, 'reference halts, machine did not', steps)
        assert words[:-1] == ref and words[-1] == (), (runs, word, 'trace differs')
        n = len(ref)
    else:
        assert not halted, (runs, word, 'machine halts, reference does not')
        n = min(len(words), len(ref))
        assert n > 0 and words[:n] == ref[:n], (runs, word, 'trace differs')
    return halts, steps, n


if __name__ == '__main__':
    print('spec:', repo_spec())
    h, steps, n = check([0, 1, 1], [1, 1, 0, 1, 1, 0], 10 ** 6, 10 ** 8)
    print(f'wiki example [0,1,1] on 110110: halts={h}, {steps} machine steps, {n} dequeues')
    h, steps, n = check([1], [1], 200, 2 * 10 ** 6)
    print(f'[1] on 1: halts={h}; first {n} idle words agree')

    rng = random.Random(214)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    nh = nn = 0
    for _ in range(trials):
        runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 6))]
        word = [rng.randint(0, 1) for _ in range(rng.randint(0, 8))]
        h, steps, n = check(runs, word, 300, 3 * 10 ** 6)
        nh += h
        nn += not h
    print(f'{trials} random systems: {nh} halt and the machine halts with the same '
          f'words at every dequeue; {nn} do not halt within 300 dequeues and the '
          f'machine agrees on every word it reaches')
