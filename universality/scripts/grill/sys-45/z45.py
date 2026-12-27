"""T45a' : a (4, 5) table with 19 instructions and a halt, and the system it
runs (System Z with the halting condition H). Notes: ../../../grill/system-4x5.md
sections 4 and 5.

    python3 z45.py              # spec, fixed cases, random cases
    python3 z45.py trace        # one trace by eye

The table is the second lane's T45a (toggle skeleton) with two entries
changed: `R0 _ -> 0 L L` (a closed command-0 trip appends a 0) and
`(R1, _)` is the halt.
"""
import random
import sys

from bench import Design, register, spec, instructions, agree, show

REGT = """
L 0 -> S L L        # L toggles A -> B (register sweep; also: mark a cell)
L 1 -> T L L
L _ -> _ R R0
R0 S -> 0 R R0      # prefix XOR on B-form, writing A-form
R0 T -> 1 R R1
R1 S -> 1 R R1
R1 T -> 0 R R0
L S -> 0 L L        # L toggles B -> A (return over crossed cells)
L T -> 1 L L
"""

Z45_RULES = REGT + """
R0 0 -> S R R0      # cross, A -> B
R0 1 -> T R R0
R1 0 -> S R Q       # command 1 caught on the first garbage cell; also the hop behind an open gate
R1 1 -> T R Q
Q 0 -> S R Q        # cross
Q 1 -> T R Q
Q T -> S L L        # command 1 on an open gate: close
Q S -> S R L        # command 1 on a closed gate: bounce, L marks the head (dequeue)
R0 _ -> 0 L L       # command 0, gate closed: append a 0
Q _ -> 1 L L        # command 0, gate open: append a 1
R1 _ -> halt        # command 0, gate open, nothing behind the gate
"""

A = {'0': 0, '1': 1}
B = 'ST'


def commands(runs):
    """Run n is `0^n 1`; the stream starts on the 1 that ends the last run."""
    s = []
    for n in runs:
        s += [0] * n + [1]
    return [s[-1]] + s[:-1]


def encodable(runs):
    n = sum(r + 1 for r in runs)
    return n & (n - 1) == 0


def queue_right(tape, i):
    out = []
    while i < len(tape) and tape[i] in A:
        out.append(A[tape[i]])
        i += 1
    return tuple(out)


def encode(runs, word):
    if not encodable(runs):
        return None
    reg = register(commands(runs))
    tape = ['_'] + [B[c] for c in reg] + ['0', 'S'] + [str(b) for b in word]
    return tape, 0


Z45 = Design("T45a'", ['L', 'R0', 'R1', 'Q'], ['_', '0', '1', 'S', 'T'], Z45_RULES,
             'L', encode, {('Q', 'S')}, lambda t, h: queue_right(t, h + 1))


# ---- System Z with the halting condition H --------------------------------
def z_ref(runs, word, limit):
    """Queues at each removal, and whether the system halts within `limit`
    removals. A 0 read at run p appends 0^(n_p), pointer + 1. A 1 read at
    run p appends 1^(n_p) 0^(n_(p+1)), pointer + 2. Halt (H): a 1 is removed
    as the last cell and n_p >= 1. Removing from the empty queue is the
    runaway: no halt, no further removal."""
    q = list(word)
    k = len(runs)
    p = 0
    out = []
    while len(out) < limit:
        out.append(tuple(q))
        if not q:
            return out, False
        x = q.pop(0)
        if x == 0:
            q += [0] * runs[p % k]
            p += 1
        else:
            if not q and runs[p % k] >= 1:
                return out, True
            q += [1] * runs[p % k] + [0] * runs[(p + 1) % k]
            p += 2
    return out, False


def z_echo(runs, word, passes):
    """The same system pass by pass, by the echo law: the symbol of h(w)
    at run r is repeated n_r times (h: 1 -> 10). Returns the words at the
    pass boundaries. No halting here; used to check the law against z_ref."""
    k = len(runs)
    p = 0
    w = list(word)
    out = [tuple(w)]
    for _ in range(passes):
        nxt = []
        for x in w:
            if x:
                nxt += [1] * runs[p % k] + [0] * runs[(p + 1) % k]
                p += 2
            else:
                nxt += [0] * runs[p % k]
                p += 1
        w = nxt
        out.append(tuple(w))
    return out


CASES = [
    ([1, 1], [1, 0, 1, 0]),
    ([3], [1, 0]),
    ([1, 0, 1, 2], [1, 1, 0]),
    ([0, 0, 1, 1], [1]),            # 1 read at a run of length 0, then revived
    ([1], [1]),                     # H at once
    ([3], [0, 0, 1]),
    ([0, 2, 0, 2], [0, 1, 1, 0, 1]),
    ([1, 0, 0, 3], [1, 0, 0, 1]),
    ([0, 0], [0, 1]),               # all runs dead: the queue runs out, runaway
    ([2, 0, 1, 1], []),             # empty start: runaway
]


def random_runs(rng, weight):
    """Runs with sum(n + 1) == weight."""
    runs = []
    left = weight
    while left > 0:
        n = min(left - 1, rng.choice([0, 0, 0, 1, 1, 2, 3, 5]))
        runs.append(n)
        left -= n + 1
    rng.shuffle(runs)
    return runs


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'trace':
        show(Z45, [1, 1], [1, 0, 1], 260)
        sys.exit()
    print(Z45.name, Z45.cell(), 'entries', Z45.entries(), 'instructions', instructions(Z45),
          'unused', Z45.unused())
    print('spec', spec(Z45))
    assert Z45.spec() == spec(Z45)
    tally = {'halt': 0, 'run': 0, 'skip': 0}
    for runs, word in CASES:
        kind, steps, n = agree(Z45, z_ref, runs, word, 60, 4 * 10 ** 5)
        tally[kind] += 1
        print(f'  {str(runs):>14} {str(word):>18}  {kind:4} steps {steps:7d} removals compared {n}')
    rng = random.Random(45)
    halts = []
    for trial in range(400):
        runs = random_runs(rng, rng.choice([4, 8, 8, 16, 16, 32]))
        word = [rng.randint(0, 1) for _ in range(rng.randint(1, 7))]
        kind, steps, n = agree(Z45, z_ref, runs, word, 50, 3 * 10 ** 5)
        tally[kind] += 1
        if kind == 'halt':
            halts.append((n, runs, word))
    print('fixed + random:', tally)
    halts.sort(reverse=True)
    print('longest halting cases (removals, runs, word):')
    for h in halts[:5]:
        print('   ', h)
    # the echo law against the removal-by-removal reference
    ok = 0
    for trial in range(300):
        runs = [rng.choice([0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 9))]
        word = [rng.randint(0, 1) for _ in range(rng.randint(1, 6))]
        passes = z_echo(runs, word, 4)
        if any(len(w) == 0 for w in passes) or len(passes[-1]) > 4000:
            continue
        # the queue at the removal that starts pass j is the word of pass j,
        # unless H fires first
        total = sum(len(w) for w in passes[:-1])
        seq, halted = z_ref(runs, word, total + 1)
        if halted or len(seq) <= total:
            continue
        at = 0
        for w in passes:
            assert seq[at] == w, (runs, word, at)
            at += len(w)
            if at >= len(seq):
                break
        ok += 1
    print('echo law agrees with the reference on', ok, 'systems, 4 passes each')
