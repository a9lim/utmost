"""Three-state designs that were run. Notes: ../../../grill/recut-3-states.md.

    python3 designs3.py            # quick cases, then random systems, per design
"""
import random
import sys

from bench import Design, REG, grill_steps, register, pow2_at_least

LOW = {'s': 0, 't': 1}


def unread(tape, i):
    """Bits of the lower-case cells from position i up to the end marker."""
    out = []
    while i < len(tape) and tape[i] in LOW:
        out.append(LOW[tape[i]])
        i += 1
    return tuple(out), (tape[i] if i < len(tape) else '_')


def check_b(design, runs, word, ref_limit=300, max_steps=3 * 10 ** 6):
    """Compare with Grill Tag for a machine that keeps `w ++ [0]` (the
    language of section 2). At every dequeue the unread word must be the
    reference word followed by one 0; when the reference is empty the machine
    reads that 0 and then halts on the empty word."""
    tape, head = design.encode(runs, word)
    ref, halts = [], True
    for w in grill_steps(runs, word):
        ref.append(w)
        if len(ref) >= ref_limit:
            halts = False
            break
    status, steps, words = design.run(tape, head, max_steps, ref_limit + 2)
    ctx = (design.name, runs, word)
    if halts:
        want = [w + (0,) for w in ref] + [(0,), ()]
        assert status == 'halt', ctx + ('reference halts, machine: ' + status, steps)
        assert words == want, ctx + ('trace differs', words[:5], want[:5])
        return 'halt', steps, len(ref)
    assert status in ('steps', 'words'), ctx + ('reference runs on, machine: ' + status,)
    n = min(len(words), len(ref))
    assert n > 0 and words[:n] == [w + (0,) for w in ref[:n]], ctx + ('trace differs', words[:5], ref[:5])
    return 'run', steps, n


def test_b(design, trials=400, seed=3, verbose=True):
    rng = random.Random(seed)
    nh = nr = deq = 0
    for _ in range(trials):
        runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 6))]
        word = [rng.randint(0, 1) for _ in range(rng.randint(0, 8))]
        kind, steps, n = check_b(design, runs, word)
        nh += kind == 'halt'
        nr += kind == 'run'
        deq += n
    if verbose:
        m, n = design.cell()
        print(f'{design.name}: ({m}, {n}), {design.entries()} entries of {m * n}; {trials} random '
              f'systems, {nh} halt with the same word at every dequeue, {nr} run on and agree '
              f'({deq} dequeues compared)')
        print('  spec:', design.spec())
        print('  unused:', ' '.join(q + ',' + s for q, s in design.unused()) or 'none')


# ---- G39: three states, nine symbols, every program ----------------------
# Case-toggle word (section 2) with a stable third gate V.
# Gate (the marked head cell): T open, S closed since the dequeue, V ready.
#   c = 0 (R0): on T cross inverting and append a 0; on S or V turn back.
#   c = 1 (R1): on T write V, cross without inverting, append a 0 (stop);
#               on S write V; on V dequeue (bounce: L marks the next cell).
# Run n is  1 0^(2n) 1 0^j.  Appendant (10)^n 0, so the word is w ++ [0].
G39_RULES = REG + """
R0 s -> T R R0      # cross, inverting, lower -> upper
R0 t -> S R R0
R1 s -> S R R1      # cross, not inverting
R1 t -> T R R1
L S -> s L L        # return, upper -> lower
L T -> t L L
L s -> S L L        # a cell no R state crossed: mark it (the head)
L t -> T L L
R0 S -> S L L       # closed
R0 T -> t R R0      # open; L re-marks it on the way back
R0 V -> V L L       # ready: closed, padding
R1 T -> V R R1      # stop: last cell of the grill
R1 S -> V L L
R1 V -> S R L       # dequeue: the gate becomes garbage, L marks the head
L V -> V L L
R0 W -> S R R0      # append a 0 (L lowers it), then
R1 W -> S R R0
R0 _ -> W L L       # the end marker again
L W -> halt         # the bounce found no cell
"""


def g39_cmds(runs):
    base = sum(2 * n + 2 for n in runs)
    pad = pow2_at_least(base) - base
    cmds = []
    for i, n in enumerate(runs):
        j = pad if i == len(runs) - 1 else 0
        cmds += [1] + [0] * (2 * n) + [1] + [0] * j
    return cmds


def g39_encode(runs, word):
    reg = register(g39_cmds(runs))
    tape = ['_'] + [str(c) for c in reg] + ['V'] + ['st'[b] for b in list(word) + [0]] + ['W']
    return tape, 0


def g39_read(tape, head):
    w, end = unread(tape, head + 1)
    assert end == 'W', (end, ''.join(tape))
    return w


G39 = Design('G39', ['L', 'R0', 'R1'], ['_', '0', '1', 's', 't', 'S', 'T', 'W', 'V'], G39_RULES,
             'L', g39_encode, {('R1', 'V')}, g39_read)

ALL = {d.name: d for d in (G39,)}

if __name__ == '__main__':
    from bench import small_cases
    names = [a for a in sys.argv[1:] if not a.isdigit()] or list(ALL)
    trials = next((int(a) for a in sys.argv[1:] if a.isdigit()), 400)
    for name in names:
        d = ALL[name]
        for runs, word in small_cases():
            check_b(d, runs, word, 60, 10 ** 6)
        print(f'{name}: small cases agree')
        test_b(d, trials)
