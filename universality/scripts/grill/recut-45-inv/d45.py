"""D45: four states, five symbols, all 20 entries; NOT a simulation of Grill Tag
(notes: recut-4-5-inv.md, 6). It is P55 without the state Q: the pair `0 1`
is appended by L1, with (R0, _) filling the hole, and nothing appends the
single 0 that ends a grill. It runs the system "a 1 read at run n appends
(0 1)^n", which is a counter, and it has no halt.

    python3 d45.py
"""
from bench import Design, register, spec, commands
from p55 import REG4, encode, read_from

D45_RULES = REG4 + """
L0 a -> a L L0
L0 b -> b L L0
R0 a -> a L L0      # command 0, closed: nothing
R0 b -> b R L1      # command 0, open: cross as L1, append `0 1`
R1 a -> 0 L L0      # command 1: move on
R1 b -> 0 L L0      # command 1 on a 1: move on; the last 0 of the grill is missing
L1 a -> a R L1
L1 b -> b R L1
R1 _ -> b L R0      # past the far blank: the 1 of the pair
R0 _ -> a L L0      # the hole: its 0
"""

D45 = Design('D45', ['L0', 'L1', 'R0', 'R1'], ['_', '0', '1', 'a', 'b'], D45_RULES,
             'L0', encode, {('R1', 'a'), ('R1', 'b')}, read_from)


def pairs_only(runs, word, limit):
    """The queue before each move of the system D45 runs, with the pairs of
    the current run already appended when the first cell is a 1."""
    word, out, k = list(word), [], 0
    while word and k < limit:
        n = runs[k % len(runs)]
        if word[0]:
            word += [0, 1] * n
        out.append(tuple(word))
        word.pop(0)
        k += 1
    return out, not word


if __name__ == '__main__':
    print('spec:', spec(D45), ' entries:', D45.entries(), ' unused:', D45.unused())
    ok = 0
    for runs, word in [([1], [1, 0]), ([3], [1, 0]), ([1, 1], [0, 1, 0, 1, 0]), ([0, 2], [1, 0, 0, 1, 0]),
                       ([0, 1, 1, 2], [1, 0, 1, 0, 0, 1, 0, 1, 0, 0]), ([7], [0, 1, 0]), ([1, 0, 1, 0, 0, 0], [1, 1])]:
        ref, emptied = pairs_only(runs, word, 60)
        tape, head = encode(runs, word)
        status, steps, words = D45.run(tape, head, 10 ** 6, len(ref) - 1)
        n = min(len(words), len(ref))
        assert n > 0 and words[:n] == ref[:n], (runs, word, words[:4], ref[:4])
        print(runs, word, status, 'moves compared:', n, 'reference emptied:', emptied)
        ok += 1
    print(ok, 'cases agree with the pairs-only system')
