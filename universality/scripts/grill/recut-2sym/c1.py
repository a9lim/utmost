"""C1 with a halt: seventeen states, two symbols (notes: ../../../grill/recut-2-symbols.md, 4).

Tape   _ 1 | (0,v)(1,v)...(1,v) | (1,0)... | (0,q)(1,q)...(1,q) | _ _
        ^ sentinel   register        consumed    queue: A = (.,0), B = (.,1)

Pairs are (marker, value). The front letter's marker is the separator. Start
state L0 on the value cell left of the separator. A run n is the commands
0^n 1; the queue is the Grill Tag word and one more 0, read as letters
A = 0 and B = 1 0.

    python3 c1.py [trials]
"""
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'recut-45'))
from harness import Design, grill_steps, register  # noqa: E402

RULES = """
L0 _ -> _ L M0
L0 1 -> 1 L M1
L1 _ -> 1 L M1
L1 1 -> _ L M0
M0 _ -> _ R Rp0     # left end of the register: the command is the state
M0 1 -> 1 L L0
M1 _ -> _ R Rp1
M1 1 -> 1 L L1
Rp0 _ -> _ R R0     # skip a value
Rp0 1 -> 1 R R0
Rp1 _ -> _ R R1
Rp1 1 -> 1 R R1
R0 _ -> _ R E0      # separator, or the end of the queue
R0 1 -> 1 R Rp0
R1 _ -> 1 R E1      # the same; writes the marker
R1 1 -> 1 R Rp1
E0 _ -> _ L W       # A: nothing
E0 1 -> 1 R P       # B: append a B
E1 _ -> _ R Z       # A: consume. Also after an appended A
E1 1 -> _ L U       # B: it is an A now
U _ -> 1 L W        # value of an appended B
U 1 -> _ R Rp1      # separator back; cross and append an A
Z _ -> _ L Wp       # back from an append; or nothing left, and W finds no separator
Z 1 -> _ L L0       # the next letter's marker is the separator
P _ -> 1 R U        # end of the queue: marker of the new B
P 1 -> 1 R Pp
Pp _ -> _ R P
Pp 1 -> 1 R P
W _ -> _ L X        # separator (or the left end of the register)
W 1 -> 1 L Wp
Wp _ -> _ L W
Wp 1 -> 1 L W
X _ -> _ L M0       # the value left of the separator: start the sweep
X 1 -> halt         # the sentinel: no separator was left
"""
STATES = ['L0', 'L1', 'M0', 'M1', 'Rp0', 'Rp1', 'R0', 'R1', 'E0', 'E1', 'U', 'Z', 'P', 'Pp', 'W', 'Wp', 'X']


def letters(bits):
    out, i = [], 0
    while i < len(bits):
        if bits[i]:
            assert bits[i + 1] == 0, 'the word is not spaced'
            out.append(1)
            i += 2
        else:
            out.append(0)
            i += 1
    return out


def encode(runs, word):
    cmds = []
    for n in runs:
        cmds += [0] * n + [1]
    if len(cmds) & (len(cmds) - 1):
        return None
    reg = list(reversed(register(cmds)))
    tape = ['_', '1']
    for i, v in enumerate(reg):
        tape += ['1' if i else '_', '1' if v else '_']
    tape += ['1', '_']
    head = len(tape) - 1
    for i, q in enumerate(letters(list(word) + [0])):
        tape += ['1' if i else '_', '1' if q else '_']
    return tape, head


def read(tape, head):
    out, i = [], head
    while i < len(tape) and tape[i] == '1':
        out += [1, 0] if tape[i + 1] == '1' else [0]
        i += 2
    return tuple(out)


C1 = Design('C1', STATES, ['_', '1'], RULES, 'L0', encode, {('Z', '1')}, read)


def check(runs, word, limit=60, max_steps=4 * 10 ** 6):
    enc = encode(runs, word)
    if enc is None:
        return 'skip'
    ref = []
    halts = True
    for w in grill_steps(runs, word):
        ref.append(w)
        if len(ref) > limit:
            halts = False
            break
    want = [(ref[k + 1] if k + 1 < len(ref) else ()) + (0,)
            for k in range(len(ref) - (0 if halts else 1)) if ref[k][0] == 0]
    status, steps, words = C1.run(enc[0], enc[1], max_steps, len(want) + 1)
    ctx = (runs, word, status, steps)
    if halts:
        assert status == 'halt' and words == want, ctx + (words[:3], want[:3])
        return 'halt'
    n = min(len(words), len(want))
    assert status in ('steps', 'words') and words[:n] == want[:n], ctx + (words[:3], want[:3])
    assert n > 0 or not want, ctx
    return 'run'


if __name__ == '__main__':
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    rng = random.Random(142)
    count = {'halt': 0, 'run': 0}
    for runs, word in [([0], []), ([0], [0]), ([0], [1, 0]), ([1], [1, 0]), ([3], [1, 0]),
                       ([1, 1], [0, 1, 0]), ([0, 1, 1, 2], [1, 0, 0, 1, 0]), ([7], [0, 1, 0])]:
        count[check(runs, word)] += 1
    done = 0
    while done < trials:
        runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 6))]
        word = []
        for _ in range(rng.randint(0, 5)):
            word += rng.choice([[0], [0], [1, 0]])
        kind = check(runs, word)
        if kind != 'skip':
            count[kind] += 1
            done += 1
    m, n = C1.cell()
    print(f'C1: ({m}, {n}), {C1.entries()} entries of {m * n}, unused {C1.unused()}')
    print(f'{count["halt"]} systems halt with the same queue at every consumption; '
          f'{count["run"]} run on and agree on every queue reached')
