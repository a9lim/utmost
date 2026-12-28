"""Grill Tag as ais523's BIX subset `a vtvt fd` on two states, thirteen
symbols: a variant of the (2, 13) in which the closing command appends a 0
without inverting (`0 x = 0 i`, `0 X = 0 I`) and the word's trailing 0 is
kept in the end mark `e`. Run n is the command string 1^(2n) 0 0. The row
of marks between the register and the word is the mode flag, as a count:
all `>` is idle or extending, and each trailing `<` is one 0-command still
owed before idle (a dequeued 0 leaves two, closing an extension one), so a
1-command meets a `<` and turns back. After the run's last 0 the
register's spurious 1 is the next dequeue. The machine halts on the word
"0" (Grill Tag empties it one dequeue later). Compared with the Grill Tag
reference of ../grill/recut-2x12/bench.py on random systems whose weight
sum(2n + 2) is a power of two."""
import random, sys
sys.path.insert(0, '../grill/recut-2x12')
from bench import Machine, REG, reg_cells, grill_trace, pow2_at_least

SYM = ['q', 'o', '<', '>', 'i', 'I', 'a', 'A', 'x', 'X', 'e', 'p', 'P']
WORD = """
0 > -> < R 0
1 > -> < R 1
0 < -> > L 0
1 < -> < L 0
1 i -> < L 1        # dequeue a 0: reflector, blocked
1 I -> < R 0        # dequeue a 1: go on in state 0
0 i -> a R 0        # ... crossing idle letters into transit, no inversion
0 I -> A R 0
1 x -> A R 1        # vt: invert into transit
1 X -> a R 1
0 x -> a R 0        # fd: no inversion
0 X -> A R 0
0 a -> x L 0        # return after vt / opening: extending
0 A -> X L 0
1 a -> i L 1        # return after fd: idle
1 A -> I L 1
0 e -> a R 1        # open: the trailing 0 of e becomes a letter
1 e -> halt         # dequeue on the word "0"
0 o -> e L 1        # fd: close, the appended 0 is e
1 o -> A R 1        # vt: append a 1
1 q -> o L 0
"""
M = Machine('FD13', SYM, REG + WORD)

def cmds(runs):
    out = []
    for n in runs:
        out += [1] * (2 * n) + [0, 0]
    return out

def enc(runs, word):
    left = reg_cells(cmds(runs))
    assert word and word[-1] == 0
    return left + ['>'] + ['iI'[b] for b in word[:-1]] + ['e'], len(left)

def read(tape, head):
    if tape[head - 1] not in 'pP':
        return None
    rest = ''.join(tape[head:]).rstrip('q')
    body = rest.lstrip('>')
    if '<' in rest or not body.endswith('e') or not set(body[:-1]) <= {'i', 'I'}:
        return None
    return tuple(1 if c == 'I' else 0 for c in body[:-1]) + (0,)

def random_spaced(rng, k):
    w = []
    while len(w) < k:
        w += [1, 0] if rng.random() < 0.5 else [0]
    return w

def main(seed=1, trials=400):
    rng = random.Random(seed)
    used, nh, nr, cmp = set(), 0, 0, 0
    print('spec', M.spec(), 'entries', len(M.delta))
    done = 0
    while done < trials:
        runs = [rng.choice([0, 0, 1, 1, 2, 3]) for _ in range(rng.randint(1, 4))]
        w = sum(2 * n + 2 for n in runs)
        if w & (w - 1):
            continue
        word = random_spaced(rng, rng.randint(1, 7))
        if word[-1] != 0:
            word.append(0)
        done += 1
        ref, halts = grill_trace(runs, word, 10 ** 4)
        tape, head = enc(runs, word)
        st, steps, words = M.run(tape, head, 3 * 10 ** 6, {('1', '>')}, read, 10 ** 6, used)
        dd = []
        for x in words:
            if not dd or dd[-1] != x:
                dd.append(x)
        if halts and len(ref) > 400:
            continue
        if halts:
            # the machine halts on the word "0": the reference's last word
            # before the empty one is "0"
            assert st == 'halt', (runs, word, st)
            assert ref[-1] == (0,) and dd == ref, (runs, word, dd[:5], ref[:5])
            nh += 1
        else:
            n = min(len(dd), len(ref))
            assert st == 'steps' and dd[:n] == ref[:n] and n > 3, (runs, word, st, dd[:4], ref[:4])
            nr += 1
        cmp += min(len(dd), len(ref))
    print(f'{nh} halt, {nr} run on, {cmp} words compared, {len(used)} entries read')

if __name__ == '__main__':
    main()
