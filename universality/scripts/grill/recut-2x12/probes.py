"""Probes for the (2, 12) recut (notes: ../../../grill/recut-2x12.md).

    python3 probes.py loop    # the register's answer to a return in state 1
    python3 probes.py far     # transit-form placeholder: I appends X, Z appends x
    python3 probes.py j       # design J': 11 symbols, 19 entries, halts, wrong language
"""
import random
import sys

from bench import Machine, REG, reg_cells, pow2_at_least


def trips(machine, tape, head, max_steps, boundary):
    """Yield (step, 'out'|'in', state, tape string) at each crossing of
    the register's right edge (`boundary` = index of its last cell)."""
    margin = 64
    t = ['q'] * margin + list(tape)
    h, b, s = head + margin, boundary + margin, machine.start
    prev = b
    for step in range(max_steps):
        if h == len(t):
            t.append('q')
        if (prev, h) in ((b, b + 1), (b + 1, b)):
            yield step, 'out' if h == b + 1 else 'in', s, ''.join(t).strip('q')
        d = machine.delta.get((s, t[h]))
        if d is None:
            yield step, 'halt' if (s, t[h]) in machine.delta else 'undef', s, ''.join(t).strip('q')
            return
        prev = h
        t[h], h, s = d[0], h + d[1], d[2]


def loop():
    # word side: one cell `w` that sends every visitor straight back in a
    # state scripted by a counter cell to its right (hand-made answers).
    for answers in ['0000', '1000', '1010', '1100', '0100', '0110']:
        sym = ['q', 'p', 'P'] + [f'{k}' for k in range(5)] + ['a', 'b']
        rules = REG
        # cell k: reply answers[k] and become k+1 (state of visitor ignored)
        for k, a in enumerate(answers):
            for s in '01':
                rules += f'{s} {k} -> {k + 1} L {a}\n'
        for s in '01':
            rules += f'{s} 4 -> 4 L 0\n'
        m = Machine('loop', sym, rules)
        reg = reg_cells([1, 1, 1, 1])          # planned commands: all 1
        tape = reg + ['0']
        out = []
        for step, kind, s, tp in trips(m, tape, len(reg), 400, len(reg) - 1):
            if kind == 'out':
                out.append(s)
            if len(out) >= 9:
                break
        print('answers', answers, '-> trips', ''.join(out))


FAR = """
0 x -> a R 0
1 x -> a R 1
0 X -> A R 0
1 X -> A R 1
0 a -> x L 0
0 A -> X L 0
1 a -> A R 1        # placeholder: becomes a 1, a new placeholder follows
1 q -> a L 0
"""


def far():
    m = Machine('far', ['q', 'p', 'P', 'x', 'X', 'a', 'A'], REG + FAR)
    for cmds in ([1, 1, 1, 1], [0, 1, 1, 0], [1, 0, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1]):
        reg = reg_cells(cmds)
        tape = reg + ['a']
        want = ''.join('X' if c else 'x' for c in cmds)
        last = None
        n = 0
        for step, kind, s, tp in trips(m, tape, len(reg), 10 ** 5, len(reg) - 1):
            if kind == 'out' and tp.endswith('a'):
                word = tp[tp.rindex('P' if 'P' in tp[len(reg) - 1:len(reg)] else tp[len(reg) - 1]) + 1:]
            if kind == 'in':
                n += 1
                last = tp
            if n >= len(cmds) + cmds.count(0) + 1:
                break
        word = last[len(last.rstrip('xXaA')):]
        # the start state is itself one 1-trip, so the word begins with an X
        print('commands', cmds, '-> word', word, 'ok' if word.rstrip('a') == 'X' + want else 'DIFFERS X' + want)


J = """
0 > -> < R 0
1 > -> < R 1
0 < -> > L 0
1 r -> r L 0        # reflector left by a dequeued 0: a 1-trip is ignored
0 r -> < R 0        # the next dequeue passes it
0 x -> r L 0        # dequeue a 0
0 X -> < R 1        # dequeue a 1 and go on as an appending crossing
1 x -> A R 1        # crossing in state 1, with a toggle
1 X -> a R 1
0 a -> x L 0
0 A -> X L 0
1 e -> A R 1        # append
1 q -> e L 0
0 e -> halt         # a dequeue that finds no cell
"""


def jref(ms, word, limit):
    """Dequeue; a 1 toggles the rest once per crossing and appends one X
    per crossing, m + 2 crossings (X = 1)."""
    w, k, out = list(word), 0, []
    while w and len(out) < limit:
        out.append(tuple(w))
        b = w.pop(0)
        if b:
            for _ in range(ms[k % len(ms)] + 2):
                w = [1 - c for c in w] + [1]
        k += 1
    return out, not w


def j():
    sym = ['q', 'p', 'P', '>', '<', 'r', 'x', 'X', 'a', 'A', 'e']
    m = Machine('J', sym, REG + J)
    print('J:', len(sym), 'symbols,', len(m.delta), 'entries, spec', m.spec())
    rng = random.Random(5)
    nh = nr = deq = 0
    used = set()
    for _ in range(300):
        ms = [rng.choice([0, 0, 1, 2]) for _ in range(rng.randint(1, 4))]
        word = [rng.randint(0, 1) for _ in range(rng.randint(0, 6))]
        cmds = []
        for mm in ms:
            cmds += [0] + [1] * mm
        pad = pow2_at_least(len(cmds)) - len(cmds)
        if pad:                       # keep the test simple: skip odd weights
            continue
        reg = reg_cells(cmds)
        tape = reg + ['r'] + ['xX'[b] for b in word] + ['e']
        ref, halts = jref(ms, word, 60)

        def read(t, h):
            i = h
            while t[i] in '><r':
                i += 1
            body = ''.join(t[i:]).rstrip('q')
            if not body.endswith('e') or not set(body[:-1]) <= {'x', 'X'}:
                return None
            return tuple('xX'.index(c) for c in body[:-1])

        # a dequeue is state 0 stepping out of the register onto the marks
        st, steps, words = m.run(tape, len(reg), 2 * 10 ** 6, {('0', '>'), ('0', 'r')},
                                 lambda t, h: read(t, h) if t[h - 1] in 'pPq' else None,
                                 62, used)
        if halts:
            assert st == 'halt' and words == ref + [()], (ms, word, st, words[:4], ref[:4])
            nh += 1
        else:
            n = min(len(words), len(ref))
            assert st in ('steps', 'words') and n > 0 and words[:n] == ref[:n], (ms, word, st, words[:4], ref[:4])
            nr += 1
        deq += len(ref)
    print(f'J: {nh} halt, {nr} run on, {deq} dequeues compared, {len(used)} entries used')


if __name__ == '__main__':
    {'loop': loop, 'far': far, 'j': j}[sys.argv[1]]()
