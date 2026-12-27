"""Bench for the (7, 3) lane: a table string against Grill Tag at every run.

Self-contained. A design is a table string (columns `_ 0 1`, symbols 0 1 2,
`---` the halt), a tape encoder and an observer. The default encoder and
observer are those of INV's layout (../../../8x3.md):

    _  reverse(register)  zeros  _  c  rest of the queue  _

head on the cell left of the separator, state A (= L0); the queue is Grill
Tag's word and one more 0, inverted (a Grill Tag 1 is tape `0` = symbol 1, a
Grill Tag 0 is tape `1` = symbol 2).

The machine is "at rest" each time it enters L0 from a state that is not L0
or L1 (once for each command). The k-th rest ends command k. After the
command 1 that ends run j the queue must be Grill Tag's word after j steps
and one more 0.

    python3 bench.py            # FOLD: 600 random systems
"""
import random
import sys

BL = 0
FOLD = '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF1RD2LG_2LG0RC0LA_0LA1LG2LG'
INV = '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH'


def parse(spec):
    tab = {}
    rows = spec.split('_')
    for q, row in enumerate(rows):
        n = len(row) // 3
        for a in range(n):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


def enc(n, s):
    if n == 0:
        return list(s)
    h = 2 ** (n - 1)
    a, b = s[:h], s[h:]
    return enc(n - 1, [x ^ y for x, y in zip(a, b)]) + enc(n - 1, b)


def cmds(runs):
    out = []
    for n in runs:
        out += [0] * n + [1]
    return out


def lg(b):
    n = 0
    while 2 ** n < b:
        n += 1
    return n


def register(c):
    e = lg(len(c))
    assert 2 ** e == len(c), 'weight is not a power of two'
    return enc(e, c)


def encode_inv(runs, word):
    """tape (list), head index, start state."""
    reg = register(cmds(runs))
    tape = [BL] + [1 + b for b in reversed(reg)] + [BL] + [2 - b for b in list(word) + [0]]
    return tape, len(reg), 0


def grill_words(runs, word, limit):
    """Words before step 0, 1, ... (stops when empty or at limit)."""
    q, p = list(word), 0
    out = [tuple(q)]
    while q and len(out) <= limit:
        b = q.pop(0)
        if b:
            q += [0] + [1, 0] * runs[p % len(runs)]
        p += 1
        out.append(tuple(q))
    return out


class Run:
    def __init__(self, spec, tape, head, state, lpad=64):
        self.tab = parse(spec)
        self.tape = [BL] * lpad + list(tape)
        self.head = head + lpad
        self.state = state
        self.steps = 0
        self.used = set()
        self.halt_entry = None

    def step(self):
        """One step. Returns False when halted (or on an undefined entry)."""
        if self.head >= len(self.tape):
            self.tape.append(BL)
        if self.head < 0:
            self.tape = [BL] * 64 + self.tape
            self.head += 64
        key = (self.state, self.tape[self.head])
        self.used.add(key)
        e = self.tab[key]
        if e is None:
            self.halt_entry = key
            self.steps += 1
            return False
        self.tape[self.head], self.head, self.state = e[0], self.head + e[1], e[2]
        self.steps += 1
        return True

    def queue_right_of(self, sep):
        """Decoded cells from sep+1 up to the next blank."""
        out, i = [], sep + 1
        while i < len(self.tape) and self.tape[i] != BL:
            out.append(2 - self.tape[i])
            i += 1
        return tuple(out)


def check_inv_layout(spec, runs, word, limit=80, max_steps=3 * 10 ** 6, halt_at=None, encode=encode_inv):
    """Compare at every run boundary. Returns dict with status and used set.

    status: 'agree-halt' (reference empties and machine halts in the run that
    finds the queue [0] only), 'agree-run' (reference still running at limit),
    or a failure string.
    """
    c = cmds(runs)
    ref = grill_words(runs, word, limit)
    ref_halts = len(ref[-1]) == 0
    tape, head, state = encode(runs, word)
    m = Run(spec, tape, head, state)
    k = 0            # commands finished
    j = 0            # runs finished
    used_before_empty = None
    while m.steps < max_steps:
        prev = m.state
        if not m.step():
            # halted
            if ref_halts and j in (len(ref) - 1, len(ref)):
                if halt_at is not None and m.halt_entry != halt_at:
                    return dict(status=f'halt at wrong entry {m.halt_entry}', used=m.used)
                return dict(status='agree-halt', used=m.used, steps=m.steps, runs=j,
                            used_before_empty=used_before_empty)
            return dict(status=f'early halt at run {j} entry {m.halt_entry} (ref has {len(ref) - 1} steps, halts={ref_halts})',
                        used=m.used)
        if m.state == 0 and prev not in (0, 1):
            cmd = c[k % len(c)]
            k += 1
            if cmd == 1:
                j += 1
                sep = m.head + 1
                q = m.queue_right_of(sep) if m.tape[sep] == BL else None
                if j < len(ref):
                    if q is None:
                        return dict(status=f'run {j}: no separator right of the head', used=m.used)
                    if q != ref[j] + (0,):
                        return dict(status=f'run {j}: queue {q} want {ref[j] + (0,)}', used=m.used)
                    if len(ref[j]) == 0 and used_before_empty is None:
                        used_before_empty = set(m.used)
                    if not ref_halts and j == len(ref) - 1:
                        return dict(status='agree-run', used=m.used, steps=m.steps, runs=j)
                elif j == len(ref):
                    # the run that finds only the late 0: the machine may come to rest once
                    # more (INV does, on the new separator) before it halts
                    pass
                else:
                    return dict(status=f'run {j}: machine ran past the empty word, queue {q}', used=m.used,
                                used_before_empty=used_before_empty)
    return dict(status=f'step cap at run {j}', used=m.used)


def random_program(rng, nruns, emax=5):
    while True:
        runs = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(nruns)]
        total = sum(r + 1 for r in runs)
        size = 1
        while size < total:
            size *= 2
        if size <= 2 ** emax:
            runs[rng.randrange(nruns)] += size - total
            return runs


def spaced_word(rng, n):
    w = []
    while len(w) < n:
        w += [1, 0] if rng.random() < 0.4 else [0]
    return w


def any_word(rng, n):
    return [rng.randint(0, 1) for _ in range(n)]


def names(used, states='L0 L1 R0 R1 E0 E1 W A'.split()):
    return sorted(f'({states[q]},{"_01"[a]})' for q, a in used)


def campaign(spec, n=600, seed=7, spaced=None, halt_at=None, encode=encode_inv, limit=80, verbose=True):
    rng = random.Random(seed)
    tally, used, first_fail = {}, set(), None
    nstates = len(spec.split('_'))
    for i in range(n):
        runs = random_program(rng, rng.randint(1, 7))
        ln = rng.choice([0, 0, 1, 2, 3, 4, 5, 6])
        sp = (i % 2 == 0) if spaced is None else spaced
        word = spaced_word(rng, ln) if sp else any_word(rng, ln)
        r = check_inv_layout(spec, runs, word, limit=limit, halt_at=halt_at, encode=encode)
        key = r['status'] if r['status'].startswith('agree') else 'FAIL'
        tally[key] = tally.get(key, 0) + 1
        used |= r['used']
        if key == 'FAIL' and first_fail is None:
            first_fail = (runs, word, r['status'])
    allk = {(q, a) for q in range(nstates) for a in range(3)}
    if verbose:
        print(spec)
        print(' ', tally, '| entries used', len(used), 'of', len(allk), '| unused', names(allk - used))
        if first_fail:
            print('  first failure:', first_fail)
    return tally, used, first_fail


if __name__ == '__main__':
    print('INV (halt expected at (E0,_)):')
    campaign(INV, halt_at=(4, 0))
    print('FOLD (no halt entry: runs past the empty word are failures by this check):')
    campaign(FOLD)
    # FOLD restricted to the runs before the word empties
    rng = random.Random(7)
    ok = bad = 0
    used = set()
    for i in range(600):
        runs = random_program(rng, rng.randint(1, 7))
        ln = rng.choice([0, 0, 1, 2, 3, 4, 5, 6])
        word = spaced_word(rng, ln) if i % 2 == 0 else any_word(rng, ln)
        r = check_inv_layout(FOLD, runs, word)
        if r['status'] == 'agree-run' or 'ran past the empty word' in r['status']:
            ok += 1
            used |= (r.get('used_before_empty') or r['used'])
        else:
            bad += 1
            print('  ', runs, word, r['status'])
    print(f'FOLD up to the empty word: {ok} agree, {bad} fail; entries used before the word empties: {len(used)}')
