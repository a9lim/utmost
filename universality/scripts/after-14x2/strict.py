"""Tables that give one of the four (command, cell) entries to the halt.

Notes: ../../after-14x2.md. Each table is run from its string against the
queue system it is said to run, with the queue compared after every command
(at every turn of the register) and the halt compared by command and entry.

(7, 3), layout of INV and FOLD (../../8x3.md, ../../grill/recut-7x3.md):

    _  reverse(register)  zeros  _  c  rest of the queue  _

columns `_ 0 1`, states L0 L1 R0 R1 E0 E1 W = A..G, command 0 arrives as E0
(the separator stays blank), command 1 as E1 (the separator has become 0).

(3, 7), layout of the (3, 8) (../../3x8.md) without its end mark `W`:

    _  register  garbage  gate  queue

columns `_ 0 1 s t S T`, states L R0 R1 = A B C.

`X37` is the bit queue of the (14, 2) on the same (3, 7) layout, with the gate
of the (4, 5): `s` is the bit 1, `t` the bits 0 1, an open gate `T` one more 1
in front. It is G37 with three entries changed, 21 used and no halt.

`number_form` checks the reading of N1's system as a queue of numbers.

    python3 strict.py           # all tables, about 20 s
"""
import random
import sys

BL = 0

# ---- (7, 3) ----------------------------------------------------------------
REG73 = '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_'
W73 = '_0LA1LG2LG'
FOLD = REG73 + '0LF1RD2LG_2LG0RC0LA' + W73          # Grill Tag, 21 used, no halt
TABLES73 = {
    # name: (string, system, cells written plain?)
    # bit queue with the append writing n on the cell; a bare delete of the
    # other symbol is the halt
    'N1': (REG73 + '0LF2RC2RD_2LG---0LA' + W73, ('norm', 1, 0), True),
    'M1': (REG73 + '0LF2RD2RC_2LG---0LA' + W73, ('norm', 1, 1), True),
    'N0': (REG73 + '0LF1RC1RD_2LG0LA---' + W73, ('norm', 0, 0), True),
    'M0': (REG73 + '0LF1RD1RC_2LG0LA---' + W73, ('norm', 0, 1), True),
    # FOLD with the bounce (command 0 on a closed cell) as the halt
    'SF': (REG73 + '0LF1RD---_2LG0RC0LA' + W73, ('strict',), False),
}

# ---- (3, 7) ----------------------------------------------------------------
# G38 without W: the two appends are (R0,_) and (R1,_). 21 used, no halt.
G37 = '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB5LA4RB_3LA2RC1RB5RC6RC5RA3RC'
# the same with (R0, S), command 0 on a closed gate, as the halt
SG37 = '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---4RB_3LA2RC1RB5RC6RC5RA3RC'
# the bit queue with a gate: G37 with (R0,S), (R0,T), (R1,T) changed. 21 used, no halt.
X37 = '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB3RB4RC_3LA2RC1RB5RC6RC5RA5LA'


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        for a in range(len(row) // 3):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


def enc(n, s):
    if n == 0:
        return list(s)
    h = 2 ** (n - 1)
    a, b = s[:h], s[h:]
    return enc(n - 1, [x ^ y for x, y in zip(a, b)]) + enc(n - 1, b)


def register(c):
    e = len(c).bit_length() - 1
    assert 2 ** e == len(c), 'length is not a power of two'
    return enc(e, list(c))


# ---- the systems, one command at a time ---------------------------------------
class Norm:
    """Bit queue whose append writes `n` on the first cell.

    command 0 (A): first cell b: append 1 if b == single else 0 1; the cell becomes n.
    command 1 (D): first cell n: remove it. First cell not n: halt.
    """

    def __init__(self, n, single, word):
        self.n, self.single, self.q = n, single, list(word)

    def step(self, cmd):
        if not self.q:
            return 'empty'
        if cmd == 0:
            self.q += [1] if self.q[0] == self.single else [0, 1]
            self.q[0] = self.n
        elif self.q[0] != self.n:
            return 'halt'
        else:
            self.q.pop(0)
        return None

    def view(self):
        return tuple(self.q)


class Strict:
    """Grill Tag in the machine's order, with the bounce as the halt.

    command 0: first cell 1: append 1 0. First cell 0: halt.
    command 1: remove the first cell; if it was a 1 append 0.
    """

    def __init__(self, word):
        self.q = list(word)

    def step(self, cmd):
        if not self.q:
            return 'empty'
        if cmd == 0:
            if self.q[0] == 0:
                return 'halt'
            self.q += [1, 0]
        elif self.q.pop(0):
            self.q.append(0)
        return None

    def view(self):
        return tuple(self.q)


class StrictMu:
    """The same on one cell for `1 0`, with the gate of the (3, 8).

    command 0: gate open: append 1. Gate closed: halt.
    command 1: gate open: append 0, close. Gate closed: remove the first
    cell; the gate opens if it was a 1.
    """

    def __init__(self, word):
        self.q, self.open = list(word), False

    def step(self, cmd):
        if cmd == 0:
            if not self.open:
                return 'halt'
            self.q.append(1)
        elif self.open:
            self.q.append(0)
            self.open = False
        elif not self.q:
            return 'empty'
        else:
            self.open = bool(self.q.pop(0))
        return None

    def view(self):
        return (self.open, tuple(self.q))


class Gate:
    """The bit queue in the order of the (4, 5): the delete comes first.

    command 1 (D): remove the first bit; the gate remembers it.
    command 0 (A): append 1 if that bit was 0, else 0 1.
    """

    def __init__(self, bits):
        self.q, self.last = list(bits), 1

    def step(self, cmd):
        if cmd == 0:
            self.q += [0, 1] if self.last else [1]
        elif not self.q:
            return 'empty'
        else:
            self.last = self.q.pop(0)
        return None

    def view(self):
        return (self.last == 0, tuple(self.q))


# ---- running a table ----------------------------------------------------------
def run(spec, tape, head, turn_states, left, view, system, c, limit, cap=4 * 10 ** 6):
    """Compare at every turn. Returns (verdict, entries used)."""
    tab, state, used = parse(spec), 0, set()
    k, end = 0, None          # commands given to the reference
    for _ in range(cap):
        if head >= len(tape):
            tape.append(BL)
        key = (state, tape[head])
        if head == left and state in turn_states:
            if end is not None:
                return f'turn after the reference ended ({end})', used
            if view(tape, left) != system.view():
                return f'command {k}: tape {view(tape, left)} want {system.view()}', used
            if k >= limit:
                return 'agree, running', used
            end = system.step(c[k % len(c)])
            k += 1
            if end == 'empty':
                return 'agree, empty', used      # what the table does next is not the system's business
        if head < left:
            return 'left of the register', used
        used.add(key)
        e = tab[key]
        if e is None:
            return ('agree, halt' if end == 'halt' else f'halt at command {k}, entry {key}, reference {end}'), used
        tape[head], head, state = e[0], head + e[1], e[2]
    return 'cap', used


def view73(plain):
    def f(tape, left):
        i = left + 1
        while tape[i] != BL:
            i += 1
        q, i = [], i + 1
        while i < len(tape) and tape[i] != BL:
            q.append(tape[i] - 1 if plain else 2 - tape[i])
            i += 1
        return tuple(q)
    return f


def view37(tape, left):
    i = left + 1
    while tape[i] not in (5, 6):
        i += 1
    q, j = [], i + 1
    while j < len(tape) and tape[j] != BL:
        assert tape[j] in (3, 4), 'upper case right of the gate at a turn'
        q.append(tape[j] - 3)
        j += 1
    return (tape[i] == 6, tuple(q))


def viewx(tape, left):
    i = left + 1
    while tape[i] not in (5, 6):
        i += 1
    q, j = ([1] if tape[i] == 6 else []), i + 1
    while j < len(tape) and tape[j] != BL:
        assert tape[j] in (3, 4), 'upper case right of the gate at a turn'
        q += [1] if tape[j] == 3 else [0, 1]
        j += 1
    return (tape[i] == 6, tuple(q))


def checkx(c, digits, limit=150):
    reg = register(c)
    left = 4
    tape = [BL] * (left + 1) + [1 + b for b in reg] + [5] + [3 + d for d in digits]
    bits = [b for d in digits for b in ([0, 1] if d else [1])]
    return run(X37, tape, left, (0,), left, viewx, Gate(bits), c, limit)


def number_form(rng, trials=2000):
    """N1 on numbers. A number a is the bits 1 (0 1)^a. Read at run p of the
    runs k (a run k is k appends and a delete), it adds k[p] to the last
    number of the queue, appends the a numbers k[j] + k[j+1] - 1 for
    j = p+1, p+3, ..., and moves the pointer on by 2a + 1; it halts at the
    first such j with k[j] = 0."""
    checked = halts = 0
    for _ in range(trials):
        k = [rng.choice((0, 0, 1, 1, 2, 3)) for _ in range(rng.randint(1, 9))]
        nums = [rng.randint(0, 4) for _ in range(rng.randint(2, 5))]
        p = rng.randrange(len(k))
        for _ in range(30):
            if len(nums) < 2 or len(nums) > 60:
                break
            a = nums[0]
            ref = Norm(1, 0, [b for x in nums for b in [1] + [0, 1] * x])
            end = None
            for r in range(2 * a + 1):
                for cmd in [0] * k[(p + r) % len(k)] + [1]:
                    end = end or ref.step(cmd)
            js = [(p + 1 + 2 * i) % len(k) for i in range(a)]
            if any(k[j] == 0 for j in js):
                assert end == 'halt', (k, nums, p)
                halts += 1
                break
            assert end is None, (k, nums, p)
            nums = nums[1:]
            nums[-1] += k[p % len(k)]
            nums += [k[j] + k[(j + 1) % len(k)] - 1 for j in js]
            want = [b for x in nums for b in [1] + [0, 1] * x]
            assert list(ref.view()) == want, (k, nums, p)
            p = (p + 2 * a + 1) % len(k)
            checked += 1
    return checked, halts


def check73(name, c, word, limit=150):
    spec, sysdef, plain = TABLES73[name]
    system = Norm(sysdef[1], sysdef[2], word) if sysdef[0] == 'norm' else Strict(word)
    reg = register(c)
    left = 4
    tape = [BL] * (left + 1) + [1 + b for b in reversed(reg)] + [BL] + [(1 + b) if plain else (2 - b) for b in word]
    return run(spec, tape, left + len(reg), (0, 1), left, view73(plain), system, c, limit)


def check37(c, word, limit=150):
    reg = register(c)
    left = 4
    tape = [BL] * (left + 1) + [1 + b for b in reg] + [5] + [3 + b for b in word]
    return run(SG37, tape, left, (0,), left, view37, StrictMu(word), c, limit)


def main():
    rng = random.Random(14)
    for name in list(TABLES73) + ['SG37', 'X37']:
        tally, used, bad = {}, set(), 0
        for _ in range(1500):
            e = rng.randint(1, 5)
            c = [int(rng.random() < rng.choice((0.3, 0.5, 0.7))) for _ in range(2 ** e)]
            word = [rng.randint(0, 1) for _ in range(rng.randint(1, 8))]
            if name == 'X37':
                verdict, u = checkx(c, word)
            elif name == 'SG37':
                verdict, u = check37(c, word)
            else:
                verdict, u = check73(name, c, word)
            used |= u
            tally[verdict if verdict.startswith('agree') else 'FAIL'] = tally.get(verdict if verdict.startswith('agree') else 'FAIL', 0) + 1
            if not verdict.startswith('agree') and bad < 3:
                bad += 1
                print('  ', name, c, word, verdict)
        spec = {'SG37': SG37, 'X37': X37}.get(name) or TABLES73[name][0]
        n_entries = sum(len(r) // 3 for r in spec.split('_'))
        print(f'{name}: {spec}')
        print(f'    {dict(sorted(tally.items()))}; entries read {len(used)} of {n_entries}')
    checked, halts = number_form(rng)
    print(f'N1 as a queue of numbers: {checked} numbers read and compared, {halts} halts, all as predicted')


if __name__ == '__main__':
    main()
