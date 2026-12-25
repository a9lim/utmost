#!/usr/bin/env python3
"""A one-way walk behind which the tape is typed: the search for the
certificate, a batch mode and a check against plain simulation.

    trail.py SPEC [--side L|R|both] [--max-types N] [-v]
    trail.py --batch FILE MAXTYPES SECONDS     one line a machine: the types and
                                               the kinds of walk over blanks, per side
    trail.py --validate FILE K STEPS LIMIT     FILE as --batch prints it

Pick a side, the *trail* side; the other is the *unread* side. A machine is
followed as a walk over the unread side, one cell at a time: on the cell at
the front it halts, or goes round for ever, or moves on to the next unread
cell, and then the cell joins the trail; or it moves back onto the trail,
which is a *visit*, and comes back from it or does not. The certificate is a
typing of the trails the walk makes: finitely many types, the type of a
trail with one more cell (`step`), and for a type and a state what a visit
does (`ans`): halts, never ends, runs out of the far end of the trail, or
comes back in a state and leaves a trail of a type. Two words have a type to
begin with, both empty: the trail with blanks beyond it (`blank`), and the
trail with cells beyond it of which nothing is known (`wall`); a visit to the
second runs out at once.

The check (`attempt`) is the first check of `lean/Utmost/Typed.lean`: for a
type `t`, a cell `c` and a state `q`, the run on `c` in `q` with a trail of
type `t` behind, visits answered by the table, ends as the table says a
visit in `q` to a trail of type `step t c` ends. What is new is that it is
asked only of the pairs (state, type) the walk can be in, starting from
every state over both empty words. Given the table, the machine is a finite
automaton over the unread side; over the blanks beyond it the walk halts, or
a visit never ends, or the head runs out of the trail, or the pairs come
round. A head that runs out of the trail is on the first cell of which
nothing was known, with one cell fewer of them: the induction.

Nothing here is proved. `--validate` compares what the walk says with a run
of the machine, from every state, on every tape of K + 1 cells with the
trail side blank and with each of the 16 words of four cells on it.

The trail side is the right side inside this file; for the left the machine
is mirrored.
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tm import parse

BLANK, WALL = 0, 1


def mirror(T):
    return {k: (None if a is None else (a[0], -a[1], a[2])) for k, a in T.items()}


class Fail(Exception):
    pass


class Refine(Exception):
    def __init__(self, e):
        self.e = e


def norm(tape, base):
    tape = list(tape)
    if base == BLANK:
        while tape and tape[-1] == 0:
            tape.pop()
    return tuple(tape)


def visit(T, q, w, base, cap):
    """Head on the first cell of w in state q. ('H',), ('N',), ('E',) or ('R', r, w')."""
    tape = list(w)
    pos = 0
    for _ in range(cap):
        if pos == len(tape):
            if base == WALL:
                return ('E',)
            tape.append(0)
        a = T[(q, tape[pos])]
        if a is None:
            return ('H',)
        tape[pos] = a[0]
        pos += a[1]
        q = a[2]
        if pos < 0:
            return ('R', q, norm(tape, base))
    return ('N',)


class Search:
    def __init__(self, T, m, max_types=120, cap=6000, max_exp=400):
        self.T, self.m, self.max_types, self.cap, self.max_exp = T, m, max_types, cap, max_exp
        self.ents = sorted({a[2] for a in T.values() if a is not None and a[1] == 1})
        self.E = []          # experiments: tuples of ('v', q) / ('p', c)
        self.vis = {}
        self.reset()

    def reset(self):
        self.types = {}
        self.reps = []
        self.ans = {}
        self.step = {}
        self.obs_memo = {}
        self.cls_memo = {}

    def v(self, q, w, base):
        key = (q, w, base)
        if key not in self.vis:
            self.vis[key] = visit(self.T, q, w, base, self.cap + 200 * len(w))
        return self.vis[key]

    def obs(self, base, w, e):
        out = []
        for tok in e:
            if tok[0] == 'p':
                w = norm((tok[1],) + w, base)
            else:
                r = self.v(tok[1], w, base)
                if r[0] != 'R':
                    out.append(r[0])
                    break
                out.append(r[1])
                w = r[2]
        return tuple(out)

    def cls(self, base, w):
        key = (base, w)
        if key in self.cls_memo:
            return self.cls_memo[key]
        s = (base,) + tuple(self.obs(base, w, e) for e in self.E)
        if s not in self.types:
            if len(self.reps) >= self.max_types:
                raise Fail('more than %d types' % self.max_types)
            self.types[s] = len(self.reps)
            self.reps.append((base, w))
        self.cls_memo[key] = self.types[s]
        return self.types[s]

    def split(self, base, w1, w2, prefix):
        """An experiment that tells w1 from w2, after `prefix`; they are known to differ in class."""
        for e in self.E:
            if self.obs(base, w1, e) != self.obs(base, w2, e):
                return prefix + e
        raise AssertionError('same class')

    def answer(self, t, q):
        if (t, q) not in self.ans:
            base, w = self.reps[t]
            r = self.v(q, w, base)
            self.ans[(t, q)] = ('R', r[1], self.cls(base, r[2])) if r[0] == 'R' else r
        return self.ans[(t, q)]

    def stepf(self, t, c):
        if (t, c) not in self.step:
            base, w = self.reps[t]
            self.step[(t, c)] = self.cls(base, norm((c,) + w, base))
        return self.step[(t, c)]

    def comp(self, c, s, t, word=None):
        """The run of the table on a cell that holds c, in state s, the rest of
        type t. With `word`, a word of type t, the run on the cell with that
        word as the rest is followed alongside, and the first place where the
        table and the word part raises `Refine`."""
        seen = set()
        base = self.reps[t][0]
        while True:
            if (c, s, t) in seen:
                return ('N',), None
            seen.add((c, s, t))
            a = self.T[(s, c)]
            if a is None:
                return ('H',), None
            w, d, r = a
            if d < 0:
                t2 = self.stepf(t, w)
                if word is not None:
                    full = norm((w,) + word, base)
                    if self.cls(base, full) != t2:
                        rep = norm((w,) + self.reps[t][1], base)
                        raise Refine(self.split(base, full, rep, (('p', w),)))
                    return ('R', r, t2), full
                return ('R', r, t2), None
            x = self.answer(t, r)
            if word is not None:
                y = self.v(r, word, base)
                kind_x = x[0] if x[0] != 'R' else x[1]
                kind_y = y[0] if y[0] != 'R' else y[1]
                if kind_x != kind_y:
                    raise Refine((('v', r),))
                if y[0] == 'R':
                    if self.cls(base, y[2]) != x[2]:
                        rw = self.v(r, self.reps[t][1], base)[2]
                        raise Refine(self.split(base, y[2], rw, (('v', r),)))
                    word = y[2]
            if x[0] != 'R':
                return x, None
            c, s, t = w, x[1], x[2]

    def attempt(self):
        t0 = self.cls(BLANK, ())
        t1 = self.cls(WALL, ())
        assert (t0, t1) == (0, 1), (t0, t1)
        # the blank word is the blank word however it is spelt
        if self.stepf(0, 0) != 0:
            raise Fail('a blank before the blank word has another type')
        good = set()
        todo = [(q, t) for q in range(self.m) for t in (0, 1)]
        checked = set()
        while True:
            progress = False
            # the pairs (state, type) the walk can be in, from every state over both bases
            while todo:
                q, t = todo.pop()
                if (q, t) in good:
                    continue
                good.add((q, t))
                progress = True
                for x in (0, 1):
                    r, _ = self.comp(x, q, t)
                    if r[0] == 'R':
                        todo.append((r[1], r[2]))
            # check 1: every answer the table has given is what the run on one
            # more cell gives, with the rest of the word replaced by its type
            for (t0_, c), t in list(self.step.items()):
                for q in self.ents:
                    if (t, q) in self.ans and (t0_, c, q) not in checked:
                        checked.add((t0_, c, q))
                        progress = True
                        base, rest = self.reps[t0_]
                        r, full = self.comp(c, q, t0_, word=rest)
                        want = self.ans[(t, q)]
                        if r != want:
                            w1 = self.reps[t][1]
                            w2 = norm((c,) + rest, base)
                            k1 = want[0] if want[0] != 'R' else want[1]
                            k2 = r[0] if r[0] != 'R' else r[1]
                            if k1 != k2:
                                raise Refine((('v', q),))
                            a1 = self.v(q, w1, base)[2]
                            a2 = self.v(q, w2, base)[2]
                            raise Refine(self.split(base, a1, a2, (('v', q),)))
            if not progress:
                break
        self.good = good
        self.blank_walk()
        return self

    def pays_visit(self, s, t):
        """Whether the run on a blank cell in state s, the rest of type t, moves
        onto the typed side before it moves on."""
        a = self.T[(s, 0)]
        return a is not None and a[1] > 0

    def blank_walk(self):
        """What the walk over blank cells does from every pair: the kinds are
        H (halts), N (a visit never ends), E (the head reaches the cells beyond
        the wall), escape (a cycle of pairs that pay no visit) and bounce (a
        cycle of pairs some of which do)."""
        kinds = set()
        for (q, t) in self.good:
            seen = []
            cur = (q, t)
            while cur not in seen:
                seen.append(cur)
                r, _ = self.comp(0, cur[0], cur[1])
                if r[0] != 'R':
                    kinds.add(r[0])
                    cur = None
                    break
                cur = (r[1], r[2])
            if cur is not None:
                cyc = seen[seen.index(cur):]
                kinds.add('bounce' if any(self.pays_visit(a, b) for a, b in cyc) else 'escape')
        self.kinds = kinds

    def run(self):
        while True:
            self.reset()
            try:
                return self.attempt()
            except Refine as r:
                if r.e in self.E:
                    raise Fail('experiment repeated: %s' % (r.e,))
                self.E.append(r.e)
                if len(self.E) > self.max_exp:
                    raise Fail('more than %d experiments' % self.max_exp)

    def used_types(self):
        ts = {0, 1}
        for (t, q), a in self.ans.items():
            ts.add(t)
            if a[0] == 'R':
                ts.add(a[2])
        for (t, c), t2 in self.step.items():
            ts.add(t)
            ts.add(t2)
        for (q, t) in self.good:
            ts.add(t)
        return sorted(ts)

    def describe(self):
        ts = self.used_types()
        lines = ['types %d, good pairs %d, answers %d, steps %d, experiments %d' % (
            len(ts), len(self.good), len(self.ans), len(self.step), len(self.E))]
        for t in ts:
            base, w = self.reps[t]
            a = ' '.join('%c:%s' % (65 + q, fmt_ans(self.ans[(t, q)])) for q in range(self.m) if (t, q) in self.ans)
            s = ' '.join('%d>%s' % (c, self.step.get((t, c), '-')) for c in (0, 1))
            g = ''.join(chr(65 + q) for q in range(self.m) if (q, t) in self.good)
            lines.append('  t%-3d %s %-12s step %-10s good %-4s ans %s' % (
                t, 'wall ' if base == WALL else 'blank', ''.join(map(str, w)) or '-', s, g, a))
        return '\n'.join(lines)


def fmt_ans(a):
    if a[0] == 'R':
        return '%c,t%d' % (65 + a[1], a[2])
    return {'H': 'halt', 'N': 'never', 'E': 'esc'}[a[0]]


def find(spec, side, max_types=120, verbose=False):
    T = parse(spec)
    m = len(spec.split('_'))
    if side == 'L':
        T = mirror(T)
    s = Search(T, m, max_types)
    try:
        return s.run(), None
    except Fail as e:
        return None, '%s (after %d experiments)' % (e, len(s.E))


def batch(path, max_types, secs):
    import signal
    class TO(Exception):
        pass
    def h(*a):
        raise TO()
    signal.signal(signal.SIGALRM, h)
    for line in open(path):
        spec = line.split()[0]
        out = []
        for sd in ('L', 'R'):
            signal.setitimer(signal.ITIMER_REAL, secs)
            try:
                sr, why = find(spec, sd, max_types)
                if sr is None:
                    out.append('-')
                else:
                    out.append('%d:%s' % (len(sr.used_types()), '+'.join(sorted(sr.kinds))))
            except TO:
                out.append('timeout')
            except RecursionError:
                out.append('deep')
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
        print(spec, out[0], out[1], sep='\t', flush=True)


def simulate(Tm, q, tape, pos, cap):
    for _ in range(cap):
        a = Tm.get((q, tape.get(pos, 0)))
        if a is None:
            return True
        tape[pos] = a[0]
        pos += a[1]
        q = a[2]
    return False


def predict(s, q, cells, t):
    """Whether the walk halts: `cells[0]` under the head, the rest the unread
    side, nearest first, from the empty trail of type `t` (0 blank, 1 wall).
    None if the head runs out of the trail."""
    for i in range(len(cells) + 4 * len(s.reps) * s.m + 8):
        x = cells[i] if i < len(cells) else 0
        r, _ = s.comp(x, q, t)
        if r[0] == 'H':
            return True
        if r[0] == 'E':
            return None
        if r[0] != 'R':
            return False
        q, t = r[1], r[2]
    return False


def validate(path, K, cap, limit, G=4):
    nm = ns = nh = bad = fails = wall = esc = 0
    for line in open(path):
        f = line.rstrip('\n').split('\t')
        side = 'L' if ':' in f[1] else ('R' if ':' in f[2] else None)
        if side is None:
            continue
        if nm >= limit:
            break
        s, why = find(f[0], side, 120)
        Tm = parse(f[0])
        if side == 'L':
            Tm = mirror(Tm)
        nm += 1
        mbad = 0
        for q in range(s.m):
            for cells in itertools.product((0, 1), repeat=K + 1):
                ns += 1
                tape = {-i: c for i, c in enumerate(cells) if c}
                truth = simulate(Tm, q, dict(tape), 0, cap)
                nh += truth
                try:
                    if predict(s, q, cells, 0) != truth:
                        mbad += 1
                    pw = predict(s, q, cells, 1)
                except (Fail, Refine):
                    fails += 1
                    continue
                if pw is None:
                    esc += 1
                    continue
                for g in itertools.product((0, 1), repeat=G):
                    tg = dict(tape)
                    for i, c in enumerate(g):
                        if c:
                            tg[i + 1] = 1
                    wall += 1
                    if simulate(Tm, q, tg, 0, cap) != pw:
                        mbad += 1
        if mbad:
            print('MISMATCH', f[0], side, mbad)
        bad += mbad
    print('machines', nm, 'starts', ns, 'halting', nh, 'mismatches', bad,
          'walks outside the table', fails, 'starts with cells beyond compared', wall,
          'starts that reach them', esc)


def main():
    if sys.argv[1] == '--validate':
        validate(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
        return
    if sys.argv[1] == '--batch':
        batch(sys.argv[2], int(sys.argv[3]), float(sys.argv[4]))
        return
    spec = sys.argv[1]
    side = 'both'
    max_types = 120
    verbose = '-v' in sys.argv
    if '--side' in sys.argv:
        side = sys.argv[sys.argv.index('--side') + 1]
    if '--max-types' in sys.argv:
        max_types = int(sys.argv[sys.argv.index('--max-types') + 1])
    for sd in (('L', 'R') if side == 'both' else (side,)):
        s, why = find(spec, sd, max_types, verbose)
        if s is None:
            print(spec, 'P=' + sd, 'no typing:', why)
        else:
            print(spec, 'P=' + sd, s.describe().split('\n')[0])
            if verbose:
                print(s.describe())


if __name__ == '__main__':
    main()
