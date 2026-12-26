#!/usr/bin/env python3
"""Test of the translation from 2-tag systems to Genera Tag with productions
of length two, before and beside the Lean proof in
lean/Utmost/TagToGenera.lean.  The definitions follow the Lean ones index for
index: `depth`, `width`, `size`, `vnode`, `system`, `word`.

Three checks.

1. Random 2-tag systems (halting symbols, empty productions, runs that go
   short).  The raw Genera Tag system is run generation by generation and
   compared with the tag run: the layers of the proof (generation `D n + j`
   is level `j` of the `n`-th word of leaves; `tags` of that word dropped by
   the position is the tag word at the start of the pass), halting in both
   directions, `Normal.single` whenever the tag run is in `Class`, and the
   second undefined behaviour of the esolangs page (no halt symbol in a
   generation from the part of the word before the halt symbol).
2. The Cocke-Minsky tag system of a few small machines (port of
   `CockeMinsky.out`): `NeverShort`, at most one `H` at the even indices of
   every word on the run, and the leader invariant used in the Lean proof.
3. The same Cocke-Minsky systems through the translation, with the Genera
   word run-length compressed in its `eps` (exact: a run of `n` `eps` becomes
   `2n` and leaves the position alone).

    python3 test_translation.py            # about ten seconds
"""
import random
import sys

# ---------------------------------------------------------------- 2-tag


def tag_halted(prod, w):
    return len(w) < 2 or prod[w[0]] is None


def tag_step(prod, w):
    if tag_halted(prod, w):
        return w
    return w[2:] + prod[w[0]]


def evens(w):
    return w[0::2]


# ---------------------------------------------------------------- translation


def log2_floor(n):  # Nat.log2, with log2 0 = 0
    return n.bit_length() - 1 if n > 0 else 0


def depth_lean(prod):
    """`depth`: the least D >= 2 with 2^D >= the largest number of leaves.
    The leaves of a halting symbol are the single halt leaf."""
    max_len = max([1 if p is None else len(p) for p in prod], default=0)
    return max(2, log2_floor(max(max_len - 1, 0)) + 1)


class Translation:
    def __init__(self, prod):
        self.prod = prod
        self.k = k = len(prod)
        self.D = depth_lean(prod)
        self.N = N = 2 ** self.D
        assert all((1 if p is None else len(p)) <= N for p in prod)
        self.size = k + N * k + 2
        self.eps = k + N * k
        self.halt = k + N * k + 1

    def leaf(self, a, i):
        """enc (leafAt a i)"""
        p = self.prod[a]
        if p is None:
            return self.halt if i == 0 else self.eps
        return p[i] if i < len(p) else self.eps

    def node(self, a, h):
        return self.k + self.N * a + h if h < self.N else self.eps

    def vnode(self, a, h):
        return self.node(a, h) if h < self.N else self.leaf(a, h - self.N)

    def odd(self, y):
        return y < self.k

    def production(self, y, p):
        k, N = self.k, self.N
        if y < k:
            if p:
                return (self.eps, self.eps)
            return (self.vnode(y, 2), self.vnode(y, 3))
        if y < k + N * k:
            a, h = (y - k) // N, (y - k) % N
            return (self.vnode(a, 2 * h), self.vnode(a, 2 * h + 1))
        return (self.eps, self.eps)

    def kind(self, y):
        if y < self.k:
            return "tag"
        if y < self.k + self.N * self.k:
            return "node"
        return "eps" if y == self.eps else "halt"

    def gen(self, word, p):
        out = []
        for y in word:
            a, b = self.production(y, p)
            out.append(a)
            out.append(b)
            p ^= self.odd(y)
        return out, p


# ---------------------------------------------------------------- check 1


def random_system(rng):
    k = rng.randint(1, 6)
    max_len = rng.choice([1, 2, 2, 3, 4, 4, 5, 8, 9])
    prod = []
    for _ in range(k):
        if rng.random() < 0.2:
            prod.append(None)
        else:
            n = rng.randint(0, max_len)
            prod.append([rng.randrange(k) for _ in range(n)])
    w = [rng.randrange(k) for _ in range(rng.randint(0, 6))]
    return prod, w


def check_random(seed, count, cap=20_000, tag_steps=100):
    rng = random.Random(seed)
    stats = dict(halt=0, running=0, short=0, in_class=0, normal_checked=0,
                 genera_halts=0, layers=0, capped=0, prefix=0, depths={})
    for _ in range(count):
        prod, w = random_system(rng)
        T = Translation(prod)
        stats["depths"][T.D] = stats["depths"].get(T.D, 0) + 1

        # the tag run, and Class along it
        run = [w]
        for _ in range(tag_steps):
            run.append(tag_step(prod, run[-1]))
        halted_at = next((i for i, u in enumerate(run) if tag_halted(prod, u)), None)
        never_short = all(len(u) >= 2 for u in run)
        one_halt = all(sum(prod[a] is None for a in evens(u)) <= 1 for u in run)
        in_class = never_short and one_halt  # on the prefix run
        tag_halts = halted_at is not None
        if tag_halts:
            stats["short" if len(run[halted_at]) < 2 else "halt"] += 1
        else:
            stats["running"] += 1
        stats["in_class"] += in_class

        # the Genera run, raw
        word, pos = list(w), False  # `word S w`: tag symbol a is index a
        assert T.halt not in word
        g = 0
        first_halt = None
        tag_index = 0  # index into `run` of the tag word at the last pass boundary
        consistent = True  # the relation to the tag run still holds
        while len(word) <= cap and g <= 80:  # an empty word stays empty
            # layers
            kinds = {T.kind(y) for y in word}
            if g % T.D == 0:
                assert kinds <= {"tag", "eps", "halt"}, (prod, w, g, kinds)
                if "halt" not in kinds and consistent:
                    tags = [y for y in word if y < T.k]
                    u = tags[int(pos):]
                    # the tag word at the start of this pass
                    # the relation is claimed only while the tag run has not
                    # gone short (`NeverShort`): a pass over an odd word needs
                    # a symbol for its last step to eat
                    if tag_index < len(run) and all(len(x) >= 2 for x in run[:tag_index + 1]):
                        assert run[tag_index] == u, (prod, w, g, u, run[tag_index])
                        stats["layers"] += 1
                        # one pass: (|u| + 1) // 2 steps, if no halting symbol is read
                        if any(prod[a] is None for a in evens(u)):
                            consistent = False
                        else:
                            tag_index += (len(u) + 1) // 2
                    else:
                        consistent = False
            else:
                assert kinds <= {"node", "eps"}, (prod, w, g, kinds)
            if T.halt in word:
                first_halt = (g, word.count(T.halt))
                # the second undefined behaviour of the esolangs page: a
                # generation from the part before the halt symbol, at either
                # position, has no halt symbol (`halt_not_mem_gen_prefix`)
                pre = word[:word.index(T.halt)]
                for p0 in (False, True):
                    assert T.halt not in T.gen(pre, p0)[0], (prod, w, g)
                stats["prefix"] += 1
                break
            word, pos = T.gen(word, pos)
            g += 1
        else:
            stats["capped"] += 1

        if first_halt is not None:
            stats["genera_halts"] += 1
            # Genera halts -> tag halts (true for every system and word)
            assert tag_halts, (prod, w, first_halt)
            assert first_halt[0] % T.D == 0 and first_halt[0] > 0
            if in_class:
                assert first_halt[1] == 1, (prod, w, first_halt)
                stats["normal_checked"] += 1
        else:
            # not seen to halt before the cap: if the tag run is in the class
            # and halts, the Genera run must have been cut by the cap
            if in_class and tag_halts:
                assert len(word) > cap, (prod, w)
    return stats


# ---------------------------------------------------------------- check 2
# Port of CockeMinsky.out.  A machine is a dict (q, s) -> None | (w, d, q').

ROLES = ["A", "al", "B", "be", "C", "c", "S", "s", "D1", "D0", "d1", "d0",
         "T1", "T0", "t1", "t0", "z", "y", "E1", "E0", "e1", "e0"]
H, X = ("H",), ("x",)


def sym_a(M, q, s):
    return H if M[(q, s)] is None else ("A", q, s)


def cm_out(M, a):
    if a == H:
        return None
    if a == X:
        return [X]
    r, q, s = a
    t = M[(q, s)]
    if t is None:
        return [X]
    w, d, q2 = t
    m = lambda role: (role, q, s)
    if d == "R":
        table = {
            "A": [m("C"), X] + [m("c"), X] * w,
            "al": [m("c"), X, m("c"), X],
            "B": [m("S")], "be": [m("s")],
            "C": [m("D1"), m("D0")], "c": [m("d1"), m("d0")],
            "S": [m("T1"), m("T0")], "s": [m("t1"), m("t0")],
            "D1": [sym_a(M, q2, 1), X], "d1": [("al", q2, 1), X],
            "T1": [("B", q2, 1), X], "t1": [("be", q2, 1), X],
            "D0": [X, sym_a(M, q2, 0), X], "d0": [("al", q2, 0), X],
            "T0": [("B", q2, 0), X], "t0": [("be", q2, 0), X],
        }
    else:
        table = {
            "A": [m("S")], "al": [m("s")],
            "B": [m("C"), m("z")] + [m("c"), m("y")] * w,
            "be": [m("c"), m("y"), m("c"), m("y")],
            "S": [m("T1"), m("T0")], "s": [m("t1"), m("t0")],
            "C": [m("D1"), m("D0")], "c": [m("d1"), m("d0")],
            "z": [m("E1"), m("E0")], "y": [m("e1"), m("e0")],
            "T1": [sym_a(M, q2, 1), X], "t1": [("al", q2, 1), X],
            "D1": [("B", q2, 1), X], "d1": [("be", q2, 1), X],
            "T0": [X, sym_a(M, q2, 0), X], "t0": [("al", q2, 0), X],
            "E0": [("B", q2, 0), X], "e0": [("be", q2, 0), X],
        }
    return table.get(r, [X])


def cm_word(M, q, s, L, R):
    return [sym_a(M, q, s), X] + [("al", q, s), X] * L + [("B", q, s), X] + [("be", q, s), X] * R


def lead(M, a):
    if a == H:
        return True
    if a == X:
        return False
    r, q, s = a
    t = M[(q, s)]
    if r == "A":
        return True
    if r in ("C", "D1", "D0"):
        return t is not None and t[1] == "R"
    if r in ("S", "T1", "T0"):
        return t is not None and t[1] == "L"
    return False


def cm_alphabet(m):
    syms = [X] + [(r, q, s) for q in range(m) for s in range(2) for r in ROLES] + [H]
    return syms  # Sym.toFin order: x, then 1 + (2q + s) 22 + r, then H last


def parse_tm(text):
    """Standard format, binary: '1RB1LB_1LA---'."""
    M = {}
    for q, row in enumerate(text.split("_")):
        for s in range(2):
            cell = row[3 * s:3 * s + 3]
            if cell[2] in "-Z":
                M[(q, s)] = None
            else:
                M[(q, s)] = (int(cell[0]), cell[1], ord(cell[2]) - ord("A"))
    return M, len(text.split("_"))


def random_tm(rng, m):
    M = {}
    for q in range(m):
        for s in range(2):
            if rng.random() < 0.15:
                M[(q, s)] = None
            else:
                M[(q, s)] = (rng.randrange(2), rng.choice("LR"), rng.randrange(m))
    return M


def check_productions(M, m):
    """The two facts about productions that the leader invariant rests on."""
    for a in cm_alphabet(m):
        p = cm_out(M, a)
        if p is None:
            continue
        if not lead(M, a):
            assert not any(lead(M, b) for b in p), (a, p)
        assert sum(lead(M, b) for b in p[0::2]) <= 1, (a, p)
        assert sum(lead(M, b) for b in p[1::2]) <= 1, (a, p)


def check_cm_run(M, m, q, s, L, R, steps):
    check_productions(M, m)
    w = cm_word(M, q, s, L, R)
    words = 0
    for _ in range(steps):
        assert len(w) >= 2
        assert sum(a == H for a in w[0::2]) <= 1
        assert sum(lead(M, a) for a in w[0::2]) <= 1, w
        words += 1
        if w[0] == H:
            return words, True
        w = w[2:] + cm_out(M, w[0])
    return words, False


# ---------------------------------------------------------------- check 3


def cm_tag_system(M, m):
    syms = cm_alphabet(m)
    index = {a: i for i, a in enumerate(syms)}
    prod = []
    for a in syms:
        p = cm_out(M, a)
        prod.append(None if p is None else [index[b] for b in p])
    return prod, index


def gen_rle(T, word, p):
    """One generation on a word whose `eps` are run-length compressed:
    items are ('e', n) or a symbol index."""
    out = []

    def push_eps(n):
        if out and isinstance(out[-1], tuple):
            out[-1] = ("e", out[-1][1] + n)
        else:
            out.append(("e", n))

    for y in word:
        if isinstance(y, tuple):
            push_eps(2 * y[1])
            continue
        for z in T.production(y, p):
            if z == T.eps:
                push_eps(1)
            else:
                out.append(z)
        p ^= T.odd(y)
    return out, p


def check_cm_genera(M, m, q, s, L, R, max_gens):
    prod, index = cm_tag_system(M, m)
    T = Translation(prod)
    w = [index[a] for a in cm_word(M, q, s, L, R)]
    # the tag run
    u, tag_halts = list(w), False
    for _ in range(2000):
        if tag_halted(prod, u):
            tag_halts = True
            break
        u = tag_step(prod, u)
    word, pos = list(w), False
    for g in range(max_gens + 1):
        halts = sum(1 for y in word if y == T.halt)
        if halts:
            assert halts == 1 and g % T.D == 0
            assert tag_halts
            return T, g, True
        word, pos = gen_rle(T, word, pos)
    assert not tag_halts, "tag halts but no halt symbol in %d generations" % max_gens
    return T, max_gens, False


# ---------------------------------------------------------------- main


def main():
    s = check_random(seed=1, count=1500)
    print("check 1: 1500 random tag systems")
    print("  tag run (100 steps): %d halt on a halting symbol, %d go short, %d still running"
          % (s["halt"], s["short"], s["running"]))
    print("  in Class on the prefix: %d; depths %s" % (s["in_class"], dict(sorted(s["depths"].items()))))
    print("  Genera halt symbol seen: %d (each time the tag run halts); "
          "exactly one, for the %d in Class" % (s["genera_halts"], s["normal_checked"]))
    print("  pass boundaries matched against the tag run: %d; runs cut by the length cap: %d"
          % (s["layers"], s["capped"]))
    print("  no halt symbol in a generation from the part before the halt symbol: %d of %d"
          % (s["prefix"], s["genera_halts"]))

    rng = random.Random(2)
    machines = [("bb2 1RB1LB_1LA---", *parse_tm("1RB1LB_1LA---")),
                ("bb3 1RB---_1LB0RC_1LC1LA", *parse_tm("1RB---_1LB0RC_1LC1LA")),
                ("bb4 1RB1LB_1LA0LC_---1LD_1RD0RA", *parse_tm("1RB1LB_1LA0LC_---1LD_1RD0RA"))]
    for i in range(40):
        m = rng.randint(1, 4)
        machines.append(("random %d" % i, random_tm(rng, m), m))
    total_words, halted = 0, 0
    for name, M, m in machines:
        for q, sc, L, R in [(0, 0, 0, 0), (m - 1, 1, 5, 2), (0, 1, 3, 6)]:
            n, h = check_cm_run(M, m, q, sc, L, R, steps=3000)
            total_words += n
            halted += h
    print("check 2: %d Cocke-Minsky systems, 3 start words each: %d words on the runs, "
          "all of length >= 2 with at most one H and one leader at even indices; %d runs halt"
          % (len(machines), total_words, halted))

    print("check 3: Cocke-Minsky systems through the translation (eps run-length compressed)")
    for i, (name, M, m) in enumerate(machines[:2] + machines[3:15]):
        # the tag word is unary in the tape, so a run that does not halt
        # is followed for a few machine steps only
        T, g, h = check_cm_genera(M, m, 0, 0, 0, 0, max_gens=130 if i < 2 else 48)
        print("  %-28s k=%d D=%d size=%d: %s" % (
            name, T.k, T.D, T.size,
            "one halt symbol at generation %d" % g if h else "no halt symbol in %d generations, tag run does not halt in 2000 steps" % g))


if __name__ == "__main__":
    main()
