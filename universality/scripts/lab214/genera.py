"""Genera Tag (modulus 2, every production of length two) compiled to Grill
Tag by the numbers of https://esolangs.org/wiki/Grill_Tag, "Computational
class", against a Genera Tag reference.

The compiler is written from the wiki's list of runs, not from the author's
Perl. The wiki's prose for Encoding E says its second variable grill has
`a - 2` ones; its own width sum and its run list say `a - 4`, and `a - 4` is
what is used here. See ../../2x14.md, section 5.

    python3 genera.py [trials]
"""
import random
import sys
from collections import deque


def grill(k):
    return [0] + [1, 0] * k


class Genera:
    """Symbols 0..n-1; `halt` is one of them. prod[y][pos] is a pair."""

    def __init__(self, width, prod, halt):
        self.width, self.prod, self.halt = width, prod, halt
        self.n = len(width)

    def generation(self, word, pos):
        out = []
        for y in word:
            out += self.prod[y][pos]
            pos = (pos + self.width[y]) % 2
        return out, pos

    # ---- the three encodings -------------------------------------------
    def a(self):
        return 28 * (self.n + 1)

    def enc_e(self, y):
        a = self.a()
        bits = [0] * (14 * y + 7) + grill(a - 3) + grill(7) + grill(a - 4) + [0] * (3 * a - 14 * y - 10)
        if self.width[y] == 0:
            bits += [0] * (7 * a)
        return bits

    def adjust(self, y):
        a = self.a()
        if y == self.halt:
            return 3 * a // 2
        return 7 * a if self.width[y] == 0 else 0

    def enc_l(self, y):
        a = self.a()
        return [0] * (a - 3) + grill(14 * y + 7) + grill(3) + grill(3 * a - 14 * y - 10 + self.adjust(y))

    def enc_r(self, y):
        a = self.a()
        return [0] + grill(14 * y + 7) + grill(3) + grill(3 * a - 14 * y - 10 + self.adjust(y)) + [0] * (a - 4)

    def runs(self):
        a = self.a()
        runs = [0] * (14 * a)
        for pos in (0, 1):
            base = pos * 7 * a
            for y in range(self.n):
                for off in (28 * y + 17, 28 * y + a + 13):
                    runs[base + off] = a - 3
                    runs[base + off + 2] = 7
                    runs[base + off + 4] = a - 4
                y0, y1 = self.prod[y][pos]
                off = base + 14 * y + 2 * a + 3
                runs[off] = 14 * y0 + 7
                runs[off + 2] = 3
                runs[off + 4] = 3 * a - 14 * y0 - 10 + self.adjust(y0)
                runs[off + 6] = 0
                runs[off + 8] = 14 * y1 + 7
                runs[off + 10] = 3
                runs[off + 12] = 3 * a - 14 * y1 - 10 + self.adjust(y1)
        assert all(r == 0 for r in runs[0::2])
        return runs


def check(g, word, generations, budget):
    """Run both. Returns ('halt', gen) or ('run', gens compared), or None if
    the system leaves the defined cases (more than one halt symbol)."""
    runs = g.runs()
    queue = deque(b for y in word for b in g.enc_e(y))
    ptr = 0
    pos = 0
    spent = 0

    def consume(count):
        nonlocal ptr, spent
        for _ in range(count):
            if not queue:
                return False
            if queue.popleft():
                queue.extend(grill(runs[ptr]))
            ptr = (ptr + 1) % len(runs)
            spent += 1
        return True

    for gen in range(generations):
        nxt, pos = g.generation(word, pos)
        halts = nxt.count(g.halt)
        if halts > 1:
            return None
        # E generation -> L/R generation
        assert consume(len(queue))
        expect = [b for i, y in enumerate(nxt) for b in (g.enc_l(y) if i % 2 == 0 else g.enc_r(y))]
        assert list(queue) == expect, ('L/R word differs', gen)
        if halts == 1:
            # the word must now drain
            while queue:
                consume(len(queue))
                assert spent < budget, 'no drain after the halt symbol'
            return ('halt', gen)
        assert consume(len(queue))
        expect = [b for y in nxt for b in g.enc_e(y)]
        assert list(queue) == expect, ('E word differs', gen)
        assert ptr == pos * 7 * g.a(), 'pointer is not the position'
        word = nxt
        if spent > budget:
            return ('run', gen + 1)
    return ('run', generations)


if __name__ == '__main__':
    rng = random.Random(214)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    tally = {'halt': 0, 'run': 0, None: 0}
    gens = 0
    for _ in range(trials):
        n = rng.randint(2, 5)
        halt = rng.randrange(n)
        width = [rng.randint(0, 1) for _ in range(n)]
        # the halt symbol is rare, so that most runs reach it once or never
        pool = [y for y in range(n) if y != halt] * 6 + [halt]
        prod = [[(rng.choice(pool), rng.choice(pool)) for _ in (0, 1)] for _ in range(n)]
        g = Genera(width, prod, halt)
        word = [rng.choice([y for y in range(n) if y != halt]) for _ in range(rng.randint(1, 3))]
        r = check(g, word, 5, 1_500_000)
        tally[r and r[0]] += 1
        if r and r[0] == 'run':
            gens += r[1]
    print(f'{trials} random systems: {tally["halt"]} reach one halt symbol and the Grill Tag '
          f'word drains; {tally["run"]} do not within the budget and the Grill Tag word is '
          f'the encoding of the Genera Tag word at every generation compared ({gens} in all); '
          f'{tally[None]} skipped (two halt symbols in one generation)')
