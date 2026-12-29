#!/usr/bin/env python3
"""audit.py SPEC PATTERNS [N SPANMIN SPANMAX STEPS SEED]: random starts against a closed set.

PATTERNS is a file of `Q:LEFT[HEAD]RIGHT` patterns (`src/pattern.rs`: the tape is blank beyond
what an expression describes). Each random start (uniform state, span uniform in SPANMIN..SPANMAX,
random cells, head anywhere in the span) is run for STEPS steps, testing membership every 16
steps; the run is sorted as halt, enter (the set), or open, and the open ones are printed in
run-length form with their last configuration.
"""
import random
import re
import sys


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if c[0] == '-' or c[2] == 'Z' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T


def load(path):
    pats = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        st, rest = line.split(':', 1)
        i = rest.index('[')
        j = rest.index(']')
        left, head, right = rest[:i], rest[i + 1:j], rest[j + 1:]
        heads = set('01') if head == '.' else set(head)
        # the tape is blank beyond: allow any number of extra blanks at the far ends
        pats.append((set(ord(c) - 65 for c in st), heads,
                     re.compile('0*(?:' + left + ')$') if left else re.compile('0*$'),
                     re.compile('(?:' + right + ')0*$') if right else re.compile('0*$')))
    return pats


def member(pats, q, tape, pos):
    lo, hi = 0, len(tape)
    while lo < pos and tape[lo] == 0:
        lo += 1
    while hi > pos + 1 and tape[hi - 1] == 0:
        hi -= 1
    L = '000000' + ''.join('01'[x] for x in tape[lo:pos])
    R = ''.join('01'[x] for x in tape[pos + 1:hi]) + '000000'
    s = '01'[tape[pos]]
    for qs, hs, lre, rre in pats:
        if q in qs and s in hs and lre.match(L) and rre.match(R):
            return True
    return False


def squeeze(w):
    out = []
    i = 0
    while i < len(w):
        best = None
        for b in range(1, 7):
            k = 1
            while w[i + k * b:i + (k + 1) * b] == w[i:i + b]:
                k += 1
            if k >= 3 and (best is None or k * b > best[0] * best[1]):
                best = (k, b)
        if best:
            k, b = best
            out.append(('(%s)^%d' % (w[i:i + b], k)) if b > 1 else '%s^%d' % (w[i], k))
            i += k * b
        else:
            out.append(w[i])
            i += 1
    return ' '.join(out)


def show(q, tape, pos):
    lo, hi = 0, len(tape)
    while lo < pos and tape[lo] == 0:
        lo += 1
    while hi > pos + 1 and tape[hi - 1] == 0:
        hi -= 1
    L = ''.join('01'[x] for x in tape[lo:pos])
    R = ''.join('01'[x] for x in tape[pos + 1:hi])
    return '%s:%s[%d]%s' % (chr(65 + q), squeeze(L), tape[pos], squeeze(R))


def run(T, pats, q, cells, pos, steps, pad=4096):
    tape = bytearray(pad) + bytearray(cells) + bytearray(pad)
    pos += pad
    for t in range(steps + 1):
        if t % 16 == 0 and member(pats, q, tape, pos):
            return 'enter', t, q, tape, pos
        a = T[q, tape[pos]]
        if a is None:
            return 'halt', t, q, tape, pos
        w, d, q2 = a
        tape[pos] = w
        pos += d
        q = q2
        if pos <= 0 or pos >= len(tape) - 1:
            return 'escape', t, q, tape, pos
    return 'open', steps, q, tape, pos


def main():
    spec, path = sys.argv[1], sys.argv[2]
    N, smin, smax, steps, seed = (list(map(int, sys.argv[3:8])) + [0] * 5)[:5]
    N = N or 500
    smin = smin or 8
    smax = smax or 40
    steps = steps or 200000
    rng = random.Random(seed)
    T = parse(spec)
    m = len(spec.split('_'))
    pats = load(path)
    counts = {}
    worst = {}
    for _ in range(N):
        span = rng.randint(smin, smax)
        cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randrange(m)
        pos = rng.randrange(span)
        start = show(q, bytearray(cells), pos)
        fate, t, q2, tape, p2 = run(T, pats, q, cells, pos, steps)
        counts[fate] = counts.get(fate, 0) + 1
        if fate == 'open':
            print('OPEN %s -> %s' % (start, show(q2, tape, p2)), flush=True)
        if fate not in worst or t > worst[fate][0]:
            worst[fate] = (t, start)
    print(counts)
    for f, (t, s) in sorted(worst.items()):
        print('slowest %s: %d steps from %s' % (f, t, s))


if __name__ == '__main__':
    main()
