#!/usr/bin/env python3
"""fmap.py: what a machine does from an exempt pattern, visit to visit.

    fmap.py MACHINE PATTERN... [-c CLOSED] [-L LEN] [-S STEPS] [-V VISITS] [-n SHOW] [--rand K LEN2]

Every configuration of the patterns (`utmost` syntax, `Q:LEFT[HEAD]RIGHT`, here with one
free side `.*` and the other side blank or a fixed word) whose free side is a word of LEN
cells is run until it halts, or for STEPS steps, and each later step at which the
configuration lies in one of the patterns again is a *visit*. Printed: the outcome counts
(halt after v visits; still running after STEPS with v visits, and whether the last stretch
saw no visit for half the run, which is what entering a cycler looks like; with -c FILE, a
visit inside the closed set FILE's patterns ends the run as `closed`), then SHOW sample
chains `w0 -> w1 -> ...` of the free side at each visit, in tape order, trimmed of blanks.
4x2-narrow.md.
"""
import random
import re
import sys


def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if (t[0] == '-' or t[2] == 'Z') else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


class Pat:
    def __init__(self, s):
        q, rest = s.split(':', 1)
        self.states = {ord(c) - 65 for c in q}
        i = rest.index('[')
        j = rest.index(']')
        self.left, self.head, self.right = rest[:i], rest[i + 1:j], rest[j + 1:]
        self.heads = None if self.head == '.' else {int(c) for c in self.head}
        self.lre = re.compile(self.left.replace('.', '[01]').replace('[01]*', '[01]*') if self.left else '')
        self.rre = re.compile(self.right.replace('.', '[01]') if self.right else '')
        self.free = 'L' if self.left.startswith('.*') else ('R' if self.right.endswith('.*') else '-')

    def match(self, q, tape, pos, lo, hi, ol=None, orr=None):
        """ol, orr: the number of 1s left and right of the head, for a quick test of a blank
        fixed side."""
        if q not in self.states:
            return False
        h = tape.get(pos, 0)
        if self.heads is not None and h not in self.heads:
            return False
        if self.free == 'L':
            if self.right == '' and orr is not None:
                if orr:
                    return False
            else:
                R = ''.join(str(tape.get(p, 0)) for p in range(pos + 1, hi + 1)).rstrip('0')
                if not self._half(self.rre, R, False):
                    return False
            L = ''.join(str(tape.get(p, 0)) for p in range(lo, pos))
            return self._half(self.lre, L, True)
        if self.left == '' and ol is not None:
            if ol:
                return False
        else:
            L = ''.join(str(tape.get(p, 0)) for p in range(lo, pos)).lstrip('0')
            if not self._half(self.lre, L, True):
                return False
        R = ''.join(str(tape.get(p, 0)) for p in range(pos + 1, hi + 1))
        return self._half(self.rre, R, False)

    @staticmethod
    def _half(rx, s, left):
        for pad in range(0, 10):
            t = ('0' * pad + s) if left else (s + '0' * pad)
            if rx.fullmatch(t):
                return True
        return False


def word_side(tape, pos, side):
    if side == 'L':
        lo = min([p for p, v in tape.items() if v] + [pos])
        return ''.join(str(tape.get(p, 0)) for p in range(lo, pos))
    hi = max([p for p, v in tape.items() if v] + [pos])
    return ''.join(str(tape.get(p, 0)) for p in range(pos + 1, hi + 1))


def run(tm, pats, q, tape, pos, steps, maxv, closed=()):
    side = pats[0].free
    visits = []
    last = 0
    lo = min(list(tape) + [pos])
    hi = max(list(tape) + [pos])
    ol = sum(v for p, v in tape.items() if p < pos)
    orr = sum(v for p, v in tape.items() if p > pos)
    for t in range(steps):
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            return 'halt', visits, t + 1, last
        w, d, q = tr
        tape[pos] = w
        if d > 0:
            ol += w
            pos += 1
            orr -= tape.get(pos, 0)
            if pos > hi:
                hi = pos
        else:
            orr += w
            pos -= 1
            ol -= tape.get(pos, 0)
            if pos < lo:
                lo = pos
        if any(p.match(q, tape, pos, lo, hi, ol, orr) for p in pats):
            visits.append((t + 1, 'ABCD'[q], word_side(tape, pos, side)))
            last = t + 1
            if closed and any(c.match(q, tape, pos, lo, hi) for c in closed):
                return 'closed', visits, t + 1, last
            if len(visits) >= maxv:
                return 'visits', visits, t + 1, last
    if closed:
        # look for the closed set along the last stretch of the run
        for t in range(200):
            if any(c.match(q, tape, pos, lo, hi) for c in closed):
                return 'closed-late', visits, steps, last
            x = tape.get(pos, 0)
            tr = tm[q, x]
            if tr is None:
                return 'halt', visits, steps + t + 1, last
            w, d, q = tr
            tape[pos] = w
            pos += d
            lo, hi = min(lo, pos), max(hi, pos)
    return 'run', visits, steps, last


def starts(p, L):
    """Configurations of pattern p whose free side has L cells (all words)."""
    out = []
    for q in sorted(p.states):
        for k in range(2 ** L):
            w = format(k, '0%db' % L) if L else ''
            if p.free == 'L':
                if not Pat._half(p.lre, w, True):
                    continue
                tape = {i - len(w): int(c) for i, c in enumerate(w)}
                # fixed right word
                rw = p.right.replace('.*', '')
                for i, c in enumerate(rw):
                    tape[1 + i] = int(c)
                tape[0] = int(p.head[0]) if p.head != '.' else 0
            else:
                if not Pat._half(p.rre, w, False):
                    continue
                tape = {1 + i: int(c) for i, c in enumerate(w)}
                lw = p.left.replace('.*', '')
                for i, c in enumerate(reversed(lw)):
                    tape[-1 - i] = int(c)
                tape[0] = int(p.head[0]) if p.head != '.' else 0
            out.append((q, tape, 0, w))
    return out


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    L, S, V, show, rnd = 10, 20000, 200, 8, None
    pats = []
    closed = []
    while a:
        x = a.pop(0)
        if x == '-L':
            L = int(a.pop(0))
        elif x == '-S':
            S = int(a.pop(0))
        elif x == '-V':
            V = int(a.pop(0))
        elif x == '-n':
            show = int(a.pop(0))
        elif x == '-c':
            closed = [Pat(l.strip()) for l in open(a.pop(0)) if l.strip() and not l.startswith('#')]
        elif x == '--rand':
            rnd = (int(a.pop(0)), int(a.pop(0)))
        else:
            pats.append(Pat(x))
    tm = parse(m)
    cfgs = []
    for p in pats:
        cfgs += starts(p, L)
    if rnd:
        R = random.Random(1)
        for p in pats:
            ctx = p.left[2:] if p.free == 'L' else p.right[:-2]
            for _ in range(rnd[0]):
                w = ''.join(R.choice('01') for _ in range(rnd[1]))
                w = w + ctx if p.free == 'L' else ctx + w
                q = R.choice(sorted(p.states))
                if p.free == 'L':
                    if not Pat._half(p.lre, w, True):
                        continue
                    tape = {i - len(w): int(c) for i, c in enumerate(w)}
                else:
                    if not Pat._half(p.rre, w, False):
                        continue
                    tape = {1 + i: int(c) for i, c in enumerate(w)}
                tape[0] = int(p.head[0])
                cfgs.append((q, tape, 0, w))
    stats = {}
    chains = []
    maxv = 0
    for q, tape, pos, w in cfgs:
        res, vis, t, last = run(tm, pats, q, dict(tape), pos, S, V, closed)
        v = len(vis)
        if res == 'halt':
            key = 'halt'
        elif res in ('closed', 'closed-late'):
            key = res
        elif res == 'visits':
            key = 'visits>=%d' % V
        else:
            key = 'run(quiet)' if t - last > S // 2 else 'run(visiting)'
        stats.setdefault(key, []).append(v)
        maxv = max(maxv, v)
        chains.append((v, res, 'ABCD'[q], w, vis, t))
    print('%d configurations, free side %d cells' % (len(cfgs), L))
    for k, vs in sorted(stats.items()):
        hist = {}
        for v in vs:
            hist[v] = hist.get(v, 0) + 1
        print('  %-14s %6d   visits: %s' % (k, len(vs), ' '.join('%d:%d' % kv for kv in sorted(hist.items()))))
    chains.sort(key=lambda c: -c[0])
    for v, res, q, w, vis, t in chains[:show]:
        print('%s %s %s (%d steps): %s' % (res, q, w or '-', t,
                                          ' -> '.join('%s%s@%d' % (s, x or '-', tt) for tt, s, x in vis[:12])))


if __name__ == '__main__':
    main()
