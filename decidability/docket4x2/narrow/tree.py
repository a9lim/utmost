#!/usr/bin/env python3
"""tree.py: is `hE` local? The read tree of an exemption, explored exhaustively.

    tree.py MACHINE CLOSED PATTERN... [-D DEPTH] [-S STEPS] [-k]

An exempt pattern `Q:.*w[h]` (right frontier) or `Q:[h]w.*` (left frontier) fixes the head,
the blank side and the cells `w` next to the head; the rest of the free side is unknown. The run
is simulated with that side unknown: when the head first reads an unknown cell the tree
branches three ways, as `cases` does on a list: the side ends there (blank from then on), or the
cell is 0, or 1, with the rest unknown again. A branch ends when the machine halts, or when the
configuration lies in the closed set (CLOSED, patterns in `utmost` syntax) whatever the unknown
cells hold. If every branch ends within DEPTH cells of unknown reads and STEPS steps, `hE` holds
by a finite case split, each leaf a computation (`rfl` in Lean). Printed: leaves by kind, the
deepest read, the longest branch, or the first branch that passes a limit. With -k every branch
that passes DEPTH is counted, with the repeating block its last two thirds read (`*` if none
of up to 6 cells): a few blocks mean `hE` is local up to sweeps over those blocks, a count
that doubles with DEPTH means the bounce reads arbitrary words.
4x2-narrow.md.
"""
import re
import sys


def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if (t[0] == '-' or t[2] == 'Z') else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


class Side:
    """A half-tape: known cells nearest first, then blank ('B') or unknown ('U')."""
    __slots__ = ('k', 't')

    def __init__(self, k, t):
        self.k, self.t = k, t


def pat_parts(s):
    q, rest = s.split(':', 1)
    i, j = rest.index('['), rest.index(']')
    return {ord(c) - 65 for c in q}, rest[:i], rest[i + 1:j], rest[j + 1:]


class CPat:
    """A closed-set pattern, tested on a configuration with unknown far ends."""

    def __init__(self, s):
        self.states, l, h, r = pat_parts(s)
        self.heads = None if h == '.' else {int(c) for c in h}
        self.l = self._side(l, True)
        self.r = self._side(r, False)

    @staticmethod
    def _side(e, left):
        # nearest-first view: (literal near cells with '.' wildcards, free_far, regex or None)
        if left:
            free = e.startswith('.*')
            core = e[2:] if free else e
            lit = core[::-1]
        else:
            free = e.endswith('.*')
            core = e[:-2] if free else e
            lit = core
        if re.fullmatch(r'[01.]*', lit):
            return ('lit', lit, free)
        rx = re.compile((e if not left else e).replace('.', '[01]'))
        return ('rx', rx, left)

    @staticmethod
    def side_ok(spec, side):
        kind = spec[0]
        if kind == 'lit':
            _, lit, free = spec
            cells = list(side.k)
            for i, c in enumerate(lit):
                if i < len(cells):
                    v = cells[i]
                elif side.t == 'B':
                    v = 0
                else:
                    return False  # undetermined
                if c != '.' and int(c) != v:
                    return False
            if free:
                return True
            # exact: everything beyond must be blank
            if side.t != 'B':
                return False
            return all(v == 0 for v in cells[len(lit):])
        _, rx, left = spec
        if side.t != 'B':
            return False
        cells = ''.join(map(str, side.k))
        s = cells[::-1] if left else cells
        for pad in range(0, 12):
            t = ('0' * pad + s) if left else (s + '0' * pad)
            if rx.fullmatch(t):
                return True
        return False

    def match(self, q, L, h, R):
        if q not in self.states:
            return False
        if self.heads is not None and h not in self.heads:
            return False
        return self.side_ok(self.l, L) and self.side_ok(self.r, R)


def start(s):
    """The configuration of an exempt pattern with the free side unknown."""
    states, l, h, r = pat_parts(s)
    if l.startswith('.*'):
        L = Side([int(c) for c in l[2:][::-1]], 'U')
        R = Side([int(c) for c in r], 'B') if not r.endswith('.*') else Side([int(c) for c in r[:-2]], 'U')
    elif r.endswith('.*'):
        R = Side([int(c) for c in r[:-2]], 'U')
        L = Side([int(c) for c in l[::-1]], 'B')
    else:
        L = Side([int(c) for c in l[::-1]], 'B')
        R = Side([int(c) for c in r], 'B')
    return [(q, L, int(h), R) for q in sorted(states)]


class Out:
    def __init__(self, keep=False):
        self.leaves = {'halt': 0, 'closed': 0}
        self.deep = 0
        self.long = 0
        self.fail = None
        self.nodes = 0
        self.keep = keep          # count every branch that passes a limit instead of stopping
        self.fails = {'depth': [], 'steps': []}

    def failed(self, kind, path):
        if self.keep:
            self.fails[kind].append(path)
        else:
            self.fail = self.fail or (kind, path)


def explore(tm, closed, q, L, h, R, t, reads, D, S, out, path):
    while True:
        out.nodes += 1
        if out.nodes > 5_000_000:
            out.fail = out.fail or ('nodes', path)
            return
        if t and any(c.match(q, L, h, R) for c in closed):
            out.leaves['closed'] += 1
            out.long = max(out.long, t)
            return
        tr = tm[q, h]
        if tr is None:
            out.leaves['halt'] += 1
            out.long = max(out.long, t + 1)
            return
        if t >= S:
            out.failed('steps', path)
            return
        w, d, q = tr
        t += 1
        src, dst = (L, R) if d < 0 else (R, L)
        dst = Side([w] + dst.k, dst.t)
        if src.k:
            h = src.k[0]
            src = Side(src.k[1:], src.t)
        elif src.t == 'B':
            h = 0
        else:
            if reads >= D:
                out.failed('depth', path)
                return
            out.deep = max(out.deep, reads + 1)
            # three branches: the side ends here, or 0 then unknown, or 1 then unknown
            for b, (hh, tail) in (('e', (0, 'B')), ('0', (0, 'U')), ('1', (1, 'U'))):
                s2 = Side([], tail)
                if d < 0:
                    explore(tm, closed, q, s2, hh, dst, t, reads + 1, D, S, out, path + b)
                else:
                    explore(tm, closed, q, dst, hh, s2, t, reads + 1, D, S, out, path + b)
                if out.fail:
                    return
            return
        if d < 0:
            L, R = src, dst
        else:
            L, R = dst, src


def period(b):
    """The shortest block that the last two thirds of a branch repeat, or '*'."""
    tail = b[len(b) // 3:]
    for p in range(1, 7):
        if all(tail[i] == tail[i + p] for i in range(len(tail) - p)):
            return tail[-p:]
    return '*'


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    cf = a.pop(0)
    closed = [CPat(l.strip()) for l in open(cf) if l.strip() and not l.startswith('#')] if cf != '-' else []
    D, S, pats, keep = 40, 2000, [], False
    while a:
        x = a.pop(0)
        if x == '-k':
            keep = True
        elif x == '-D':
            D = int(a.pop(0))
        elif x == '-S':
            S = int(a.pop(0))
        else:
            pats.append(x)
    tm = parse(m)
    for p in pats:
        for q, L, h, R in start(p):
            out = Out(keep)
            explore(tm, closed, q, L, h, R, 0, 0, D, S, out, '')
            if keep:
                fd, fs = out.fails['depth'], out.fails['steps']
                per = {}
                for b in fd:
                    per[period(b)] = per.get(period(b), 0) + 1
                print('%s from %s: leaves %s, %d branches past depth %d (tails by period: %s), %d past %d steps%s' % (
                    p, 'ABCD'[q], out.leaves, len(fd), D,
                    ' '.join('%s:%d' % kv for kv in sorted(per.items(), key=lambda kv: -kv[1])[:8]),
                    len(fs), S, ' [node cap]' if out.fail else ''))
                for b in fd[:int(__import__('os').environ.get('SHOW', '0'))]:
                    print('   ', b)
            elif out.fail:
                print('%s from %s: NOT local, %s limit on branch %s (reads e/0/1)' % (p, 'ABCD'[q], *out.fail))
            else:
                print('%s from %s: local; leaves %s, deepest read %d, longest %d steps, %d nodes' % (
                    p, 'ABCD'[q], out.leaves, out.deep, out.long, out.nodes))


if __name__ == '__main__':
    main()
