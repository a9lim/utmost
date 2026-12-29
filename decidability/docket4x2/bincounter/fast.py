#!/usr/bin/env python3
"""fast.py: run ---0LB_1RC1LC_1RD1LA_1LB0RD to halt / closed set (the evtc left glider) / cap.

    fast.py CFG [--max N] [--show]    print the outcome, steps, right-frontier visits
Library: outcome(q, cells, head, cap) with cells a list of 0/1 and head an index into it.
"""
import sys

# trans[q][x] = (write, move, next) ; None = halt.  A=0 B=1 C=2 D=3
T = [[None, (0, -1, 1)], [(1, 1, 2), (1, -1, 2)], [(1, 1, 3), (1, -1, 0)], [(1, -1, 1), (0, 1, 3)]]
# evtc closed set, left end: Q, left word, head, right prefix
CLOSED = [(3, '1', 1, '0'), (3, '10', 0, ''), (1, '', 1, '01'), (2, '11', 1, ''),
          (1, '1', 0, '1'), (0, '1', 1, '1'), (2, '', 0, '10')]


def parse_cfg(s):
    q, rest = s.split(':')
    i = rest.index('['); j = rest.index(']')
    left, h, right = rest[:i], rest[i + 1:j], rest[j + 1:]
    cells = [int(c) for c in left + h + right]
    return ord(q) - 65, cells, len(left)


def in_closed(q, tape, head, lo1):
    # lo1: index of leftmost 1 (or None). Check patterns: left of head is exactly w (then blank).
    for (cq, w, h, v) in CLOSED:
        if cq != q:
            continue
        start = head - len(w)
        if lo1 is not None and lo1 < start:
            continue
        ok = True
        for k, c in enumerate(w):
            if tape.get(start + k, 0) != int(c):
                ok = False; break
        if not ok or tape.get(head, 0) != h:
            continue
        for k, c in enumerate(v):
            if tape.get(head + 1 + k, 0) != int(c):
                ok = False; break
        if ok:
            return True
    return False


def outcome(q, cells, head, cap=10**7, hook=None):
    tape = {k: c for k, c in enumerate(cells) if c}
    ones = set(tape)
    lo1 = min(ones) if ones else None
    hi1 = max(ones) if ones else None
    rv = 0
    for t in range(cap):
        x = 1 if head in ones else 0
        if hook:
            hook(t, q, ones, head)
        if (hi1 is None or head > hi1) and x == 0:
            rv += 1
        if lo1 is None or head <= lo1 + 2:
            if in_closed(q, {k: 1 for k in ones if k <= head + 3}, head, lo1):
                return 'closed', t, rv
        tr = T[q][x]
        if tr is None:
            return 'halt', t + 1, rv
        w, d, q = tr
        if w:
            ones.add(head)
            if lo1 is None or head < lo1: lo1 = head
            if hi1 is None or head > hi1: hi1 = head
        elif x:
            ones.discard(head)
            if not ones:
                lo1 = hi1 = None
            else:
                if head == lo1: lo1 = min(ones)
                if head == hi1: hi1 = max(ones)
        head += d
    return 'cap', cap, rv


if __name__ == '__main__':
    q, cells, head = parse_cfg(sys.argv[1])
    cap = 10**7
    if '--max' in sys.argv:
        cap = int(sys.argv[sys.argv.index('--max') + 1])
    print(outcome(q, cells, head, cap))
