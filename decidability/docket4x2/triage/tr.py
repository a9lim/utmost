#!/usr/bin/env python3
"""tr.py SPEC CONFIG STEPS [MODE]: a trace in run-length form.

CONFIG is 'B:01[1]0' (state, cells, head in brackets; powers as tr.py and
survey.c print them are expanded) or a bare state letter for the blank tape. MODE: 'turns' (default; the configuration at each step
where the head reverses), 'ends' (each step onto a blank past the support),
'left'/'right' (each new leftmost/rightmost cell), or an integer k (every k
steps). Lines are 't pos lo..hi STATE:tape', the tape with blocks of 1..6
cells repeated 3+ times written (block)^k, the head cell in brackets.
"""
import re
import sys


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if c[0] == '-' or c[2] == 'Z' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T


def expand(s):
    """Undo squeeze: '(10)^3' and '1^4' powers, spaces dropped."""
    s = re.sub(r'\(([01]+)\)\^(\d+)', lambda m: m.group(1) * int(m.group(2)), s)
    s = re.sub(r'([01])\^(\d+)', lambda m: m.group(1) * int(m.group(2)), s)
    return s.replace(' ', '')


def parse_cfg(text):
    text = expand(text)
    if ':' not in text:
        return ord(text) - 65, {}, 0
    st, rest = text.split(':')
    cells, head = [], None
    for ch in rest:
        if ch == '[':
            head = len(cells)
        elif ch != ']':
            cells.append(int(ch))
    return ord(st) - 65, {j - head: c for j, c in enumerate(cells)}, 0


def squeeze(s):
    out, i = [], 0
    while i < len(s):
        best = None
        for b in range(1, 7):
            blk = s[i:i + b]
            if len(blk) < b or '[' in blk or ']' in blk:
                break
            r = 1
            while s[i + r * b:i + (r + 1) * b] == blk:
                r += 1
            if r >= 3 and r * b >= 4 and (best is None or r * b > best[0] * best[1]):
                best = (r, b)
        if best:
            r, b = best
            blk = s[i:i + b]
            out.append(' %s^%d ' % (blk, r) if b == 1 else ' (%s)^%d ' % (blk, r))
            i += r * b
        else:
            out.append(s[i])
            i += 1
    return ''.join(out).strip()


def fmt(q, tape, pos, lo, hi):
    s = ''.join(('[%d]' % tape.get(i, 0)) if i == pos else str(tape.get(i, 0)) for i in range(lo, hi + 1))
    return '%c:%s' % (65 + q, squeeze(s))


def main():
    spec, cfg, cap = sys.argv[1], sys.argv[2], int(sys.argv[3])
    mode = sys.argv[4] if len(sys.argv) > 4 else 'turns'
    T = parse(spec)
    q, tape, pos = parse_cfg(cfg)
    lo = min(list(tape) + [pos]); hi = max(list(tape) + [pos])
    every = int(mode) if mode.isdigit() else 0
    prev = 0
    print('%8d %5d %5d..%-5d %s' % (0, pos, lo, hi, fmt(q, tape, pos, lo, hi)))
    for t in range(1, cap + 1):
        a = T[q, tape.get(pos, 0)]
        if a is None:
            print('%8d halt  %s' % (t, fmt(q, tape, pos, lo, hi)))
            return
        w, d, q = a
        tape[pos] = w
        pos += d
        newl, newr = pos < lo, pos > hi
        lo = min(lo, pos); hi = max(hi, pos)
        if every:
            show = t % every == 0
        elif mode == 'turns':
            # the step that arrives where the next step reverses: show the turn cell
            nxt = T[q, tape.get(pos, 0)]
            show = nxt is not None and nxt[1] != d
        elif mode == 'ends':
            show = newl or newr
        elif mode == 'left':
            show = newl
        else:
            show = newr
        if show:
            print('%8d %5d %5d..%-5d %s' % (t, pos, lo, hi, fmt(q, tape, pos, lo, hi)))
    print('%8d (cap)' % cap)


if __name__ == '__main__':
    main()
