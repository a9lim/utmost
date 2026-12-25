"""Shared helpers: run a machine to a halt or to a blank left half-tape.

`settle(table, q, left, s, right, cap)` returns (fate, steps) where fate is
'halt', 'left' (the head is on a cell with nothing but blanks to its left and
the caller's `absorbed` test holds) or 'cap'.
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from tm import parse


def run(t, q, left, s, right, cap=10**6, absorbed=None, on_step=None):
    """left: cells far end first; right: cells nearest the head first."""
    left = list(left)
    right = list(reversed(right))
    steps = 0
    while steps < cap:
        if absorbed is not None and absorbed(q, left, s, right):
            return "absorbed", steps, (q, left, s, right[::-1])
        a = t[q][s]
        if a is None:
            return "halt", steps + 1, (q, left, s, right[::-1])
        w, d, p = a
        if d == "R":
            left.append(w)
            s = right.pop() if right else 0
        else:
            right.append(w)
            s = left.pop() if left else 0
        q = p
        steps += 1
        if on_step:
            on_step(q, left, s, right, d)
    return "cap", steps, (q, left, s, right[::-1])


def blank(cells):
    return all(c == 0 for c in cells)
