"""Milestone checker for 3x+1 machines.

A design gives: table, start(n) -> (tape, pos, state), and
decode(state, tape, pos) -> value or None, which recognises the milestone
configurations (one per orbit value). The check: the milestone values of a
run are exactly the T-orbit of n up to the stated stopping value, and the
run halts after the last one and nowhere else.
"""
from sim import parse, run, show


def T(v):
    return v // 2 if v % 2 == 0 else (3 * v + 1) // 2


def orbit_until(n, stop, first_counts=True):
    """n, T(n), ... up to and including the first value in `stop`.
    If first_counts is False the starting value is not allowed to stop."""
    out = [n]
    v = n
    if first_counts and v in stop:
        return out
    while True:
        v = T(v)
        out.append(v)
        if v in stop:
            return out


def check(spec, start, decode, stop, ns, first_counts=True, fuel=10**8,
          halt_entry=None, verbose=True):
    tab = parse(spec)
    total = 0
    worst = (0, 0)
    for n in ns:
        seen = []

        def watch(q, t, p, s):
            v = decode(q, t, p)
            if v is not None:
                seen.append(v)
        tape, pos, st = start(n)
        halted, steps, tape, pos, st = run(tab, tape, pos, st, fuel, watch)
        want = orbit_until(n, stop, first_counts)
        if not halted:
            print(f"FAIL n={n}: no halt in {fuel} steps; milestones {seen[:12]}")
            return False
        if seen != want:
            print(f"FAIL n={n}: milestones {seen[:14]} want {want[:14]}")
            return False
        if halt_entry is not None and (st, tape[pos]) != halt_entry:
            print(f"FAIL n={n}: halted at entry {(st, tape[pos])}")
            return False
        total += steps
        if steps > worst[1]:
            worst = (n, steps)
    if verbose:
        print(f"ok: {len(list(ns))} starts, {total} steps, longest n={worst[0]} ({worst[1]} steps)")
    return True


def tern(m):
    d = []
    while m:
        d.append(m % 3)
        m //= 3
    return d[::-1]
