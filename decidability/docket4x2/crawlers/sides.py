#!/usr/bin/env python3
"""sides.py: side automata built from simple components, for UTMOST_RANK_SIDES.

A side automaton reads a half-tape from its far end toward the head; state 0 is
"only blanks read so far" and stays put on a blank. A component is a small
deterministic machine on (state, symbol) once the first 1 has been read; the
side automaton is the product of its components (and the reachable part of it,
numbered breadth first from the blank state).

Components (a spec is components joined by '.', e.g. 'w3.p2'):
  wK    the last K cells read (the K cells nearest the head), K >= 1
  pM    the number of cells read since the first 1, mod M (the head's phase
        relative to the far end's outermost 1)
  rM    the length of the current run (of either symbol) mod M, and its symbol
  zM    the length of the current run of 0s mod M (0 while on 1s), M >= 1
  oM    the length of the current run of 1s mod M (0 while on 0s)
  gM    the distance since the last 0 mod M (cells read since the last 0)
  hM    the distance since the last 1 mod M
  sM    saturating count of 1s read (0..M)
  fK    the first K cells read from the outermost 1 (the far end), then frozen
  c     constant (one state once nonblank)
A component may be followed by '!' to also remember it at the previous 1->0
or 0->1 boundary... (not used yet).
"""
import sys


def comp(name):
    """(initial state after reading the first 1, step function)."""
    k, arg = name[0], name[1:]
    if k == 'w':
        K = int(arg)
        return ((1,) + (0,) * 0, lambda s, x: (s + (x,))[-K:])
    if k == 'p':
        M = int(arg)
        return (0, lambda s, x: (s + 1) % M)
    if k == 'r':
        M = int(arg)
        return ((1, 1 % M), lambda s, x: (x, (s[1] + 1) % M) if x == s[0] else (x, 1 % M))
    if k == 'z':
        M = int(arg)
        return (0, lambda s, x: 0 if x == 1 else (s % M) + 1 if M > 1 and s + 1 <= M else ((s % M) + 1 if s < M else 1))
    if k == 'o':
        M = int(arg)
        return (1 % M, lambda s, x: 0 if x == 0 else (s + 1) % M)
    if k == 'g':
        M = int(arg)
        return (1 % M, lambda s, x: 0 if x == 0 else (s + 1) % M)
    if k == 'h':
        M = int(arg)
        return (0, lambda s, x: 0 if x == 1 else (s + 1) % M)
    if k == 's':
        M = int(arg)
        return (1, lambda s, x: min(M, s + x))
    if k == 'c':
        return (0, lambda s, x: 0)
    if k == 'f':
        K = int(arg)
        return ((1,), lambda s, x: s + (x,) if len(s) < K else s)
    raise ValueError(name)


def zfix(name):
    # cleaner z: run of zeros mod M, with 0 meaning "on a 1"; values 1..M cycle
    M = int(name[1:])
    def st(s, x):
        if x == 1:
            return 0
        return 1 if s == 0 else (s % M) + 1
    return (0, st)


def automaton(spec):
    comps = []
    for c in spec.split('.'):
        if c[0] == 'z':
            comps.append(zfix(c))
        else:
            comps.append(comp(c))
    init = tuple(c[0] for c in comps)
    states, idx, d = ['blank'], {'blank': 0}, []
    i = 0
    while i < len(states):
        s = states[i]
        for x in (0, 1):
            if s == 'blank':
                t = 'blank' if x == 0 else init
            else:
                t = tuple(c[1](v, x) for c, v in zip(comps, s))
            if t not in idx:
                idx[t] = len(states)
                states.append(t)
            d.append(idx[t])
        i += 1
    return d, states


def tokens_automaton(spec):
    """'tK.E.G' (G '-' for never): the token automaton of ../tokens.py."""
    import importlib.util, os
    sp = importlib.util.spec_from_file_location('tokens', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tokens.py'))
    tok = importlib.util.module_from_spec(sp); sp.loader.exec_module(tok)
    K, E, G = spec[1:].split('.')
    return tok.automaton(int(K), int(E), None if G == '-' else int(G)), None


def bdom_automaton(spec):
    """'d' + a variant of ../bdom.py (K.E[.f] or bU.K.E[.f]): its stretch automaton."""
    import subprocess, os
    here = os.path.dirname(os.path.abspath(__file__))
    out = subprocess.run(['python3', os.path.join(here, '..', 'bdom.py'), 'sides', spec[1:]],
                         capture_output=True, text=True, check=True).stdout.split('\t')
    return [int(x) for x in out[2].split(',')], None


def any_automaton(spec):
    if spec.startswith('t'):
        return tokens_automaton(spec)
    if spec.startswith('d'):
        return bdom_automaton(spec)
    return automaton(spec)


def line(left, right):
    dl, _ = any_automaton(left)
    dr, _ = any_automaton(right)
    return '%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2, ','.join(map(str, dl)), ','.join(map(str, dr)))


if __name__ == '__main__':
    sys.stdout.write(line(sys.argv[1], sys.argv[2]))
