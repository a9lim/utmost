"""Side automata learned from an observation of runs (Myhill-Nerode by table).

    python3 learn.py SPEC OBS SIDE WORDLEN EXPLEN [MAXSTATES]

OBS is what is observed of a run from a start configuration:
    eats   how often the head takes a blank from the right half-tape
           (state B on a blank cell with nothing but blanks to its right)
    fate   halt or not
    both   the pair
SIDE is `left` or `right`.  Two half-tapes get the same state when no
experiment (a state, a head symbol and a half-tape of length <= EXPLEN on
the other side) tells them apart.  The automaton reads a half-tape from its
far end; its states are the distinct rows found among half-tapes of length
<= WORDLEN, and it is printed as a table for `docket --lprod/--rprod` when
the rows of that length are closed under adding a cell.
"""
import sys, itertools
from sim import parse


def observe(t, q, left, s, right, what, cap=20000):
    left = list(left); right = list(reversed(right))
    eats = 0
    steps = 0
    while steps < cap:
        if not any(left) and runs_left(t, q, s):
            fate = "N"; break
        if q == 1 and s == 0 and not any(right):
            eats += 1
        a = t[q][s]
        if a is None:
            fate = "H"; break
        w, d, p = a
        if d == "R":
            left.append(w); s = right.pop() if right else 0
        else:
            right.append(w); s = left.pop() if left else 0
        q = p; steps += 1
    else:
        fate = "?"
    return {"eats": eats, "fate": fate, "both": (eats, fate)}[what]


def runs_left(t, q, s):
    seen = set()
    while (q, s) not in seen:
        seen.add((q, s))
        a = t[q][s]
        if a is None or a[1] == "R":
            return False
        q, s = a[2], 0
    return True


def words(L):
    return [w for n in range(L + 1) for w in itertools.product(range(3), repeat=n)]


def learn(spec, what, side, wordlen, explen, maxstates=400):
    t = parse(spec)
    exps = [(q, s, v) for q in range(len(t)) for s in range(3) for v in words(explen)]
    cache = {}
    def row(w):
        # w: the half-tape, far end first
        if w not in cache:
            if side == "left":
                cache[w] = tuple(observe(t, q, w, s, v, what) for q, s, v in exps)
            else:
                cache[w] = tuple(observe(t, q, v[::-1], s, w[::-1], what) for q, s, v in exps)
        return cache[w]
    # blanks at the far end do not change a half-tape
    states = {row(()): 0}
    reps = [()]
    table = []
    i = 0
    while i < len(reps):
        if len(reps) > maxstates:
            return None, len(reps)
        r = reps[i]
        out = []
        for x in range(3):
            w = r + (x,)
            if not any(w):
                w = ()
            k = row(w)
            if k not in states:
                if len(w) > wordlen:
                    return None, len(reps)
                states[k] = len(reps)
                reps.append(w)
            out.append(states[k])
        table.append(out)
        i += 1
    return table, len(reps)


if __name__ == "__main__":
    spec, what, side = sys.argv[1:4]
    wordlen, explen = int(sys.argv[4]), int(sys.argv[5])
    maxstates = int(sys.argv[6]) if len(sys.argv) > 6 else 400
    table, k = learn(spec, what, side, wordlen, explen, maxstates)
    if table is None:
        print(f"not closed: {k} states and growing")
    else:
        print(f"{k} states")
        print("/".join(",".join(map(str, r)) for r in table))
