"""The queue system that the 16-instruction (4,5) skeleton implements, and a battery that
compares it with the table, tape for tape, at every cycle boundary.

State: a stack of entries E[0] (top, rightmost) .. E[L-1], a dead zone z between the top
delimiter and the front, a queue of closed numbers, an open tail t.
Tape:  X d^E[L-1] X ... X d^E[0] X d^z | b^n1 X b^n2 X ... | b^t      head on the first queue cell, state A.
"""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/lab45')
from tm import TM, Run
TXT = """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>bLC d>-
C: g>bLC b>dRD X>XRC c>XLC d>gRB
D: g>-   b>dRC X>dRA c>-   d>-
"""
T = TM.parse("ABCD", "gbXcd", TXT, 'c')

def tape_of(E, z, queue, t):
    s = 'X' + ''.join('d' * e + 'X' for e in reversed(E)) + 'd' * z
    head = len(s)
    s += ''.join('b' * n + 'X' for n in queue) + 'b' * t
    return s, head

def step(E, z, queue, t):
    """One cycle. Returns ('go', E, z, queue, t) | ('halt', ...) | ('diverge', why)."""
    E = list(E); queue = list(queue)
    L = len(E)
    def entry(n):            # entry n; entry 0 is the dead zone
        return z if n == 0 else E[n - 1]
    if queue:
        n = queue.pop(0)
        if n > L:
            return ('diverge', 'address past the program')
        t += 1 + entry(n)
        if n % 2 == 1:
            return ('go', E, z + n + 1, queue, t)
        E.insert(0, z + n); z = 0
        while queue:
            m = queue.pop(0)
            if m % 2 == 1:
                return ('go', E, m + 1, queue, t)
            E.insert(0, m)
        if t % 2 == 1:
            return ('halt', E, z, queue, t)       # D reads the blank after the tail
        return ('diverge', 'even tail reached in C: close and copy for ever')
    # the tail is read against the blank: its terminator is written and one more is counted
    n = t + 1
    if n > L:
        return ('diverge', 'address past the program')
    t2 = 1 + entry(n)
    if t % 2 == 1:
        return ('go', E, z + t + 1, [], t2)
    E.insert(0, z + t); z = 0
    if t2 % 2 == 1:
        return ('halt', E, 0, [t], t2)            # layout differs: see halt_tape
    return ('diverge', 'even tail reached in C: close and copy for ever')

def run_tm(E, z, queue, t, fuel):
    s, head = tape_of(E, z, queue, t)
    r = Run(T, list(s), head, 'A')
    return r

def content(r):
    ks = [k for k, v in r.tape.items() if v != 'c']
    if not ks: return '', r.head
    lo, hi = min(ks), max(ks)
    return ''.join(r.get(i) for i in range(lo, hi + 1)), r.head - lo

def battery(trials, seed):
    rng = random.Random(seed)
    stats = {'go': 0, 'halt': 0, 'diverge': 0}
    for _ in range(trials):
        L = rng.randint(1, 6)
        E = [2 * rng.randint(0, 3) for _ in range(L)]
        z = 2 * rng.randint(0, 2)
        queue = [rng.randint(0, L + 1) for _ in range(rng.randint(0, 4))]
        t = rng.randint(0, 5)
        r = run_tm(E, z, queue, t, 0)
        st = (E, z, queue, t)
        for cyc in range(12):
            out = step(*st)
            res = r.run(30000, lambda r, key: key == ('D', 'X'))
            stats[out[0]] += 1
            if out[0] == 'go':
                assert res == 'stop', (st, out, res)
                s, head = tape_of(*out[1:])
                got, h = content(r)
                assert (got, h, r.state) == (s, head, 'A'), (st, out, got, h, s, head)
                st = out[1:]
            elif out[0] == 'halt':
                assert res == 'halt' and r.state == 'D' and r.get(r.head) == 'c', (st, out, res, r.show())
                break
            else:
                assert res == 'fuel', (st, out, res, r.show())
                break
    return stats

if __name__ == '__main__':
    print(battery(600, 1))
    print(battery(600, 2))
