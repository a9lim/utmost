"""Compressed simulator of the encoded rule (enc.py): the word is a list of items, each a value
!= 1 (one slot) or ['N', k] (k slots of value 1). Slot 0 is a run slot."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])

def compress(e):
    out = []
    for v in e:
        if v == 1:
            if out and isinstance(out[-1], list): out[-1][1] += 1
            else: out.append(['N', 1])
        else: out.append(v)
    return out

def expand(w):
    e = []
    for it in w:
        if isinstance(it, list): e += [1] * it[1]
        else: e.append(it)
    return e

def size(it): return it[1] if isinstance(it, list) else 1

def fstep(w):
    """One step in place; returns None, 'H' or 'C'."""
    N = sum(size(it) for it in w)
    # scan from the right for the rightmost run slot (even index) with value >= 2
    pos = N
    pi = None
    for i in range(len(w) - 1, -1, -1):
        it = w[i]
        pos -= size(it)
        if isinstance(it, list): continue
        if pos % 2 == 0:
            if it >= 2: pi = i; break
        else:
            if it == 0: return 'H'
    if pi is None: return 'C'
    # pos = slot index of w[pi]
    x = w[pi] - 2
    def append1():
        if w and isinstance(w[-1], list): w[-1][1] += 1
        else: w.append(['N', 1])
    if x > 0:
        if x == 1: w[pi] = ['N', 1]
        else: w[pi] = x
        w.insert(pi + 1, 2)
        append1()
        normalize(w)
        return None
    # vanish
    if pos == 0:
        del w[pi]   # run gone; inserted 2 merges with left blank
        append1(); normalize(w); return None
    # merge slot pos-1 (gap) with the 3
    prev = w[pi - 1]
    if isinstance(prev, list):
        # last slot of the neutral block is the gap 1
        prev[1] -= 1
        w[pi] = 4
        if prev[1] == 0: del w[pi - 1]
    else:
        w[pi - 1] = prev + 3
        del w[pi]
    append1(); normalize(w)
    return None

def normalize(w):
    i = 0
    while i < len(w) - 1:
        if isinstance(w[i], list) and isinstance(w[i + 1], list):
            w[i][1] += w[i + 1][1]; del w[i + 1]
        else: i += 1

def V(e, cap=10**8):
    w = compress(e); n = 0
    while n < cap:
        r = fstep(w)
        if r: return n if r == 'C' else ('H', n)
        n += 1
    return 'CAP'

if __name__ == '__main__':
    import random
    from enc import estep
    rnd = random.Random(7); bad = 0
    for t in range(3000):
        k = rnd.randint(1, 5)
        e = [rnd.randint(1, 7)]
        for j in range(k - 1): e += [rnd.randint(0, 6), rnd.randint(1, 7)]
        w = compress(e)
        for s in range(300):
            a = estep(e); b = fstep(w)
            if isinstance(a, str) or b:
                if a != b: bad += 1; print('end mismatch', e, a, b)
                break
            e = a
            if expand(w) != e: bad += 1; print('mismatch'); break
    print('bad', bad)
