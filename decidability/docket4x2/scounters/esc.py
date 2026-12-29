"""Left visits that go deep: list the words (no-00 tails of n cells) whose visit in state q
reaches 300 cells past the word, and print the tail near the head at a few times, to see
whether the visit is a translated cycler (an infinite visit) or only slow.
usage: esc.py SPEC Q N [lang]"""
import sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__file__))
from lexprobe import table, lang_ok

def run(T, q, w, fuel=400000, trace=False):
    t = list(w) + [0] * 2000; p = 0; deep = 0; rec = []
    for s in range(fuel):
        a = T[(q, t[p])]
        if a is None: return 'H', s, deep, rec
        x, d, q2 = a; t[p] = x; p += d; q = q2
        if p < 0: return 'ret', s, deep, rec
        if p > deep:
            deep = p
            if trace and deep % 40 == 0:
                rec.append((s, deep, 'ABCD'[q], ''.join(map(str, t[max(0, deep - 30):deep + 3]))))
        if deep > len(w) + 1500: return 'esc', s, deep, rec
    return '?', fuel, deep, rec

if __name__ == '__main__':
    spec, q, N = sys.argv[1], 'ABCD'.index(sys.argv[2]), int(sys.argv[3])
    lang = sys.argv[4] if len(sys.argv) > 4 else 'no00'
    T = table(spec, 'L')
    shown = 0
    for w in itertools.product((0, 1), repeat=N):
        if w[-1] == 0 or not lang_ok(w, lang): continue
        r, s, deep, rec = run(T, q, w)
        if r in ('esc', '?'):
            print(r, 'w (near first) =', ''.join(map(str, w)), 'steps', s, 'deep', deep)
            if shown < 2:
                _, _, _, rec = run(T, q, w, trace=True)
                for e in rec[:12]: print('   ', e)
                shown += 1
