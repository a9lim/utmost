"""Frame simulator that logs every write to cells in [lo, hi] with the stack. usage: watch.py WORD lo hi"""
import sys
sys.setrecursionlimit(100000)
w = sys.argv[1]; lo = int(sys.argv[2]); hi = int(sys.argv[3])
T = [int(c) for c in w] + [0] * 100
stack = []
def show(tag):
    print('%-28s %s   %s' % (tag, ''.join(map(str, T[lo:hi+1])), ' '.join('%d:%d' % tuple(x) for x in stack)))
def setc(i, v, tag):
    if T[i] != v:
        T[i] = v
        if lo <= i <= hi: show(tag + ' @%d' % i)
def far():
    i = len(T) - 1
    while i >= 0 and T[i] == 0: i -= 1
    return i
def call(s):
    q = s
    while T[q] == 0: q += 1
    fr = [s, q]; stack.append(fr)
    while True:
        fr[1] = q
        if T[q + 1] == 0:
            setc(q, 0, 'base%s q=%d' % ('(HIT)' if q == far() else '', q)); setc(q + 1, 1, 'base q=%d' % q); break
        setc(q + 1, 0, 'frame q=%d' % q)
        r = call(q + 2)
        if r == 'B': setc(q, 0, 'B-end q=%d' % q); setc(q + 1, 1, 'B-end q=%d' % q); break
        if r == 'C': setc(q, 0, 'C q=%d' % q); setc(q + 1, 1, 'C q=%d' % q); q += 1; continue
        setc(q, 0, 'D q=%d' % q); setc(q + 1, 0, 'D q=%d' % q); q += 3
    stack.pop()
    for i in range(s, q - 1): setc(i, 1, 'ret s=%d qm=%d' % (s, q))
    if q > s: setc(q - 1, 0, 'ret s=%d qm=%d' % (s, q))
    d = q - s
    return 'D' if d == 0 else ('B' if d % 2 else 'C')
show('start')
print(call(0))
