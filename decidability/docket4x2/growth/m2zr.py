# print the tape at nest/land events as zero-run lengths (single 1s shown as '|', runs of k>=2 ones as '[k]')
import sys
from m2tape import run, Tape
def enc(T, lo=-2):
    hi = T.far()
    out = []; i = lo; z = 0
    while i <= hi:
        if T.g(i) == 0:
            z += 1; i += 1; continue
        k = 0
        while i <= hi and T.g(i) == 1:
            k += 1; i += 1
        out.append(str(z) + ('' if k == 1 else '[%d]' % k)); z = 0
    return ' '.join(out)
x = [int(c) for c in sys.argv[1].replace('.', '0')]
def hook(e, q, T, d):
    if e in ('land', 'nest', 'leaf10', 'leaf11', 'drop', 'esc'):
        print('%-6s q=%3d  f=%3d  %s' % (e, q, T.far(), enc(T)))
print('start          ', enc(Tape(x)))
r, T = run(x, hook)
print(r, enc(T))
