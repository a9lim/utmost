# M2: is F's type (when not E) the parity of the leading 00 tokens before the first token or leaf?
import sys, itertools
import m2
N = int(sys.argv[1])
def pred(x):
    m = 0
    while x[:2] == '00': x = x[2:]; m += 1
    return 'A' if m % 2 == 0 else 'D'
def main():
    tot = bad = esc = 0
    for n in range(1, N + 1):
        for p in itertools.product('01', repeat=n - 1):
            x = ''.join(p) + '1'
            t = m2.F(x)[0]
            if t == 'E': esc += 1; continue
            tot += 1
            if t != pred(x): bad += 1
    print('non-escaping', tot, 'mismatches', bad, 'escapes', esc)
m2.run(main)
