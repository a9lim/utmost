"""PQ54 without its delete state E: all 32 choices of the gap entry (B, x).
For each, 200 random programs and queues, up to 30 commands: does the count
of bit cells (register plus queue) ever drop? Prints (shrinks, runaways).
Section 4.1 of register-transfer.md."""
import sys, random
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lab54arch'))
import idq2
rows = ['1LD1LA2LB3LA', '1LA2LB1LA{}', '0LA1RC2RD3RC', '1RD2RC1RD3RC']
res = {}
for w in '0123':
    for d in 'LR':
        for s in 'ABCD':
            bx = w + d + s
            spec = '_'.join([rows[0], rows[1].format(bx), rows[2], rows[3]])
            tab = idq2.parse(spec)
            rng = random.Random(7)
            shrink = loops = 0
            for _ in range(200):
                prog = idq2.random_prog(rng, rng.randint(2, 12))
                q = [rng.randint(0, 1) for _ in range(rng.randint(1, 8))]
                tape, right = idq2.build(prog, q)
                head, state = right, 2
                bits = sum(1 for v in tape if v in (1, 2))
                for _ in range(30):
                    r = idq2.step_until_turn(tab, tape, head, right, state, 20000)
                    if isinstance(r[0], str):
                        loops += 1
                        break
                    tape, head, right, state = r[0], r[1], r[2], r[3]
                    nb = sum(1 for v in tape if v in (1, 2))
                    if nb < bits:
                        shrink += 1
                        break
                    bits = nb
            res[bx] = (shrink, loops)
for k, v in res.items():
    print(k, v)
