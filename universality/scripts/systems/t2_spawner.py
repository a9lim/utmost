"""Second tied class, prefix form, with one real constant (a gap larger than sig[0]).
Prints the queue round by round: numbers above sig[0] are cells, the rest are pulses.
The big gap g sits between sig[k-1] and sig[k]; as an address it lies above sig[k], so its
own block contains it again and each round leaves one new cell behind the chain head."""
from t2_model import step_tokens, build

def rounds(sig, top, queue, z, n_rounds):
    prog = build(sig, top)
    for r in range(n_rounds):
        cells = [n for n in queue if n > sig[0]]
        print(f'round {r}: cells {cells}   (queue {queue}, tail {z})')
        new = []
        for n in queue:
            res = step_tokens(prog, n, z)
            if res is None:
                print('terminal at', n); return
            out, z = res
            new += out
        queue = new

if __name__ == '__main__':
    # separators after 6, 9, 13, 33, 36 units: gaps 3, 4, 20, 3; the gap 20 is the real constant
    sig = [6, 9, 13, 33, 36]
    rounds(sig, 40, [35, 3, 20, 4, 3], 6, 8)
