"""Random small composites behind Cook's gun: settle, then look for the
gun-frame period (in gun periods) of the window holding gun + payload.
Anything other than 1 or 2 is a gun-frame oscillator (a frequency
divider, Gemini's suggestion); 'none' means something is still moving.

python3 -I cycscan.py seed N settle NP
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gunarr

NAMES = ['Ebar', 'E1', 'E2', 'E3', 'F', 'C1', 'C2', 'C3', 'D1', 'D2', 'G1']


def cycle(payload, settle, NP):
    T = settle + 77 * NP
    row, lead = gunarr.build(payload, T)
    W = len(row)
    x = int(row, 2)
    span = sum(it[1] for it in payload) + 60 * len(payload) + 1500
    wins = []
    for t in range(T + 1):
        if t >= settle and (t - settle) % 77 == 0:
            Wt = max(W, x.bit_length())
            off = Wt - W
            k = (t - settle) // 77
            lo = int(round(-20 * settle / 77)) - 20 * k - 40
            s = format(x, '0%db' % Wt)
            a0 = lo + lead + off
            wins.append(s[a0:a0 + span])
        x = gunarr.step(x)
    for p in range(1, NP // 2):
        if all(wins[i] == wins[i + p] for i in range(NP - p)):
            return p, wins[-1]
    return None, wins[-1]


if __name__ == '__main__':
    seed, N, settle, NP = (int(a) for a in sys.argv[1:5])
    rng = random.Random(seed)
    for n in range(N):
        k = rng.choice([2, 2, 3])
        payload = [(rng.randrange(42), rng.randrange(150, 400), rng.choice(NAMES))]
        for _ in range(k - 1):
            payload.append((rng.randrange(42), rng.randrange(14, 160), rng.choice(NAMES)))
        try:
            p, w = cycle(payload, settle, NP)
        except Exception as e:
            print('ERR', payload, e, flush=True)
            continue
        print(p, payload, w.count('1'), flush=True)
