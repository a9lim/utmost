"""Evaluate one register reader under the rules of readers.c (section 1 of
../../12x2-reader.md), with any number of states, for controls.

    python3 evalreader.py

A reader is a dict state -> (entry on 0, entry on 1), entries 'wDn' with
n a reader state or an exit: 'a' push into A off the delimiter, 'd' pop
into D off the delimiter, 'b' push into B onto the delimiter (holding 0).
The walk is L0 = 0LM, L1 = 1LL, M1 = 1LL and M0 = the turn (mode 0), or the
(13, 2)'s M0 = 1LF with F1 = 1LL and F0 the turn (mode 1).
"""

DELTA = 160
K, T0 = 22, 8


def run(reader, turn, mode, r):
    t = {}
    for i, b in enumerate(r):
        t[DELTA - len(r) + i] = b
    lo = DELTA - len(r)
    seq = []
    for c in range(K):
        head, st, steps = DELTA + 1, 'L', 0
        budget = 12 * (DELTA - lo + 4) + 60
        while True:
            if head < 4:
                return None
            if st not in 'LMF' and head > DELTA:
                return None
            s = t.get(head, 1 if head > DELTA else 0)
            if st == 'L':
                e = '1LL' if s else '0LM'
            elif st == 'M':
                e = '1LL' if s else (turn if mode == 0 else '1LF')
            elif st == 'F':
                e = '1LL' if s else turn
            else:
                e = reader[st][s]
            w, d, n = int(e[0]), e[1], e[2]
            t[head] = w
            if w and head < lo:
                lo = head
            head += 1 if d == 'R' else -1
            if n in 'abd':
                if n == 'b':
                    if head != DELTA or t.get(DELTA, 0) != 0:
                        return None
                elif head != DELTA + 1:
                    return None
                seq.append(1 if n == 'd' else 0)
                break
            st = n
            steps += 1
            if steps > budget:
                return None
    return seq


def word(seq, n):
    if any(seq[i] != seq[i + n] for i in range(T0, K - n)):
        return None
    return tuple(seq[T0:T0 + n])


def evaluate(name, reader, turn, mode, maxlen=10):
    ok = 0
    words = {3: set(), 4: set(), 5: set()}
    for length in range(1, maxlen + 1):
        for v in range(1 << (length - 1), 1 << length):
            r = [(v >> (length - 1 - i)) & 1 for i in range(length)]
            seq = run(reader, turn, mode, r)
            if seq is None:
                continue
            ok += 1
            for n in words:
                w = word(seq, n)
                if w is not None:
                    words[n].add(w)
    print(f'{name}: {ok} registers run 22 cycles; period 3 {len(words[3])}/8, '
          f'period 4 {len(words[4])}/16, period 5 {len(words[5])}/32')


AIS = {'U': ('0Ra', '1RV'), 'V': ('0RU', '1RW'), 'W': ('0Rd', '1RX'), 'X': ('1RW', '0RU')}

if __name__ == '__main__':
    evaluate("ais523's reader, (13, 2)'s walk with F1 = 1LL (mode 1)", AIS, '0RU', 1)
    evaluate("ais523's reader, bare walk, turn M0 = 0RV (mode 0)", AIS, '0RV', 0)
    z = dict(AIS, U=('0LZ', '1RV'), Z=('1Rb', '1LL'))
    evaluate("ais523's reader + sep12's step back Z0 = 1RB (five states), bare walk, M0 = 0RV", z, '0RV', 0)
