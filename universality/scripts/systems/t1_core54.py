"""The first tied class (every marker is also a separator), suffix form, as computed by the
17-entry (5,4) core of design.md 2.2.  One cycle of the table against the formula, on random
programs and addresses.  The table has no stop, so a cycle ends when C leaves the left end."""
import random, sys
T = {}
def put(state, rows):
    for r in rows.split():
        s, rest = r.split('=')
        T[(state, s)] = (rest[0], rest[1], rest[2])
put('A', 'g=bLA c=XLA b=bLA X=cRB')
put('B', 'b=gRB X=cRB c=bLC g=gRE')
put('C', 'g=bLC c=XLC b=gRB X=cRD')
put('D', 'b=gRD X=cRD c=XLC')
put('E', 'b=gLA X=gRB')

def cycle_tm(program, data, steps=10**6):
    tape = dict(enumerate(program + data)); pos, state = len(program), 'E'
    for s in range(steps):
        if pos < 0: break
        sym = tape.get(pos, 'c')
        if (state, sym) not in T: return None
        w, d, n = T[(state, sym)]
        tape[pos] = w; pos += 1 if d == 'R' else -1; state = n
    else:
        return None
    cells = ''.join(tape.get(i, 'c') for i in range(0, max(tape) + 1))
    return cells[:len(program)], cells[len(program):], state

def t1_cycle(u, z, n):
    """u[0..K]: units right of delimiter 1, between delimiters, left of delimiter K.
    Returns (closed numbers appended, new open tail) for an address n <= K."""
    K = len(u) - 1
    if n == K:
        return [], z + 1 + u[K]
    return [z + 1 + u[n]] + [u[j] for j in range(n + 1, K)], u[K]

def battery(trials, seed):
    rng = random.Random(seed); done = 0
    for _ in range(trials):
        K = rng.randint(1, 5)
        u = [rng.randint(0, 3) for _ in range(K + 1)]
        program = ''.join('b' * u[j] + 'X' for j in range(K, 0, -1)) + 'b' * u[0]
        n = rng.randint(0, K); z = rng.randint(0, 3)
        rest = [rng.randint(0, 3) for _ in range(rng.randint(0, 2))]
        data = 'b' * n + 'X' + ''.join('b' * m + 'X' for m in rest) + 'b' * z
        out = cycle_tm(program, data)
        assert out is not None, (u, n, z)
        prog2, data2, state = out
        closed, tail = t1_cycle(u, z, n)
        want = 'b' * (n + 1) + ''.join('b' * m + 'X' for m in rest + closed) + 'b' * tail
        assert prog2 == program and data2 == want and state == 'C', (u, n, z, rest, prog2, data2, want)
        done += 1
    return done
if __name__ == '__main__':
    print('cycles agreeing with the formula:', battery(2000, 1) + battery(2000, 2))
