# The 17-entry (5,4) core of design.md 2.2, run on a small program, to read off
# the system it implements.  Symbols: c (blank), b, X, g.
SYM = 'cbXg'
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

def run(program, data, steps, stop_left=True):
    tape = dict(enumerate(program + data))
    pos, state = len(program), 'E'
    lo = 0
    log = []
    for s in range(steps):
        sym = tape.get(pos, 'c')
        if state == 'E':
            cells = ''.join(tape.get(i, 'c') for i in range(min(tape), max(tape) + 1))
            log.append((s, pos - min(tape), cells))
        if pos < -3 and stop_left:
            return log, ('ran off the left end', s, state)
        if (state, sym) not in T:
            return log, ('no entry', state, sym, s)
        w, d, n = T[(state, sym)]
        tape[pos] = w
        pos += 1 if d == 'R' else -1
        state = n
    return log, ('fuel', state)

def show(program, data, steps=200000):
    log, end = run(program, data, steps)
    print('program', program, ' data', data)
    for s, p, cells in log:
        print(f'  step {s:6d}  E at {p:3d}  {cells}')
    print('  end:', end)
    cells = log[-1][2] if log else ''

# program, read from the right: X_1 is the rightmost X.  u_0 = 1, u_1 = 2, u_2 = 0, u_3 = 3
show('bbbXXbbXb', 'bbXbXb')
show('bbbXXbbXb', 'bXbbbXb')

def final(program, data, steps=200000):
    tape = dict(enumerate(program + data)); pos, state = len(program), 'E'
    for s in range(steps):
        if pos < -1: break
        sym = tape.get(pos, 'c')
        w, d, n = T[(state, sym)]
        tape[pos] = w; pos += 1 if d == 'R' else -1; state = n
    cells = ''.join(tape.get(i, 'c') for i in range(0, max(tape) + 1))
    return cells[:len(program)], cells[len(program):]
print()
for prog, data in [('bbbXXbbXb', 'bbXbXb'), ('bbbXXbbXb', 'bXbbbXb'), ('bbXbbbXXbbXb', 'bXb'), ('bbXbbbXXbbXb', 'bbbXb')]:
    print(prog, data, '->', final(prog, data))
