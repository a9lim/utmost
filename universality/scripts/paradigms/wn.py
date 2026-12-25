# Woods-Neary semi-weak machines, transcribed from FI 91 (2009) Tables 3.1, 4.1, 5.1.
# Symbols are strings; tape is a dict position -> symbol, default blank 'B'.
def table(rows, states):
    t = {}
    for sym, ents in rows.items():
        for st, e in zip(states, ents):
            if e is None: continue
            w, d, n = e
            t[(st, sym)] = (w, d, n)
    return t

U37 = table({
 '0': [('l','L','u1'), ('B','R','u2'), ('B','R','u3')],
 '1': [('l','L','u2'), ('z','R','u2'), ('z','R','u3')],
 'l': [('b','R','u1'), ('b','R','u2'), ('b','R','u3')],
 'o': [('l','L','u1'), ('l','L','u3'), ('b','R','u2')],   # o = slashed zero
 'z': [('b','R','u1'), ('1','L','u2'), ('b','R','u1')],
 'b': [('l','L','u1'), ('l','L','u2'), ('b','R','u3')],
 'B': [None,           ('0','L','u2'), ('1','L','u2')],
}, ['u1','u2','u3'])

U45 = table({
 '0': [('l','L','u1'), ('l','L','u2'), ('B','R','u3'), ('B','R','u4')],
 '1': [('B','R','u2'), ('1','L','u2'), ('1','R','u3'), ('1','R','u4')],
 'l': [('0','R','u2'), ('0','R','u1'), ('0','R','u4'), ('0','R','u3')],
 'B': [None,           ('0','L','u2'), ('0','L','u2'), ('1','L','u2')],
 's': [('0','L','u2'), ('l','L','u3'), None, None],        # s = slashed one
}, ['u1','u2','u3','u4'])

U213 = table({
 '0':  [('l','L','u1'),  ('0r','R','u2')],
 '1':  [('b','R','u2'),  ('1r','R','u2')],
 'B':  [None,            ('Bd','L','u2')],
 'Bd': [('B','L','u1'),  ('Bw','L','u2')],
 'Bw': [('0r','R','u2'), ('1r','R','u2')],
 'l':  [('b','R','u1'),  ('b','R','u2')],
 'b':  [('l','L','u1'),  ('l','L','u2')],
 'o':  [('l','L','u1'),  ('b','R','u1')],
 's':  [('l','L','u1'),  ('b','R','u2')],
 '0l': [('0r','R','u1'), ('0r','R','u2')],
 '1l': [('1r','R','u1'), ('1r','R','u2')],
 '0r': [('0','L','u1'),  ('0l','L','u2')],
 '1r': [('1','L','u1'),  ('1l','L','u2')],
}, ['u1','u2'])

def run(tab, left, right, state='u1', max_steps=10**6, trace=None, blank='B'):
    """left: list of symbols (leftmost first) placed left of head; right: list starting under head."""
    tape = {}
    for i, s in enumerate(left): tape[i - len(left)] = s
    for i, s in enumerate(right): tape[i] = s
    pos, st, steps = 0, state, 0
    while steps < max_steps:
        sym = tape.get(pos, blank)
        e = tab.get((st, sym))
        if trace: trace(steps, st, pos, tape)
        if e is None:
            return ('halt', st, sym, pos, tape, steps)
        w, d, n = e
        tape[pos] = w
        pos += 1 if d == 'R' else -1
        st = n; steps += 1
    return ('running', st, tape.get(pos, blank), pos, tape, steps)

def show(tape, pos=None, blank='B'):
    if not tape: return ''
    lo, hi = min(tape), max(tape)
    out = []
    for i in range(lo, hi + 1):
        s = tape.get(i, blank)
        out.append(('[%s]' % s) if i == pos else s)
    return ' '.join(out)

# cyclic tag reference
def cts(apps, word, steps):
    m = 0; w = list(word); hist = []
    for _ in range(steps):
        if not w: break
        x = w.pop(0)
        if x == 1: w += apps[m]
        m = (m + 1) % len(apps)
        hist.append(list(w))
    return hist

def enc37(apps, copies):
    out = []
    for a in apps:           # alpha_0 nearest the data: list is <a_{p-1}>...<a_0>, repeated
        code = ['z', 'o']
        for x in reversed(a):
            code += (['o', 'o'] if x == 0 else ['b', 'o'])
        out = code + out
    return out * copies

if __name__ == '__main__':
    apps = [[0,0],[1,0,1,0],[1,0]]
    word = [0,0,1,0,0,1,0]
    L = enc37(apps, 6)
    res = run(U37, L, [str(x) for x in word], max_steps=200000)
    print(res[0], res[1], res[2], 'steps', res[5])
    print(show(res[4]))
