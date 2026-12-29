"""Randomized closure check of a pattern set: sample configurations from each pattern
(stars expanded 0..4 times), take one step, report successors outside the set or halting."""
import sys, random, re
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-ab16f4cd3e7a881bc/decidability/docket4x2/counters3')
import audit

def parse_re(s):
    # returns AST: ('cat', [..]) | ('alt', [..]) | ('star', x) | ('lit', c) | ('any',)
    pos = 0
    def alt():
        nonlocal pos
        opts = [cat()]
        while pos < len(s) and s[pos] == '|':
            pos += 1; opts.append(cat())
        return ('alt', opts) if len(opts) > 1 else opts[0]
    def cat():
        nonlocal pos
        items = []
        while pos < len(s) and s[pos] not in '|)':
            if s[pos] == '(':
                pos += 1; x = alt(); assert s[pos] == ')'; pos += 1
            elif s[pos] == '.':
                pos += 1; x = ('any',)
            else:
                x = ('lit', s[pos]); pos += 1
            if pos < len(s) and s[pos] == '*':
                pos += 1; x = ('star', x)
            items.append(x)
        return ('cat', items)
    return alt()

def sample(ast, rng, mx=4):
    k = ast[0]
    if k == 'lit': return ast[1]
    if k == 'any': return rng.choice('01')
    if k == 'cat': return ''.join(sample(x, rng, mx) for x in ast[1])
    if k == 'alt': return sample(rng.choice(ast[1]), rng, mx)
    if k == 'star': return ''.join(sample(ast[1], rng, mx) for _ in range(rng.randint(0, mx)))

def main(spec, path, n=300, seed=1):
    T = audit.parse(spec)
    pats = audit.load(path)
    raw = [l.strip() for l in open(path) if l.strip() and not l.startswith('#')]
    rng = random.Random(seed)
    bad = {}
    for line in raw:
        st, rest = line.split(':', 1)
        i = rest.index('['); j = rest.index(']')
        L, H, R = parse_re(rest[:i]), rest[i+1:j], parse_re(rest[j+1:])
        for _ in range(n):
            q = 'ABCD'.index(rng.choice(st))
            l = sample(L, rng); r = sample(R, rng); h = rng.choice('01' if H == '.' else H)
            pad = 8
            tape = [0]*pad + [int(c) for c in l] + [int(h)] + [int(c) for c in r] + [0]*pad
            pos = pad + len(l)
            a = T[q, tape[pos]]
            if a is None:
                bad.setdefault(line, ('HALT', audit.show(q, tape, pos))); continue
            w, d, q2 = a
            tape[pos] = w; pos += d
            if not audit.member(pats, q2, tape, pos):
                bad.setdefault(line, ('OUT', audit.show(q, [*tape[:pos-d], 1-1 if False else tape[pos-d], *tape[pos-d+1:]], pos-d), '->', audit.show(q2, tape, pos)))
    for k, v in bad.items(): print(k, '  ', *v)
    print(len(bad), 'patterns with escapes')
if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
