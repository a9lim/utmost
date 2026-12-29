import sys, pickle, re, collections
S = pickle.load(open(sys.argv[1], 'rb'))
L = int(sys.argv[2])
pat = re.compile(r'^((?:100)*)(1*)00((?:10)*)(.*)$')
tri = collections.defaultdict(set); other = []
for t in S:
    if len(t) > L: continue
    s = ''.join(map(str, reversed(t)))
    m = pat.match(s)
    if not m: other.append(s); continue
    a, b, c, top = len(m.group(1)) // 3, len(m.group(2)), len(m.group(3)) // 2, m.group(4)
    tri[(b, c)].add(top)
print('unparsed', len(other), sorted(other, key=len)[:40])
for (b, c) in sorted(tri):
    print(b, c, sorted(tri[(b, c)], key=lambda x: (len(x), x)))
