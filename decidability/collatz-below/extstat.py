"""Like extend.py, but also tallies at which test each core's extension
search dies (the test of the deepest failure is not tracked; this counts
schain's 'fails by test' totals). TESTS and OFFSET in the environment are passed on; BLANK=1 sets
schain's blankstart.
usage: python extstat.py CORES m N SCHAIN"""
import sys, subprocess, collections, os
cores, m, N, exe = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
tally = collections.Counter(); seen = set(); done = 0
for line in open(cores):
    c = line.strip()
    rows = c.split("_"); rows += ["---" * 2] * (m - len(rows))
    out = subprocess.run([exe, str(m), "2", N, os.environ.get("BLANK", "0"), "6", "200", "_".join(rows)],
                         capture_output=True, text=True, env=os.environ)
    for t in out.stdout.split():
        if t not in seen:
            seen.add(t); print(t, "core", c, flush=True)
    for l in out.stderr.splitlines():
        if l.startswith("fails by test"):
            for w in l.split(":", 1)[1].split():
                a, b = w.split(":"); tally[int(a)] += int(b)
    done += 1
print("cores", done, "passing", len(seen), "fails by test", sorted(tally.items()), file=sys.stderr)
