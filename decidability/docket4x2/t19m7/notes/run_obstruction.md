# T19. Local scores on recursive calls

[Overview](../README.md) · Run commands from [checks](../checks/).

Run `python3 run_obstruction.py`. The checker uses
`pattern_obstruction.py` for H and verifies the TSV certificates using
integers. No numerical solver is needed for verification.

All statements concern the full recursive call graph. Each row represents
a genuine edge from H(1 0^k 1 v) to H(v) or H(tail(H(v))) with v starting
in an odd run of ones. The call graph includes evaluations that eventually
reach a stop. A ranking on a restricted subset, on groups of steps, or on
states with additional information is a separate question.

## Strict and lexicographic descent

A feature vector counts overlapping factors, with optional left and right
end markers. Its alphabet can consist of bits, exact runs (bit, length),
or runs whose lengths below d are exact and whose other lengths are
distinguished by parity. Counts of all factors of length k with k−1
markers on either side determine all shorter counts. Each occurrence
of a shorter interior factor has a unique right extension to length k
in the padded word. Marked factors also record the boundary data.

Write D for child counts minus parent counts. The strict obstruction is
a positive integer combination of rows with sum D = 0. No linear score
decreases strictly on every row. If a first component is nonincreasing,
it has to tie on every row by the same sum. Induct on the components to
exclude any lexicographic tuple of linear scores on those features.

The following combinations have zero total change.

* `run_exact4.tsv` covers four consecutive runs, keeping their full lengths.
* `run_short6.tsv` covers six runs with d = 3, plus total counts of each bit.
* `run_mix_7_4.tsv` covers seven bits and four exact runs simultaneously.
* `run_mix_8_3.tsv` covers eight bits and three exact runs simultaneously.

A short obstruction to any function of the entire run parity sequence
and bit totals is 11100111 → 11100001 → 11111001. The first and last
words have parity signature odd/even/odd and six ones, two zeros.

## Nonincreasing scores

Suppose a score is bounded below on words, is a linear combination of
factor counts through width k, and never increases on recursive edges.
Rewrite it using exactly length k and end corrections. Consider the
graph of overlapping (k−1)-bit contexts. Each k-bit pattern is an edge
from its prefix to its suffix, weighted by its coefficient. Any negative
cycle could be repeated inside a word with fixed ends to give arbitrarily
negative scores. Thus every cycle has nonnegative weight.

`run_weak_bits10.tsv` covers 541 edges. Its combined D vanishes on all
end corrections and gives the same strictly positive count on each of
the 1,024 binary words of length ten. Nonincrease forces the sum of all
edge weights to be nonpositive. This graph has equal indegree and
outdegree at every vertex, so its edges partition into cycles. Any
chosen simple cycle can be taken first. Thus every cycle has weight
zero. Path weight depends only on the two endpoint vertices, as can be
seen by closing paths with the same return path. On words of length at
least nine the score is a sum of a function of the first nine bits
and a function of the last nine. Shorter words can have individual
scores. Such a score is bounded above as well.

`run_lex_10_3.tsv` balances those two boundary distributions, including
short words, and all exact run triples. This excludes a bounded-below
ten-bit score first and an exact run triple score second, with strict
lexicographic descent on all calls.

The same cycle argument applies to the alternating run alphabet.
`run_weak_k_d.tsv` has positive gain c per legal k-run pattern and
5000c extra copies of each bit, with zero boundary differences. The
checker covers (k,d) = (5,1), (4,2), (3,4). The score may include
coefficients a,b on the raw counts of zeros and ones. Both coefficients
must be nonnegative since any one long run can grow by two without
changing its label. Assign each label its minimum length. For either
bit, the total of these lengths in first position over all legal
k-run patterns is L = (1 + ... + (d+1)) (d+1)^(k−1) < 5000.
The sum S of edge weights including these minimum lengths is nonnegative
by the cycle argument. Nonincrease gives S + (5000−L)(a+b) ≤ 0.
Thus a=b=0 and every cycle again has weight zero. Only boundary
information remains.

## How to search for these witnesses

Generate pairs of words from recursive calls. Form a sparse matrix
with one D per row. For strict obstructions solve for nonnegative
multiplicities with zero weighted sum and multiplicities summing to
one. For weak obstructions prescribe the indicated positive interior
counts and zero change on the boundary. Extract the nonzero support
of a linear programming solution, solve the dependencies again with
exact integer or rational arithmetic, and clear denominators. Only
the resulting integer identities are used here.
