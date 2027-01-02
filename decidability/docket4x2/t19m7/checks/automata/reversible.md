# T19. No scalar additive rank for reversible tables of any size

Suppose a deterministic automaton reads each word from one end. Each bit
acts by a permutation on its finite set of states. It sums signed real
transition weights and a final weight. Write S for this score. We require
strict descent along the nested calls. All words used below start and end
in 1. The calls have odd leading runs on both sides.

Pick a common positive even multiple T of the two permutation orders.
Let f(q) and g(q) be the costs of reading T ones and T zeros from q,
respectively. Both blocks return to q. Thus inserting N such blocks adds
exactly N times the corresponding cost and leaves the rest of the run
unchanged, including the final weight.

## A two-call comparison in both directions

Write D = 111001. For every L = NT with N positive there are two successive
second calls

    111 00 1^(L+1)   →   111 0^(L+2) 1   →   1^(L+3) 00 1.

The first word is D followed by L ones. The third is D with L ones added
to its initial run. All three are distinct from the direct stopping word D.
The end words reduce to D on removing the inserted blocks. Their scores
differ only by the two block costs, so the first cost must be greater.

## Reading from the left

Let s be the initial state, and sD the state after D. The two-call comparison
requires f(sD) > f(s). Choose an integer J at least two such that reading
D^J brings s back to s. Two first calls remove a leading D from D^j 1^L
for each j ≥ 2. They remove 11, then 1001. Consequently

    S(D^J) + N f(s)   >   S(D) + N f(sD)

for every N. This contradicts the strict inequality between the rates.

## Reading from the right

Use only reachable states. On functions of a state, let A be precomposition
by the 1 transition and B precomposition by the 0 transition. Thus ABf at q
means f evaluated after reading 1 then 0 from q. We have Af = f and Bg = g.
Both operators permute the coordinates.

Consider the following genuine second calls, with m,r nonnegative and t
an arbitrary suffix ending in 1. They follow from the even base case and
one additional nested calculation, respectively.

    P   111 0^(2m+2) 1^(2r+1) 0 t  →  1^(2m+3) 0^(2r+2) 1 t
    Q   111 0^(2m+1) 11 0 1^(2r+1) 0 t  →  1^(2m+3) 00 1 0^(2r+1) 1 t

Reading t in reverse can lead to any reachable state. In fact one can
start with T ones, then read an arbitrary word. In P first increase 2r
by NT, then in separate comparisons increase 2m by NT in P and Q.
Strict descent for arbitrarily large N implies the following pointwise
inequalities between coefficients of N.

    B f                    ≥ A g
    B A^(2r+1) g           ≥ A B^(2r+2) f
    B A^(2r+1) B A² g      ≥ A B^(2r+1) A B² f

The first line gives sum f ≥ sum g and the second gives sum g ≥ sum f.
Every line therefore holds with equality in each coordinate. The identities
are periodic in r, so they also hold at negative integral r. Only r equal
to 0, −1, −2 will be used. Negative indices stand for nonnegative residues
in these identities. The actual calls always have finite positive lengths.

The first identity and the second at r = 0 give A B² f = B² f.
The second at r = −1 gives B A⁻¹ g = f, so A B⁻¹ f = g.
Put X = A² g. The last identity at r = −1 and −2 now gives

    B A⁻¹ B X = X
    B A⁻³ B X = g.

Since Bg = g, the second yields B X = A³ g. Substitution in the first
gives B X = X. Thus A³ g = A² g, hence Ag = g. From Bf = Ag = g = Bg
we obtain f = g. In particular Af = Bf = f. The insertion costs from the
two-call comparison are identical, which contradicts strict descent.

## Verification and scope

In the Lean package run

    lake build Decidability.M4N2.Gliders.T19M7.Words.Permutation

[Permutation.lean](../../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/Permutation.lean) checks the two call families, the two-call comparison as a pair
of recursive payloads, and the operator algebra from the five equalities.
The argument by growth in N and summation over states is given above.
Only a scalar real score is excluded here. In a lexicographic score an
earlier component may dominate every multiple of a later one.
