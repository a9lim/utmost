# Binary tag systems as the intermediate model

Started 2026-12-28. Lane: can a standard UTM at an open cell (`(12, 2)`,
`(7, 3)`, `(4, 4)`, `(3, 7)`, `(2, 12)`) be built on a *binary tag system*
(two letters `b`, `c`, rules `b -> b`, `c -> u`, deletion number `d`), and
what does it cost against the walls of [`12x2.md`](12x2.md),
[`12x2-2x12-ideas.md`](12x2-2x12-ideas.md), [`2x12-parity.md`](2x12-parity.md),
[`grill/recut-2x12.md`](grill/recut-2x12.md)? Paradigms note
[`paradigms/README.md`](paradigms/README.md) §6 item 3.

Marks: **[ran]** run here, **[hand]** argued by hand, **[read]** read in a
source, **[open]** not settled, **[dead]** a design that broke, with the
point where it broke.

Scripts: [`scripts/bintag/`](scripts/bintag/).

## 0. Log

- Read Neary, STACS 2015 (LIPIcs 30, 649–661) and Halava–Salo,
  arXiv:2612.09469v2 (2026-12-06), both converted with `pymupdf4llm`.

## 1. The two sources **[read]**

**Neary 2015.** Alphabet `{b, c}`, rules `b -> b`, `c -> u`, deletion
`beta = 4p` for a cyclic tag program of `p` appendants (`10p` in the
halting version, Lemma 9). `|u| = beta * s` with `s >= 5 max(p, r)` (`r`
the longest appendant). Data bits are *objects* `<0> = bbubb`,
`<1> = bbbub`, garbage `<e> = bubbb`, all of length `beta s + 4`, so each
has shift change `beta - 4`: the *shift* with which an object is entered,
`(beta - 4m) mod beta`, is the cyclic tag program counter `m`. The `b`s in
front of the `u` inside an object pick which *track* (residue class mod
`beta`) of `u` is read, so the data bit is a phase too. `u` is the whole
cyclic program, laid out by tracks. Garbage grows exponentially.

**Halava–Salo 2026.** The same shape (`R(b) = b`, `R(c) = P = Ub`) with
`d = 24p`, `|P| = s d`, two equal-length variants of every token so that
one `c` can be kept off a forbidden residue class (the *guard*
`P[k-1] = c`, `P[jk-1] = b`, `k = d - 1`), which forces every PCP(4) match
to open in the intended place. All words have length `= 1 mod k` and end
in `b`, so the only halting word is `b`. Their worked example (a two-state
scanner) has `d = 5808` and `|P| = 2,498,534,041,344`. The guard is
for PCP and buys nothing on a tape.
