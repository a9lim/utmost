import Decidability.M4N2.Crawlers.T18

/-!
Root of the Lake target `CrawlersBatch`: the crawlers of `(4, 2)`
(`decidability/targets/4x2-t18.md`), group T of `decidability/data/4x2-holes-left.tsv`. Their
non-halting runs grow without bound, so each is proved by a bound on the tape of its *halting*
runs, from an argument about the runs, turned into a decider by `Utmost/SpanBound.lean`.
- T18, `1LA0LB_0LC---_0RD0RA_1RC0RC`: from a canonical configuration a right pass reads the
  runs of 1s three cells at a time and a left pass writes tokens back onto them; the tape grows
  only at a last run of 2 or 1, the left pass keeps the parity of the last run, and a potential
  on it bounds every halting run to three cells more than its start.
The modules are in the repository, under `Decidability/M4N2/Crawlers/`; their theorems are listed
in `decidability/data/4x2-crawlers-proved.tsv`.
-/

#print axioms Decidability.M4N2.Crawlers.T18.decided
