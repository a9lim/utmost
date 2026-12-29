import Decidability.M4N2.Narrow.N28

/-!
Root of the Lake target `Growing34`: two holes of `(4, 2)` from the narrow survey's growing tier
(`decidability/targets/4x2-growing.md` §9, §12–18), not yet decided. `N34` reduces #34
`---1LB_1LC1RD_1RD0LD_1LA0RB` to one statement, that every left-end visit `B:[0]110…` halts or
reaches the closed set (`machine_decided_of_exempt`: a closed set and a 12-level rank with those
visits exempt). `N28` decides #28 `---1LB_1LC1RD_1RA0LD_1LA0RB` from any decider of #34
(`decided_of`): the two tables differ only at `C` on 0, where #28 takes three steps to #34's
one. Neither machine is in a proved TSV yet; once `hE` of `N34` is proved, both are decided and
belong with the other growing holes in `Narrow2Batch`.
-/

#print axioms Decidability.M4N2.Narrow.N34.machine_decided_of_exempt
#print axioms Decidability.M4N2.Narrow.N34.code_eq
#print axioms Decidability.M4N2.Narrow.N28.decided_of
#print axioms Decidability.M4N2.Narrow.N28.code_eq
