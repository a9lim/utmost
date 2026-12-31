import Decidability.M4N2.Narrow.N34Decided

/-!
Root of the Lake target `Growing34`: two holes of `(4, 2)` from the narrow survey's growing tier
(`decidability/targets/4x2-growing.md` §9, §12–19). `N34` reduces #34
`---1LB_1LC1RD_1RD0LD_1LA0RB` to one statement, that every left-end visit `B:[0]110…` halts or
reaches the closed set (`machine_decided_of_exempt`: a closed set and a 12-level rank with those
visits exempt). `N28` decides #28 `---1LB_1LC1RD_1RA0LD_1LA0RB` from any decider of #34
(`decided_of`): the two tables differ only at `C` on 0, where #28 takes three steps to #34's
one. `N34Scan` proves the nested scans terminate. `N34Decided` closes the left-end visits and
gives both deciders, also checked by `Narrow2Batch`.
-/

#print axioms Decidability.M4N2.Narrow.N34.machine_decided_of_exempt
#print axioms Decidability.M4N2.Narrow.N34.code_eq
#print axioms Decidability.M4N2.Narrow.N28.decided_of
#print axioms Decidability.M4N2.Narrow.N28.code_eq
#print axioms Decidability.M4N2.Narrow.N34.decided
#print axioms Decidability.M4N2.Narrow.N28.decided
