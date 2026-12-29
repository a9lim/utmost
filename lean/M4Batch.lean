import Decidability.M4N2.Counters.M4

/-!
Root of the Lake target `M4Batch`: the (4, 2) hole M4, `0LA1LB_1RC0LA_1RB0RD_0RB---`, one of the
S-counters (`decidability/targets/4x2-m4.md`). For now it holds the left-exempt rank over evtc's
closed set (the left escape and the glider), so `machine_decided_of_exempt` decides M4 given its
`hE`, that every left visit ends, escapes or becomes the glider; `hE` is open. The module is in
the repository, under `Decidability/M4N2/Counters/`.
-/

#print axioms Decidability.M4N2.Counters.M4.machine_decided_of_exempt
