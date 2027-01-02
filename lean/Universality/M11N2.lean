import Universality.Paired

/-!
# The eleven-state binary parity queue

The paired register and the writer are verified in `Universality.Paired`.
If a delete finds the queue empty, the first subsequent sample halts.
The program must therefore contain at least one sample.
-/

namespace Utmost.M11N2

open List
open M7N3 (Queue)
local instance : Paired.Style := .eleven

abbrev next := Paired.next
abbrev token := Paired.token
abbrev input := Paired.input
abbrev atCommand := Paired.atCommand

theorem lift {α : Type} {f : α → Option α} {R : α → Queue → Prop}
    (d : Nat) (sim : Opt.Simulates f next R) (nonempty : ∀ a z, R a z → z.1 ≠ []) :
    Opt.Simulates f machine.ostep (fun a c => ∃ s, R a s ∧ atCommand d s c) :=
  Paired.lift d sim nonempty

theorem halts_iff {α : Type} {f : α → Option α} {R : α → Queue → Prop}
    {a : α} {cs w : List Bool} {d : Nat} (sim : Opt.Simulates f next R)
    (nonempty : ∀ a z, R a z → z.1 ≠ []) (hs : R a (cs,w))
    (hl : cs.length = 2^d) (hw : Paired.Good w) (hq : false ∈ cs) :
    HaltsFrom machine 0 (Tape.ofList (input cs w)) ↔ Opt.Halts f a :=
  Paired.halts_iff sim nonempty hs hl hw (.inr hq)

/-- Q and fifteen deletes on data 110101 visit all 22 entries. -/
example : input (false :: replicate 15 true) [false,false,true,false,true,false] =
    [0,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,0,1,0,1] := by
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
example :
    let c := Config.running (m := 11) (n := 2) 0 (Tape.ofList
      [0,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,0,1,0,1])
    (run machine 1728 c).isHalted = false ∧ (run machine 1729 c).isHalted = true := by
  exact ⟨rfl,rfl⟩

end Utmost.M11N2
