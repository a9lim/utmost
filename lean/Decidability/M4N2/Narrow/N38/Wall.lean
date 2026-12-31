import Decidability.M4N2.Narrow.N38.Pair

/-!
# The paired iteration at the blank left edge

The 27-step drift is a fixed prefix even after one return. Pairing
returns therefore preserves accessibility in both directions.
-/

namespace Decidability.M4N2.Narrow.N38

open Decidability.M4N2.BDScan Variant Tag Mode Utmost

def Jump (z x : Word) : Prop := glide swap x = false ∧ W x go z

theorem jump_sound {x z} (h : Jump z x) :
    Reaches (machine swap) (out b x []) (out b z []) := by
  obtain ⟨y,f,g⟩ := paired.mp h.2
  exact (next_sound ⟨h.1,f⟩).trans ((start _ _ []).trans (sound g _))

theorem fixed (x) : Eval swap (key x) b (key (O :: x)) :=
  .nested .one (.nested .one (.pair (.nested .hit .one)))

theorem fixed_after {x y} (h : glide swap x = true) (g : Eval swap x b y) :
    glide swap y = true := by
  unfold glide at h
  split at h
  · rw [(unique g (fixed _)).2]
    rfl
  · contradiction

theorem accPair {x} (h : Acc (Next swap) x) : Acc Jump x := by
  suffices Acc Jump x ∧ (∀ y, Next swap y x → Acc Jump y) from this.1
  induction h with
  | intro x _ ih =>
    refine ⟨?_,fun y f => (ih y f).1⟩
    constructor
    intro z f
    obtain ⟨y,g,t⟩ := paired.mp f.2
    cases e : glide swap y with
    | false =>
      exact (ih y ⟨f.1,g⟩).2 z ⟨e,t⟩
    | true =>
      constructor
      intro _ k
      exact False.elim (Bool.false_ne_true (k.1.symm.trans (fixed_after e t)))

theorem unpair {x} (h : Acc Jump x) : Acc (Next swap) x := by
  induction h with
  | intro x _ ih =>
    constructor
    intro y f
    constructor
    intro z g
    exact ih _ ⟨f.1,paired.mpr ⟨_,f.2,g.2⟩⟩

inductive Blocks : Word → Prop where
  | endBlock {x} : Blocks (C x)
  | zeros {x} : Blocks x → Blocks (P x)
  | ones {x} : Blocks x → Blocks (H x)

theorem pushed {x} (t) (h : Blocks x) : Blocks (push t x) := by
  cases t with
  | go => exact h
  | high => exact .ones h
  | low => exact .zeros h

theorem blocks {x t y} (h : W x t y) : Blocks y := by
  induction h with
  | hit | emit => exact .endBlock
  | wait _ ih => exact ih
  | one _ ih | call _ _ _ ih => exact pushed _ ih

def BlockTermination := ∀ x, Blocks x → Acc Jump x

theorem block_iff : BlockTermination ↔ Remaining swap := by
  constructor
  · intro h x
    apply unpair
    constructor
    exact fun _ p => h _ (blocks p.2)
  exact fun h x _ => accPair (h x)

theorem decided_of_blocks (h : BlockTermination) :
    MachineDecidedBy (TM.ofCode 4 2 263038418) (decider (block_iff.mp h)) :=
  decided38 _

end Decidability.M4N2.Narrow.N38
