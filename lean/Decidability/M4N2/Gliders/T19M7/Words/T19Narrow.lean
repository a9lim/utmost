import Decidability.M4N2.Gliders.T19M7.Words.T19Small

/-!
# Narrowing the original T19 tests

In the notation of Scan.T19Tests, fix m = 1 and j = 0 in both tests.
-/

namespace Decidability.M4N2.Gliders.Scan.T19

open Utmost

def Narrow : Prop :=
  ∀ n i t, OddTail t → ∀ k,
    Depth (k+1) (core n 1 (odd i (odd 0 t))) ∧ Extra k (core n 1 (odd i (odd 0 t)))

namespace Narrow

open Power Power.Difference Power.Difference.Small

variable {x y w v : Word} {k : Nat}

theorem crossing (h : H (chunk 0 x) y) : ∃ t, y = chunk 0 t ∧ T (e x) (some (e t)) := by
  cases h with
  | d a => exact ⟨_,rfl,encode (show J x (some _) from readPair (evidence a))⟩
  | a a =>
    obtain ⟨t,rfl,j⟩ := readPair (evidence a)
    exact ⟨_,rfl,encode j⟩

theorem stop (h : Run (chunk 0 x) .done) : T (e x) none :=
  encode (show J x none from readPair (evidence h))

theorem depth (h : Depth k (chunk 0 x)) : Power.Difference.Small.D k (e x) := by
  induction k generalizing x with
  | zero => exact ⟨_,.nil _⟩
  | succ k ih =>
    rcases h with d | ⟨_,a,q⟩
    · exact ⟨_,.halt _ (stop d)⟩
    obtain ⟨t,rfl,b⟩ := crossing a
    exact d_more b (ih q)

theorem extra (h : Extra k (chunk 0 x)) : E k (e x) := by
  rcases h with d | ⟨_,a,q⟩
  · exact .inl (stop d)
  obtain ⟨t,rfl,b⟩ := crossing a
  exact .inr ⟨_,b,depth (x := I :: t) q⟩

abbrev body (s i : Nat) (t : Word) : Word :=
  put I (2*s+1) (even 1 (odd i (odd 0 t)))

theorem translate (s i a : Nat) (g : e w = I :: v) :
    e (body s i (put I (2*a+1) w)) = special s i (gap (2*a) v) := by
  rw [body,e,repeatBit]
  change put O (2*s+1) (e (even 1 (odd i (odd 0 (put I (2*a+1) w))))) = _
  rw [e_base,odd_edges,odd_edges,e,repeatBit]
  change put O (2*s+1) (I :: odd 1 (I :: gap (2*i)
    (I :: gap 0 (put O (2*a+1) (e w))))) = _
  rw [g]
  rfl

theorem boundary (h : Narrow) : Boundary := by
  intro s i a v p n
  obtain ⟨w,g,q⟩ : ∃ w, e w = I :: v ∧ (w = [] ∨ ∃ t, w = O :: t) := by
    rcases read p with rfl | ⟨w,rfl⟩
    · exact ⟨[],rfl,.inl rfl⟩
    · exact ⟨O :: w,rfl,.inr ⟨w,rfl⟩⟩
  let t := put I (2*a+1) w
  have b : OddTail t := ⟨a,w,rfl,q⟩
  obtain ⟨d,r⟩ := h s i t b n
  rw [← translate s i a g]
  exact ⟨depth (x := body s i t) d, extra (x := body s i t) r⟩

end Narrow

theorem narrow_iff : Narrow ↔ Total .t19 := by
  refine ⟨fun h => Power.Difference.Small.boundary_iff.mp h.boundary,?_⟩
  intro t n i v p k
  have h := tests_of_total t
  exact ⟨h.depth n 1 i 0 v p k, h.extra n i 0 v p k⟩

theorem decided_of_narrow (h : Narrow) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (narrow_iff.mp h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan.T19
