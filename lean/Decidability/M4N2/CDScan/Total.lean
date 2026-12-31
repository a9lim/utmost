import Decidability.M4N2.CDScan.Tape

/-!
# Termination of a scan and of arbitrary starts

The parameter g recognizes nonhalting configurations at the
blank left edge. The decider runs until a halt, the blank
rightward walk, or one of the recognized configurations.
-/

namespace Decidability.M4N2.CDScan

open Variant Out Utmost

abbrev Test := Word → Bool
def Sound (v : Variant) (g : Test) := ∀ x, g x = true → ¬ Halts (machine v) (wall x)

def avoid (g : Test) (q : Fin 4) (t : Tape 2) : Bool :=
  match q.val, t.head.val, t.left, t.right with
  | 3, 0, _, [] => true
  | 2, 0, [], i :: x => i == O && g x
  | _, _, _, _ => false

abbrev Settles (v g k) := Rank.Reaches (machine v) (stopAt (avoid g)) k

theorem walks (v l) : ¬ Halts (machine v) (scan [] l) := by
  rintro ⟨k,h⟩
  induction k using Nat.strongRecOn generalizing l with
  | _ k prev =>
    match k with
    | 0 | 1 => cases h
    | k + 2 => exact prev k (by omega) (I :: O :: l) h

theorem avoid_sound {v g} (h : Sound v g) (q t) :
    avoid g q t = true → ¬ HaltsFrom (machine v) q t := by
  obtain ⟨l,i,r⟩ := t
  intro p
  simp only [avoid] at p
  split at p
  · have a : q = 3 := Fin.ext (by assumption)
    have b : i = O := Fin.ext (by assumption)
    subst q i
    exact walks _ _
  · have a : q = 2 := Fin.ext (by assumption)
    have b : i = O := Fin.ext (by assumption)
    obtain ⟨e,f⟩ := (Bool.and_eq_true _ _).mp p
    have d := beq_iff_eq.mp e
    subst q i
    rw [d]
    exact h _ f
  · contradiction

def Total (v : Variant) (g : Test) (x l : Word) : Prop := Settles v g (scan x l) ∨ ∃ t, Eval v x t

theorem totalN (v g n) (x l : Word) (hn : x.length < n) : Total v g x l := by
  induction n generalizing x l with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    match x with
    | [] => exact .inl ⟨0,rfl⟩
    | i :: x =>
      rcases bit i with rfl | rfl
      · match x with
        | [] => exact .inl ⟨2,rfl⟩
        | j :: x =>
          change x.length + 2 < n+1 at hn
          rcases bit j with rfl | rfl
          · rcases ih x (T l) (by omega) with f | ⟨t,f⟩
            · exact .inl (Rank.reaches_of_reaches (pair _ _ _) f)
            have next : ∀ y, Resume v t y → Total v g (P x) l := by
              intro y p
              have le := p.size.trans f.size
              rcases ih y (I :: l) (by omega) with h | ⟨u,h⟩
              · exact .inl (Rank.reaches_of_reaches ((pair _ _ _).trans
                  ((f.sound _).trans (resume p _))) h)
              · exact .inr ⟨_, .call f p h⟩
            cases t with
            | a => exact .inr ⟨_, .pass f⟩
            | c => exact next _ .onC
            | b =>
              cases v with
              | plain => exact .inr ⟨_, .keep rfl f⟩
              | clear | turn => exact next _ (.onB (by decide))
          · exact .inr ⟨_, .hit⟩
      · rcases ih x (I :: l) (Nat.lt_of_succ_lt_succ hn) with f | ⟨t,f⟩
        · exact .inl (Rank.reaches_of_reaches (one _ _ _) f)
        · exact .inr ⟨_, .one f⟩

theorem total (v g x l) : Total v g x l := totalN v g _ x l (Nat.lt_succ_self _)

def Next (v : Variant) (g : Test) (y x : Word) := g x = false ∧ Return v x y

def Remaining (v g) := ∀ x, Acc (Next v g) x

theorem frontier {v g x} (p : Acc (Next v g) x) : Settles v g (wall x) := by
  induction p with
  | intro x _ ih =>
    cases e : g x with
    | true => exact ⟨0,e⟩
    | false =>
      have start : Reaches (machine v) (wall x) (scan x [I]) := ⟨1,rfl⟩
      rcases total v g x [I] with f | ⟨t,f⟩
      · exact Rank.reaches_of_reaches start f
      have next : ∀ y, Resume v t y → Settles v g (wall x) := by
        intro y h
        have r : Return v x y := ⟨_,f,h⟩
        exact Rank.reaches_of_reaches r.sound (ih _ ⟨e,r⟩)
      cases t with
      | a => exact Rank.reaches_of_reaches (start.trans (f.sound _)) ⟨3,rfl⟩
      | c => exact next _ .onC
      | b =>
        cases v with
        | plain => exact Rank.reaches_of_reaches (start.trans (f.sound _)) ⟨6,rfl⟩
        | clear | turn => exact next _ (.onB (by decide))

end Decidability.M4N2.CDScan
