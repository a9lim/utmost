import Decidability.M4N2.Narrow.N22.Digits

/-!
# Probing a previous probe's output

A probe is G after three zeros. Its output has the form S i x.
Probing such a word again can only return in C. The relation R
computes its new index and tail, recurring on a smaller tail.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

def headS : Nat → Word → Word
  | 0, x => W (Q x)
  | 1, x => U (Q x)
  | i+2, x => Q (S i x)

abbrev Alpha (x) := W (W (Q x))
abbrev Beta (x) := W (U (Q x))
abbrev Gamma (i x) := W (Q (S i x))

variable {i j k : Nat} {x y z : Word} {a : Out}

theorem invReadU (h : Read (U x) a) : ∃ b, G x b ∧ a = m (m b) := by
  obtain ⟨_,g,rfl⟩ := invO h
  obtain ⟨_,t,rfl⟩ := invO g
  exact ⟨_,t,rfl⟩

def gHead : Nat → Word → Word
  | 0, x => U (Q x)
  | n+1, x => Q (S n x)

theorem invGS (h : G (S i x) a) :
    a = d (gHead i x) := by
  cases i with
  | zero =>
    rcases invU h with ⟨_,g,rfl⟩ | ⟨_,_,g,_,rfl⟩
    · cases invW g
      rfl
    · cases invW g
  | succ n => exact invW h

theorem invS (h : Read (S i x) a) : a = d (headS i x) := by
  match i with
  | 0 =>
    obtain ⟨_,g,rfl⟩ := invReadU h
    cases invW g
    rfl
  | 1 => exact invGS (i := 0) h
  | _+2 => exact invW h

inductive R : Nat → Word → Nat → Word → Prop where
  | high {i : Nat} {x : Word} : R (i+2) x 0 (W (headS i x))
  | low {j i : Nat} {x y : Word} : j ≤ 1 → Probe x (c (S i y)) → R j x 0 (S (i+j) y)
  | more {j i k : Nat} {x y z : Word} : j ≤ 1 → Probe x (d (S i y)) → R (i+j) y k z → R j x (k+1) z

theorem probeHigh (h : Probe (S (i+2) x) a) : a = c (S 0 (W (headS i x))) := by
  rcases invProbe h with ⟨_,g,rfl⟩ | ⟨_,_,g,t,rfl⟩
  · cases invS g
  · cases invS g
    rcases invProbe t with ⟨_,g1,rfl⟩ | ⟨_,_,g1,_,rfl⟩ <;>
      obtain ⟨_,u,e⟩ := invQ g1 <;> cases invS u <;> cases e
    rfl

theorem readLow (l : j ≤ 1) (h : Read (headS j x) a) :
    (∃ i y, Probe x (c (S i y)) ∧ a = c (S (i+j) y)) ∨
    ∃ i y, Probe x (d (S i y)) ∧ a = d (S (i+j) y) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have g : Probe x a := h
    cases probeShape g with
    | c => exact .inl ⟨_,_,g,rfl⟩
    | d => exact .inr ⟨_,_,g,rfl⟩
  · obtain ⟨_,g,rfl⟩ := invReadU h
    cases probeShape g with
    | c => exact .inl ⟨_,_,g,rfl⟩
    | d => exact .inr ⟨_,_,g,rfl⟩

theorem probeS (h : Probe (S j x) a) : ∃ k z, R j x k z ∧ a = c (S k z) := by
  generalize e : mass x = n
  induction n using Nat.strongRecOn generalizing x j a with
  | _ n ih =>
    by_cases l : j ≤ 1
    · rcases invProbe h with ⟨_,g,rfl⟩ | ⟨_,_,g,t,rfl⟩
      · cases invS g
      cases invS g
      rcases invProbe t with ⟨_,g1,rfl⟩ | ⟨_,_,g1,u,rfl⟩
      · rcases readLow l g1 with ⟨_,_,v,b⟩ | ⟨_,_,_,b⟩ <;> cases b
        exact ⟨_,_,.low l v,rfl⟩
      · rcases readLow l g1 with ⟨_,_,_,b⟩ | ⟨_,y,v,b⟩ <;> cases b
        obtain ⟨_,_,r,rfl⟩ := ih (mass y) (e ▸ tail_lt v) u rfl
        exact ⟨_,_,.more l v r,rfl⟩
    · obtain ⟨i,rfl⟩ : ∃ i, j = i + 2 := ⟨j-2, by omega⟩
      exact ⟨_,_,.high,probeHigh h⟩

theorem probeGamma (h : Probe (Gamma i x) a) :
    ∃ k y, R i x k y ∧ a = d (S 0 (S k y)) := by
  rcases invProbe h with ⟨_,g,rfl⟩ | ⟨_,_,g,_,rfl⟩ <;> obtain ⟨_,_,r,e⟩ := probeS g <;> cases e
  exact ⟨_,_,r,rfl⟩

end Decidability.M4N2.Narrow.N22
