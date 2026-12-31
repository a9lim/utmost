import Decidability.M4N2.Counters.M4.Scan

/-!
# Two forms of a scan on 10w

Write Xₙ(t) = (10)ⁿ 001010 t. On 10000w, follow the A returns on
successive remainders of w. A final B return makes an Xₙ word with
one leading pair for every two A returns. On 10010w the scan uses
up to three G calls in sequence.
-/

namespace Decidability.M4N2.Counters.M4

open Out

theorem Scan.unique {w r s} (h : Scan w r) (g : Scan w s) : r = s := by
  induction h generalizing s with
  | nil | zero | zi | one | ii | empty | i => cases g <;> rfl
  | zz _ ih => cases g with | zz a => rw [ih a]
  | cut _ ih | rb _ ih =>
    cases g with
    | cut a | rb a | mid a _ | ab a _ | aa a _ _ =>
      cases ih a <;> rfl
  | mid _ _ ih ig | ab _ _ ih ig =>
    cases g with
    | cut a | rb a => cases ih a
    | mid a b | ab a b | aa a b _ =>
      cases ih a
      cases ig b <;> rfl
  | aa _ _ _ ih ig it =>
    cases g with
    | cut a | rb a => cases ih a
    | mid a b | ab a b =>
      cases ih a
      cases ig b
    | aa a b c =>
      cases ih a
      cases ig b
      rw [it c]

def X : Nat → Word → Word
  | 0, t => P (pair t)
  | n+1, t => pair (X n t)

theorem plain (w) : G (O :: O :: I :: w) (a (P w)) := .rb .zi
theorem paired (w) : G (pair w) (a (U w)) := .i

inductive Seq : Word → Out → Prop where
  | fail : Scan w stop → Seq w stop
  | done : Scan w (b x) → Seq w (a (X 0 x))
  | more : Scan w (a x) → Seq x r → Seq w (flip r)

variable {w x y : Word} {r s : Out}

theorem Seq.scan (h : Seq w r) : G (U w) r := by
  induction h with
  | fail p => exact .cut (.zz p)
  | done p => exact .rb (.zz p)
  | more p _ ih => exact .aa (.zz p) (paired _) ih

theorem seqs (w : Word) : ∃ r, Seq w r := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    obtain ⟨r, p⟩ := scans w
    cases r with
    | stop => exact ⟨_, .fail p⟩
    | b => exact ⟨_, .done p⟩
    | a x =>
      have lt : x.length + 1 = w.length := p.fits
      obtain ⟨_, v⟩ := prev x.length (by omega) x rfl
      exact ⟨_, .more p v⟩

theorem seq_of_scan (h : G (U w) r) : Seq w r := by
  obtain ⟨u, p⟩ := seqs w
  rwa [Scan.unique h p.scan]

def Block : Out → Prop
  | stop => True
  | a x | b x => ∃ j t, x = X j t

theorem Block.flip (h : Block r) : Block (M4.flip r) := by
  cases r with
  | stop => trivial
  | a => exact h
  | b =>
    obtain ⟨j, t, rfl⟩ := h
    exact ⟨j+1, t, rfl⟩

theorem Seq.block (h : Seq w r) : Block r := by
  induction h with
  | fail => trivial
  | done => exact ⟨0, _, rfl⟩
  | more _ _ ih => exact ih.flip

/-- Two or more initial pairs force exactly one A return and then a B. -/
theorem large (n t) : ∃ y, Seq (X (n+2) t) (b (X 0 y)) := by
  cases n with
  | zero => exact ⟨_, .more (paired (X 0 t)) (.done (.zz (.zz .zi)))⟩
  | succ n => exact ⟨_, .more (paired (X (n+1) t)) (.done (.zz .zi))⟩

/-- Only three successive A returns can take the 010 branch back in B. -/
theorem v_b (h : G (V w) (b y)) :
    ∃ x z, G w (a x) ∧ G x (a z) ∧ G z (a y) := by
  obtain ⟨r, p⟩ := scans (pair w)
  cases r with
  | stop => cases Scan.unique h (.cut p)
  | b => cases Scan.unique h (.rb p)
  | a x =>
    obtain ⟨s, g⟩ := scans (pair x)
    cases s with
    | stop => cases Scan.unique h (.mid p g)
    | b => cases Scan.unique h (.ab p g)
    | a z =>
      obtain ⟨u, t⟩ := scans (pair z)
      have e := Scan.unique h (.aa p g t)
      cases u <;> cases e
      exact ⟨x, z, p, g, t⟩

end Decidability.M4N2.Counters.M4
