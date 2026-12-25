import Utmost.Margin

/-!
# Machines whose margins hold words of finitely many types

Work in progress: section 11 of `decidability/targets/4x2-structure.md`. Not
imported from `Utmost.lean`.
-/

namespace Utmost

namespace Typed

open Margin

variable {m n : Nat} [NeZero n]

/-! ## More about visits on a zipper -/

theorem vrun_add (M : TM m n) : ∀ (a b : Nat) (q : Fin m) (t : Tape n),
    vrun M (a + b) q t =
      match vrun M a q t with
      | .more q' t' => vrun M b q' t'
      | .halt => .halt
      | .back r w => .back r w
  | 0, b, q, t => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, q, t => by
    rw [Nat.add_right_comm a 1 b]
    cases hv : vstep M q t with
    | halt => rw [vrun_succ_halt hv, vrun_succ_halt hv]
    | back r w => rw [vrun_succ_back hv, vrun_succ_back hv]
    | more q1 t1 =>
      rw [vrun_succ_more hv, vrun_succ_more hv]
      exact vrun_add M a b q1 t1

theorem vrun_add_more {M : TM m n} {a : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vrun M a q t = .more q' t') (b : Nat) : vrun M (a + b) q t = vrun M b q' t' := by
  rw [vrun_add, h]

theorem vrun_add_halt {M : TM m n} {a : Nat} {q : Fin m} {t : Tape n}
    (h : vrun M a q t = .halt) (b : Nat) : vrun M (a + b) q t = .halt := by
  rw [vrun_add, h]

theorem vrun_add_back {M : TM m n} {a : Nat} {q r : Fin m} {t : Tape n} {w : List (Fin n)}
    (h : vrun M a q t = .back r w) (b : Nat) : vrun M (a + b) q t = .back r w := by
  rw [vrun_add, h]

/-- The zipper with one more cell behind it. -/
def under (e : Fin n) (t : Tape n) : Tape n :=
  ⟨t.left ++ [e], t.head, t.right⟩

/-- A step with one more cell behind: the same, except that the step back
    lands on that cell. -/
theorem vstep_under (M : TM m n) (e : Fin n) (q : Fin m) (t : Tape n) :
    vstep M q (under e t) =
      match vstep M q t with
      | .halt => .halt
      | .more q' t' => .more q' (under e t')
      | .back r w => .more r ⟨[], e, w⟩ := by
  have hh : (under e t).head = t.head := rfl
  cases hM : M.trans q t.head with
  | halt => rw [vstep_halt hM, vstep_halt (hh ▸ hM)]
  | step w d q' =>
    cases d with
    | R =>
      rw [vstep_R hM, vstep_R (t := under e t) (hh ▸ hM)]
      rfl
    | L =>
      cases hl : t.left with
      | nil =>
        have hl' : (under e t).left = [e] := by
          show t.left ++ [e] = [e]
          rw [hl]
          rfl
        rw [vstep_L_nil hM hl, vstep_L_cons (t := under e t) (hh ▸ hM) hl']
        rfl
      | cons a ls =>
        have hl' : (under e t).left = a :: (ls ++ [e]) := by
          show t.left ++ [e] = a :: (ls ++ [e])
          rw [hl]
          rfl
        rw [vstep_L_cons hM hl, vstep_L_cons (t := under e t) (hh ▸ hM) hl']
        rfl

theorem vrun_under_halt {M : TM m n} (e : Fin n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n), vrun M k q t = .halt → vrun M k q (under e t) = .halt
  | 0, _, _, h => nomatch h
  | k + 1, q, t, h => by
    have hu := vstep_under M e q t
    cases hv : vstep M q t with
    | halt =>
      rw [hv] at hu
      exact vrun_succ_halt hu
    | back r w =>
      rw [vrun_succ_back hv] at h
      exact nomatch h
    | more q1 t1 =>
      rw [hv] at hu
      rw [vrun_succ_more hv] at h
      rw [vrun_succ_more hu]
      exact vrun_under_halt e k q1 t1 h

theorem vrun_under_more {M : TM m n} (e : Fin n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (q' : Fin m) (t' : Tape n),
      vrun M k q t = .more q' t' → vrun M k q (under e t) = .more q' (under e t')
  | 0, q, t, q', t', h => by
    have e' : Out.more q t = Out.more q' t' := h
    injection e' with e1 e2
    subst e1
    subst e2
    rfl
  | k + 1, q, t, q', t', h => by
    have hu := vstep_under M e q t
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at h
      exact nomatch h
    | back r w =>
      rw [vrun_succ_back hv] at h
      exact nomatch h
    | more q1 t1 =>
      rw [hv] at hu
      rw [vrun_succ_more hv] at h
      rw [vrun_succ_more hu]
      exact vrun_under_more e k q1 t1 q' t' h

/-- A visit that steps back, with one more cell behind: within the same
    number of steps the head is on that cell, with the word beyond it. -/
theorem vrun_under_back {M : TM m n} (e : Fin n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (r : Fin m) (w : List (Fin n)),
      vrun M k q t = .back r w →
        ∃ j, j < k ∧ vrun M (j + 1) q (under e t) = .more r ⟨[], e, w⟩
  | 0, _, _, _, _, h => nomatch h
  | k + 1, q, t, r, w, h => by
    have hu := vstep_under M e q t
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at h
      exact nomatch h
    | back r1 w1 =>
      rw [hv] at hu
      rw [vrun_succ_back hv] at h
      injection h with e1 e2
      subst e1
      subst e2
      exact ⟨0, Nat.succ_pos k, by rw [vrun_succ_more hu]; rfl⟩
    | more q1 t1 =>
      rw [hv] at hu
      rw [vrun_succ_more hv] at h
      obtain ⟨j, hj, hr⟩ := vrun_under_back e k q1 t1 r w h
      exact ⟨j + 1, by omega, by rw [vrun_succ_more hu]; exact hr⟩

end Typed

end Utmost
