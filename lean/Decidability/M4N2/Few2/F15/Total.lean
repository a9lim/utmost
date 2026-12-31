import Decidability.M4N2.Few2.F15.Clean

/-!
# All left scans of #15

Pay two cells for each retry. A return which exceeds the input
length at this price has a payload in the restricted language.
In the ab rule the nested argument is therefore either shorter or
already covered by the trace argument.
-/

namespace Decidability.M4N2.Few2.F15

variable {w x y : Word} {k j : Nat}

@[simp] theorem length_block (k w) : (block k w).length = w.length + 2*k + 3 := by
  induction k with
  | zero => simp [block, a]
  | succ k ih => simp only [block, two, List.length_cons, ih]; omega

def Bound (w : Word) (k : Nat) (x : Word) : Prop :=
  x.length + 2*k ≤ w.length ∨ Nice x

inductive Scan (w : Word) : Prop where
  | stop : End w → Scan w
  | back {k : Nat} {x : Word} : Turn w k x → Bound w k x → Scan w

theorem scan_clean (h : Clean w) : Scan w := by
  cases strong w h with
  | stop s => exact .stop s
  | zero t _ _ _ | unit t _ => exact .back t (.inr (t.clean h))

theorem Scan.preB (s : Scan w) : Scan (b w) := by
  cases s with
  | stop s => exact .stop s.preB
  | back t p =>
    refine .back t.preB ?_
    rcases p with l | h
    · left; simp [b]; omega
    · exact .inr (h.block _)

theorem Scan.preAA (s : Scan w) : Scan (a (a w)) := by
  cases s with
  | stop s => exact .stop s.preAA
  | @back k x t p =>
    cases k with
    | zero =>
      refine .back t.aa_zero ?_
      rcases p with l | h
      · left; simp [a, b]; omega
      · exact .inr h.b.b
    | succ k =>
      refine .back t.aa_next ?_
      rcases p with l | h
      · left; simp [a]; omega
      · exact .inr (h.block _).a

theorem scan_a0 (s : Scan (two w)) : Scan (a (O :: w)) := by
  cases s with
  | stop s => exact .stop s.preA0
  | back t p =>
    refine .back t.preA0 ?_
    rcases p with l | h
    · left; simp [a, two] at *; omega
    · exact .inr h

theorem scan_ab (s : Scan w) (ih : ∀ u : Word, u.length < (a (b w)).length → Scan u) :
    Scan (a (b w)) := by
  cases s with
  | stop s => exact .stop s.preAB
  | @back k x t p =>
    cases k with
    | zero =>
      refine .back t.ab_zero ?_
      rcases p with l | h
      · left; simp [a, b, one]; omega
      · exact .inr h.one.a
    | succ k =>
      have u : Scan (block k x) := by
        rcases p with l | h
        · apply ih; simp [a, b]; omega
        · exact scan_clean (h.block k).clean
      cases u with
      | stop s => exact .stop (t.ab_stop s)
      | back r q =>
        refine .back (t.ab_next r) ?_
        rcases p with l | h
        · rcases q with l' | h'
          · left; simp [a, b] at *; omega
          · exact .inr (h'.block _)
        · exact .inr ((r.clean (h.block k).clean).block _)

theorem scan_step (w : Word) (ih : ∀ u : Word, u.length < w.length → Scan u) :
    Scan w := by
  match w with
  | [] => exact scan_clean .nil
  | i :: w =>
    rcases sym_cases i with rfl | rfl
    · exact .back (turn_zero _) (.inl (by simp [one]))
    match w with
    | [] => exact .stop end_one
    | j :: w =>
      rcases sym_cases j with rfl | rfl
      · exact .stop (end_ten _)
      match w with
      | [] => exact .stop end_two
      | l :: w =>
        rcases sym_cases l with rfl | rfl
        · match w with
          | [] => exact .stop end_a
          | z :: w =>
            rcases sym_cases z with rfl | rfl
            · exact scan_a0 (ih _ (by simp only [two, List.length_cons]; omega))
            match w with
            | [] => exact .stop (.stop (End.a_stop g_one))
            | i :: w =>
              rcases sym_cases i with rfl | rfl
              · exact .stop (.stop (End.a_stop (g_ten w)))
              match w with
              | [] => exact scan_clean (.one (.one (.gap .nil)))
              | j :: w =>
                rcases sym_cases j with rfl | rfl
                · exact (ih w (by simp only [List.length_cons]; omega)).preAA
                · exact scan_ab (ih w (by simp only [List.length_cons]; omega)) ih
        · exact (ih w (by simp only [List.length_cons]; omega)).preB

theorem scan (w : Word) : Scan w := by
  generalize e : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n ih => exact scan_step w fun u l => ih _ (e ▸ l) u rfl

end Decidability.M4N2.Few2.F15
