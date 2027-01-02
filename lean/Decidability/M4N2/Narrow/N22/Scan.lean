import Decidability.M4N2.Narrow.N22.Termination

/-!
# Projection of binary scans

P prepends a physical 10. Until the first unpaired 1, each 0 and
each 10 gives a digit. Reading an unpaired 1 at the turn strictly
decreases their count. All other successful scans project.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

abbrev P (w : Word) := I :: O :: w

def turn : Out → Out
  | d x => c x
  | c x => d (P x)

inductive Scan : Word → Out → Prop where
  | zero : Scan x a → Scan (O :: x) (turn a)
  | hit : Scan (P (I :: x)) (d (O :: O :: x))
  | first : Scan x (c y) → Scan (P (O :: x)) (d (O :: O :: P y))
  | second : Scan x (d y) → Scan (P y) (c z) → Scan (P (O :: x)) (d (O :: P z))
  | third : Scan x (d y) → Scan (P y) (d z) → Scan (P z) a →
      Scan (P (O :: x)) (turn a)

def len : Out → Nat
  | d x => x.length + 1
  | c x => x.length + 2

theorem len_turn (a) : len (turn a) = len a + 1 := by cases a <;> rfl

variable {x y z : Word} {a : Out}

theorem Scan.length_eq (g : Scan x a) : len a = x.length := by
  induction g <;> (try rw [len_turn]) <;> simp [P,len] at * <;> omega

def bad : Word → Nat
  | [] => 0
  | i :: x => bad x + if i == I && x.head? != some O then 1 else 0

def parse : Word → Word
  | [] => []
  | i :: x =>
    if i == O then O :: parse x else
    match x with
    | [] => []
    | j :: w => if j == O then W (parse w) else []

@[simp] theorem parse_o (w) : parse (O :: w) = O :: parse w := by rw [parse.eq_def]; rfl
@[simp] theorem parse_p (w) : parse (P w) = W (parse w) := by rw [parse.eq_def]; rfl

def project : Out → Out
  | d x => d (parse x)
  | c x => c (parse x)

def Valid (w : Word) (v : Out) : Prop :=
  bad (payload v) ≤ bad w ∧ (bad (payload v) = bad w → Read (parse w) (project v))

theorem turn_bad (v) : bad (payload (turn v)) = bad (payload v) := by cases v <;> rfl

theorem turn_project (v) : project (turn v) = m (project v) := by
  cases v <;> simp [project,turn,m]

theorem Scan.valid (g : Scan x a) : Valid x a := by
  induction g with
  | zero _ ih =>
    refine ⟨by rw [turn_bad]; exact ih.1,fun e => ?_⟩
    rw [turn_bad] at e
    rw [parse_o,turn_project]
    exact .zero (ih.2 e)
  | @hit x =>
    have less : bad x ≤ bad (I :: x) := Nat.le_add_right _ _
    refine ⟨less,fun e => ?_⟩
    change bad x = bad (I :: x) at e
    match x with
    | [] => cases e
    | i :: x =>
      rcases bit i with rfl | rfl
      · simp only [parse_p,project,parse_o]
        exact .hit
      · exact (Nat.ne_of_lt (Nat.lt_succ_self _) e).elim
  | @first x y _ ih =>
    refine ⟨ih.1,fun e => ?_⟩
    simp only [project, parse_o, parse_p]
    exact .first (ih.2 e)
  | @second x y z _ _ ih jh =>
    have b : bad y ≤ bad x := ih.1
    have f : bad z ≤ bad y := jh.1
    refine ⟨Nat.le_trans f b,fun e => ?_⟩
    change bad z = bad x at e
    simp only [project, parse_o, parse_p]
    have t : Read (parse (P y)) (c (parse z)) := jh.2 (show bad z = bad y by omega)
    rw [parse_p] at t
    exact .second (ih.2 (show bad y = bad x by omega)) t
  | @third x y z a _ _ _ ih jh kh =>
    have b : bad y ≤ bad x := ih.1
    have f : bad z ≤ bad y := jh.1
    have l : bad (payload a) ≤ bad z := kh.1
    refine ⟨by rw [turn_bad]; exact Nat.le_trans l (Nat.le_trans f b),fun e => ?_⟩
    rw [turn_bad] at e
    change bad (payload a) = bad x at e
    have t : Read (parse (P y)) (d (parse z)) := jh.2 (show bad z = bad y by omega)
    have u := kh.2 (show bad (payload a) = bad z by omega)
    rw [parse_p] at t u
    rw [parse_p,parse_o,turn_project]
    exact .third (ih.2 (show bad y = bad x by omega)) t u

def Jump (y x : Word) := Scan (P x) (d y)

theorem jumpAcc (x) : Acc Jump x := by
  generalize e : bad x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n prev =>
    have h := termination (parse x)
    generalize f : parse x = w at h
    induction h generalizing x with
    | intro w _ ih =>
      constructor
      intro y p
      have l : bad y ≤ bad x := p.valid.1
      rcases Nat.lt_or_eq_of_le l with lt | eq
      · exact prev _ (e ▸ lt) _ rfl
      have g := p.valid.2 eq
      rw [parse_p,f] at g
      exact ih _ g y (eq.trans e) rfl

end Decidability.M4N2.Narrow.N22
