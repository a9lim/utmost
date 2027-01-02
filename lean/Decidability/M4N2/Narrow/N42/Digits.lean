import Decidability.M4N2.Narrow.N42.Decided

/-!
# #42 on the digits 0 and 10

The number of unpaired ones is nonincreasing. At equality the
entire return projects onto the digits before the first unpaired
one. Conversely every digit derivation works with any suffix.
-/

namespace Decidability.M4N2.Narrow.N42

open Tag

inductive Read : Word → Tag → Word → Prop where
  | hit : Read (O :: I :: x) b (I :: Z (T x))
  | one : Read (Z x) q y → Inc q r → Read (I :: x) r y
  | pass : Read x b y → Read (T x) b (I :: y)
  | fill : Read x c y → Read (T x) b (Q y)
  | twice : Read x d y → Read y q z → Inc q r → Read (T x) r z

inductive Step : Word → Word → Prop where
  | b : Read x .b y → Step y x
  | d : Read x .d y → Step y x
  | c : Read x .c y → Step (Z y) x

def DigitTermination := ∀ w, Acc Step w

def encode : Word → Word → Word
  | [], s => s
  | i :: x, s => if i == O then Z (encode x s) else P (encode x s)

theorem enc_o (x s) : encode (Z x) s = Z (encode x s) := by rw [encode]; rfl
theorem enc_i (x s) : encode (I :: x) s = P (encode x s) := by rw [encode]; rfl

variable {x y z : Word} {q : Tag}

theorem Read.lift (g : Read x q y) (s) : Scan (encode x s) q (encode y s) := by
  induction g with
  | hit =>
    rw [enc_o,enc_i,enc_i,enc_o,enc_o,enc_o]
    exact .hit
  | one _ f ih => rw [enc_i,enc_o] at *; exact .one ih f
  | pass _ ih => rw [enc_o,enc_o,enc_i]; exact .pass ih
  | fill _ ih =>
    rw [enc_o,enc_o,enc_o,enc_o,enc_o,enc_o]
    exact .fill ih
  | twice _ _ f ih jh => rw [enc_o,enc_o]; exact .twice ih jh f

theorem Step.lift (g : Step y x) (s) : Jump (encode y s) (encode x s) := by
  cases g with
  | b h => exact .b (h.lift _)
  | d h => exact .d (h.lift _)
  | c h => rw [enc_o]; exact .c (h.lift _)

def bad : Word → Nat
  | [] => 0
  | i :: x => bad x + if i == I && x.head? != some O then 1 else 0

def parse : Word → Word
  | [] => []
  | i :: x =>
    if i == O then Z (parse x) else
    match x with
    | [] => []
    | j :: w => if j == O then I :: parse w else []

theorem parse_o (w) : parse (Z w) = Z (parse w) := by rw [parse.eq_def]; rfl
theorem parse_p (w) : parse (P w) = I :: parse w := by rw [parse.eq_def]; rfl

def Valid (w : Word) (t : Tag) (v : Word) : Prop :=
  bad v ≤ bad w ∧ (bad v = bad w → Read (parse w) t (parse v))

theorem paired (x) (e : bad (I :: x) = bad x) : ∃ t, x = Z t := by
  cases x with
  | nil => cases e
  | cons i x =>
    rcases bit i with rfl | rfl
    · exact ⟨_,rfl⟩
    · exact (Nat.ne_of_lt (Nat.lt_succ_self _) e.symm).elim

theorem Scan.valid (g : Scan x q y) : Valid x q y := by
  induction g with
  | @hit x =>
    have h : bad x ≤ bad (I :: x) := Nat.le_add_right _ _
    refine ⟨h,fun e => ?_⟩
    obtain ⟨_,rfl⟩ := paired x e.symm
    rw [parse_o,parse_p,parse_p,parse_o,parse_o,parse_o]
    exact .hit
  | @one x _ y _ _ f ih =>
    have h : bad x ≤ bad (I :: x) := Nat.le_add_right _ _
    refine ⟨Nat.le_trans ih.1 h,fun e => ?_⟩
    have l := ih.1
    obtain ⟨_,rfl⟩ := paired x (by omega)
    rw [parse_p]
    have r := ih.2 e
    rw [parse_o] at r
    exact .one r f
  | pass _ ih =>
    refine ⟨ih.1,fun e => ?_⟩
    rw [parse_o,parse_o,parse_p]
    exact .pass (ih.2 e)
  | fill _ ih =>
    refine ⟨ih.1,fun e => ?_⟩
    rw [parse_o,parse_o,parse_o,parse_o,parse_o,parse_o]
    exact .fill (ih.2 e)
  | @twice x y _ z _ _ _ f ih jh =>
    refine ⟨Nat.le_trans jh.1 ih.1,fun e => ?_⟩
    change bad z = bad x at e
    have h := ih.1
    have l := jh.1
    rw [parse_o,parse_o]
    exact .twice (ih.2 (by omega)) (jh.2 (by omega)) f

theorem Jump.project (g : Jump y x) :
    bad y ≤ bad x ∧ (bad y = bad x → Step (parse y) (parse x)) := by
  cases g with
  | b h => exact ⟨h.valid.1,fun e => .b (h.valid.2 e)⟩
  | d h => exact ⟨h.valid.1,fun e => .d (h.valid.2 e)⟩
  | c h =>
    rw [parse_o]
    exact ⟨h.valid.1,fun e => .c (h.valid.2 e)⟩

theorem termination_iff : DigitTermination ↔ Terminates := by
  constructor
  · intro all x
    generalize e : bad x = n
    induction n using Nat.strongRecOn generalizing x with
    | _ n prev =>
      have h := all (parse x)
      generalize f : parse x = w at h
      induction h generalizing x with
      | intro w _ ih =>
        constructor
        intro y p
        obtain ⟨l,g⟩ := p.project
        rcases Nat.lt_or_eq_of_le l with lt | eq
        · exact prev _ (e ▸ lt) _ rfl
        rw [f] at g
        exact ih _ (g eq) y (eq.trans e) rfl
  · intro all x
    have h := all (encode x [])
    generalize e : encode x [] = w at h
    induction h generalizing x with
    | intro w _ ih =>
      subst w
      constructor
      intro y p
      exact ih _ (p.lift []) y rfl

def decider (h : DigitTermination) := decideWith (termination_iff.mp h)

theorem decided_of_digits (h : DigitTermination) :
    Utmost.MachineDecidedBy (Utmost.TM.ofCode 4 2 831019673) (decider h) :=
  decided_of_termination _

end Decidability.M4N2.Narrow.N42
