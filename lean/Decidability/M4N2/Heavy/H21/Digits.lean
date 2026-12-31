import Decidability.M4N2.Heavy.H21.Tape

/-!
# Projecting #21 onto two digits

Read X as 0 and Y as 10. Stop parsing at the first 11. A scan
can only lose adjacent pairs of ones. If the count is unchanged,
the entire scan projects, even if the unexamined tail contains
arbitrarily many such pairs. Conversely every digit derivation
runs on its encoding with any further suffix.
-/

namespace Decidability.M4N2.Heavy.H21

inductive Digit where
  | X | Y
  deriving DecidableEq, Repr

open Digit

abbrev Digits := List Digit
abbrev xx (s : Digits) := X :: X :: s
abbrev xxx (s : Digits) := X :: X :: X :: s

inductive Tag where
  | B | D
  deriving DecidableEq, Repr

open Tag

inductive Read : Digits → Tag → Digits → Prop where
  | hit : Read (X :: Y :: s) D (Y :: X :: s)
  | pass : Read s q u → Read (xx s) q (Y :: u)
  | emit : Read s D u → Read (Y :: s) B (xxx u)
  | twice : Read s B u → Read u B v → Read (Y :: s) D v
  | again : Read s B u → Read u D v → Read (Y :: s) B (Y :: v)

def enc : Digits → Word
  | [] => []
  | X :: s => L (enc s)
  | Y :: s => K (enc s)

def out : Tag → Word → Out
  | B => Out.b
  | D => Out.d

theorem Read.lift {s q u} (p : Read s q u) (w) :
    Scan (enc s ++ w) (out q (enc u ++ w)) := by
  induction p with
  | hit => exact .hit
  | @pass _ q _ _ g =>
    cases q with
    | B => exact .passB g
    | D => exact .passD g
  | emit _ g => exact .emit g
  | twice _ _ g h => exact .twice g h
  | again _ _ g h => exact .again g h

def pairs : Word → Nat
  | [] => 0
  | i :: w => pairs w + if i == I && w.head? == some I then 1 else 0

/-- Include a final implicit blank, so a word ending with an
isolated one has a last digit too. -/
def parse : Word → Digits
  | [] => [X]
  | i :: w =>
    if i == O then X :: parse w else
      match w with
      | [] => [Y]
      | j :: v => if j == O then Y :: parse v else []

theorem parse_L (w) : parse (O :: w) = X :: parse w := by rw [parse.eq_def]; rfl

theorem parse_K (w) : parse (I :: O :: w) = Y :: parse w := by rw [parse.eq_def]; rfl

def Pays (w : Word) (q : Tag) (x : Word) : Prop :=
  pairs x ≤ pairs w ∧ (pairs x = pairs w → Read (parse w) q (parse x))

theorem Pays.pass {w q x} (p : Pays w q x) : Pays (S w) q (K x) :=
  ⟨p.1, fun h => by rw [S, K, parse_L, parse_L, parse_K]; exact .pass (p.2 h)⟩

theorem Pays.hit (w : Word) : Pays (O :: I :: w) D (K w) := by
  match w with
  | [] => exact ⟨Nat.le_refl _, fun _ => .hit⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · refine ⟨Nat.le_refl _, fun _ => ?_⟩
      rw [K, parse_L, parse_K, parse_K, parse_L]
      exact .hit
    · exact ⟨Nat.le_succ _, fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) h)⟩

theorem Pays.pair (w : Word) : Pays (I :: I :: w) B (T w) := by
  have le : pairs w ≤ pairs (I :: w) := Nat.le_add_right _ _
  have lt : pairs (T w) < pairs (I :: I :: w) := Nat.lt_succ_of_le le
  exact ⟨Nat.le_of_lt lt, fun e => False.elim (Nat.ne_of_lt lt e)⟩

theorem Pays.both {w x y q} (p : Pays w B x) (h : Pays x q y) (e : pairs y = pairs w) :
    Read (parse w) B (parse x) ∧ Read (parse x) q (parse y) := by
  have a := p.1
  have b := h.1
  exact ⟨p.2 (by omega), h.2 (by omega)⟩

def Cert (w : Word) : Out → Prop
  | .stop => True
  | .b x => Pays w B x
  | .d x => Pays w D x

theorem Scan.cert {w u} (p : Scan w u) : Cert w u := by
  induction p with
  | nil | one | cut | endB => trivial
  | hit => exact Pays.hit _
  | pair => exact Pays.pair _
  | passD _ g | passB _ g => exact Pays.pass g
  | emit _ g =>
    refine ⟨g.1, fun h => ?_⟩
    rw [K, T, parse_K, parse_L, parse_L, parse_L]
    exact .emit (g.2 h)
  | twice _ _ g h =>
    refine ⟨Nat.le_trans h.1 g.1, fun e => ?_⟩
    obtain ⟨p, q⟩ := Pays.both g h e
    rw [K, parse_K]
    exact .twice p q
  | again _ _ g h =>
    refine ⟨Nat.le_trans h.1 g.1, fun e => ?_⟩
    obtain ⟨p, q⟩ := Pays.both g h e
    simp only [K, parse_K]
    exact .again p q

def Step (u s : Digits) := Read s B u

theorem embed {s u} (p : Step u s) (w) : Jump (enc u ++ w) (enc s ++ w) :=
  Read.lift p w

theorem step_sound {s u} (p : Step u s) (w) :
    Utmost.Reaches table (start [] (enc s ++ w)) (start [] (enc u ++ w)) :=
  jump_sound (embed p w)

theorem projectAcc {s} (h : Acc Step s) (n)
    (prev : ∀ w, pairs w < n → Acc Jump w) :
    ∀ w, pairs w = n → parse w = s → Acc Jump w := by
  induction h with
  | intro s _ ih =>
    intro w e h
    subst s
    constructor
    intro x g
    obtain ⟨le, read⟩ := Scan.cert g
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · exact ih _ (read eq) x (eq.trans e) rfl
    · exact prev _ (by rw [← e]; exact lt)

theorem acc_of_digits (h : ∀ s, Acc Step s) : Termination := by
  intro w
  generalize e : pairs w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    exact projectAcc (h _) n (fun v lt => prev _ lt v rfl) w e rfl

theorem pull {w} (h : Acc Jump w) : ∀ s, enc s ++ [] = w → Acc Step s := by
  induction h with
  | intro w _ ih =>
    intro s e
    subst w
    exact .intro _ fun _ p => ih _ (embed p []) _ rfl

theorem termination_iff : Termination ↔ ∀ s, Acc Step s :=
  ⟨fun h s => pull (h _) s rfl, acc_of_digits⟩

end Decidability.M4N2.Heavy.H21
