import Utmost.Local
import Utmost.Sweep

/-!
# Two scans for T14

T starts in B on a 1. U starts in A on a 0 with a 1 waiting on
the right. Both take their input from the left, nearest cell first.
A T scan returns in B with an extra 0 in front of its output,
a U scan in D with just its output. T preserves length, while
U adds two cells.
-/

namespace Decidability.M4N2.Zigzags.T14

/-- Standard-format TM (4, 2): `0LB---_0RC0LC_1LA0RD_0RB1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev Z (w : Word) : Word := O :: O :: O :: w
abbrev P (w : Word) : Word := I :: Z w
abbrev W (w : Word) : Word := O :: I :: I :: I :: I :: w

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def blocks : Nat → Word → Word
  | 0, w => w
  | n+1, w => P (blocks n w)

def wall : Word → Bool
  | 1 :: 0 :: 0 :: 0 :: w => wall w
  | 0 :: 1 :: 1 :: 1 :: 1 :: _ => true
  | _ => false

def safe : Word → Bool
  | 0 :: 1 :: 0 :: 0 :: 0 :: w => wall w
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  t.head == O && ((q == 0 && t.left.isEmpty) ||
    (q == 1 && t.right.isEmpty && safe t.left))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l r : Word) : Config 4 2 :=
  .running q (Tape.atR l r)

def aux (w b : Word) : Config 4 2 := .running 0 ⟨w, O, I :: b⟩
def main (w b : Word) : Config 4 2 := .running 1 ⟨w, I, b⟩

inductive Phase where
  | t | u

open Phase

def start : Phase → Word → Word → Config 4 2
  | t => main
  | u => aux

def exit : Phase → Word → Word → Config 4 2
  | t, x, b => enter 1 (O :: x) b
  | u, x, b => enter 3 x b

inductive Scan : Phase → Word → Word → Prop where
  | one : Scan t (I :: w) (O :: w)
  | pair : Scan u w x → Scan t (O :: O :: w) x
  | zero : Scan u w x → Scan u (O :: w) (I :: x)
  | turn : Scan t w x → Scan u (I :: w) (Z x)

variable {q : Phase} {w x : Word}

theorem Scan.size (h : Scan q w x) :
    x.length = w.length + (match q with | t => 0 | u => 2) := by
  induction h <;> simp only [Z, List.length_cons] at * <;> omega

theorem pair_start (w b) :
    Reaches machine (main (O :: O :: w) b) (aux w (O :: b)) := ⟨2, rfl⟩

theorem zero_start (w b) :
    Reaches machine (aux (O :: w) b) (aux w (I :: b)) := ⟨3, rfl⟩

theorem turn_start (w b) :
    Reaches machine (aux (I :: w) b) (main w (O :: I :: b)) := ⟨1, rfl⟩

theorem Scan.sound (p : Scan q w x) (b) :
    Reaches machine (start q w b) (exit q x b) := by
  induction p generalizing b with
  | one => exact ⟨3, by cases b <;> rfl⟩
  | pair _ ih => exact ((pair_start _ _).trans (ih _)).trans ⟨1, by cases b <;> rfl⟩
  | zero _ ih => exact ((zero_start _ _).trans (ih _)).trans ⟨1, by cases b <;> rfl⟩
  | turn _ ih => exact ((turn_start _ _).trans (ih _)).trans ⟨2, by cases b <;> rfl⟩

def Ends (q : Phase) (w : Word) := ∀ b, Settles (start q w b)

theorem Ends.pair (h : Ends u w) : Ends t (O :: O :: w) :=
  fun b => Rank.reaches_of_reaches (pair_start _ _) (h (O :: b))

theorem Ends.zero (h : Ends u w) : Ends u (O :: w) :=
  fun b => Rank.reaches_of_reaches (zero_start _ _) (h (I :: b))

theorem Ends.turn (h : Ends t w) : Ends u (I :: w) :=
  fun b => Rank.reaches_of_reaches (turn_start _ _) (h (O :: I :: b))

theorem scans (w : Word) (q : Phase) : Ends q w ∨ ∃ x, Scan q w x := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w q with
  | _ n prev =>
    cases q with
    | t =>
      match w with
      | [] => exact .inl (fun _ => ⟨2, rfl⟩)
      | i :: w =>
        rcases bit i with rfl | rfl
        · match w with
          | [] => exact .inl (fun _ => ⟨2, rfl⟩)
          | j :: w =>
            rcases bit j with rfl | rfl
            · rcases prev w.length (by simp only [List.length_cons] at he; omega) w u rfl with
                h | ⟨_, p⟩
              · exact .inl h.pair
              · exact .inr ⟨_, .pair p⟩
            exact .inl (fun _ => ⟨3, rfl⟩)
        exact .inr ⟨_, .one⟩
    | u =>
      match w with
      | [] => exact .inl (fun _ => ⟨0, rfl⟩)
      | i :: w =>
        have lt : w.length < n := by simp only [List.length_cons] at he; omega
        rcases bit i with rfl | rfl
        · rcases prev _ lt w u rfl with h | ⟨_, p⟩
          · exact .inl h.zero
          · exact .inr ⟨_, .zero p⟩
        rcases prev _ lt w t rfl with h | ⟨_, p⟩
        · exact .inl h.turn
        · exact .inr ⟨_, .turn p⟩

end Decidability.M4N2.Zigzags.T14
