import Utmost.Exempt
import Utmost.Sweep

/-!
# Left scans of #13

The left word is nearest first. Start on a zero in B. A scan that gets
back to the right of that zero has one of two forms. In B it has left
010 on the tape, and in D it has left 1010. The return rules omit these
fixed prefixes. The second recursive call in the 10 case uses the
shorter word left by a D return.

The machine and the closed set below are the table and the evtc set
from the narrow survey. We only need the closed pattern B on a blank
with left word starting 01.
-/

namespace Decidability.M4N2.Few2.F13

/-- Standard-format TM (4, 2): `---1LB_1LC1RD_1LD0LB_1LA0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 8 4
    [0, 1, 2, 3, 0, 4, 5, 3, 6, 3, 0, 1, 0, 7, 6, 3]
    [0, 1, 2, 3, 2, 2, 2, 2]
    0x9002000080002100800021009002000080020000800021009002000080002000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev p (w : Word) := I :: O :: w
abbrev z (w : Word) := O :: w
abbrev two (w : Word) := I :: I :: w
abbrev three (w : Word) := I :: two w
abbrev four (w : Word) := I :: three w

def B (w r : Word) : Config 4 2 := .running 1 (Tape.atR w r)
def D (w r : Word) : Config 4 2 := .running 3 (Tape.atR w r)
def start (w r : Word) := B w (z r)
abbrev Settles (c) := Rank.Reaches machine (Rank.settled machineClosed) c
def Done (w : Word) := ∀ r, Settles (start w r)

inductive Exit where
  | b | d

open Exit

def ret : Exit → Word → Word → Config 4 2
  | b, x, r => B (z (p x)) r
  | d, x, r => D (p (p x)) r

inductive Scan : Word → Exit → Word → Prop where
  | base : Scan (O :: I :: w) b w
  | pair : Scan (z (z (two w))) d (I :: w)
  | triple : Scan (three w) b (I :: w)
  | push : Scan w q x → Scan (z (z (p w))) q (p (p x))
  | swapB : Scan w b x → Scan (I :: p w) d (p x)
  | swapD : Scan w d x → Scan (I :: p w) b (p (p x))
  | once : Scan w b x → Scan (p w) d (z x)
  | twiceB : Scan w d x → Scan (p x) b y → Scan (p w) d (p y)
  | twiceD : Scan w d x → Scan (p x) d y → Scan (p w) b (p (p y))

variable {q : Exit} {w x y : Word}

def loss : Exit → Nat | b => 2 | d => 3

theorem Scan.length (s : Scan w q x) :
    x.length + loss q = w.length := by
  induction s <;> first | rfl | (simp only [z, p, loss, List.length_cons] at *; omega)

theorem Scan.sound (s : Scan w q x) (r) :
    Reaches machine (start w r) (ret q x r) := by
  induction s generalizing r with
  | base => exact ⟨5, by cases r <;> rfl⟩
  | pair => exact ⟨9, by cases r <;> rfl⟩
  | triple => exact ⟨9, by cases r <;> rfl⟩
  | push h ih =>
    refine Reaches.trans ⟨4, rfl⟩ ((ih (four r)).trans ?_)
    rename_i _ a _
    cases a <;> exact ⟨4, by cases r <;> rfl⟩
  | swapB h ih => exact Reaches.trans ⟨5, rfl⟩ ((ih (three r)).trans ⟨3, by cases r <;> rfl⟩)
  | swapD h ih => exact Reaches.trans ⟨5, rfl⟩ ((ih (three r)).trans ⟨3, by cases r <;> rfl⟩)
  | once h ih => exact Reaches.trans ⟨2, rfl⟩ ((ih (O :: I :: r)).trans ⟨6, by cases r <;> rfl⟩)
  | twiceB h g ih ig =>
    exact Reaches.trans ⟨2, rfl⟩ ((ih (O :: I :: r)).trans
      (Reaches.trans ⟨2, rfl⟩ ((ig (three r)).trans ⟨3, by cases r <;> rfl⟩)))
  | twiceD h g ih ig =>
    exact Reaches.trans ⟨2, rfl⟩ ((ih (O :: I :: r)).trans
      (Reaches.trans ⟨2, rfl⟩ ((ig (three r)).trans ⟨3, by cases r <;> rfl⟩)))

theorem Scan.retry (s : Scan w d x) (r) :
    Reaches machine (start (p w) r) (start (p x) (three r)) :=
  Reaches.trans ⟨2, rfl⟩ ((s.sound (O :: I :: r)).trans ⟨2, rfl⟩)


theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

def Total (w) := Done w ∨ ∃ q x, Scan w q x

theorem Total.push (h : Total w) : Total (z (z (p w))) := by
  rcases h with t | ⟨_, _, s⟩
  · exact .inl fun r => Rank.reaches_of_reaches ⟨4, rfl⟩ (t (four r))
  · exact .inr ⟨_, _, s.push⟩

theorem Total.swap (h : Total w) : Total (I :: p w) := by
  rcases h with t | ⟨q, _, s⟩
  · exact .inl fun r => Rank.reaches_of_reaches ⟨5, rfl⟩ (t (three r))
  · cases q with
    | b => exact .inr ⟨_, _, s.swapB⟩
    | d => exact .inr ⟨_, _, s.swapD⟩

theorem Total.turn (h : Total w) (ih : ∀ v : Word, v.length < w.length → Total v) :
    Total (p w) := by
  rcases h with t | ⟨q, x, s⟩
  · exact .inl fun r => Rank.reaches_of_reaches ⟨2, rfl⟩ (t (O :: I :: r))
  cases q with
  | b => exact .inr ⟨_, _, s.once⟩
  | d =>
    have e : x.length + 3 = w.length := s.length
    have lt : (p x).length < w.length := by simp only [p, List.length_cons]; omega
    rcases ih (p x) lt with t | ⟨q, _, u⟩
    · exact .inl fun r => Rank.reaches_of_reaches (s.retry r) (t (three r))
    cases q with
    | b => exact .inr ⟨_, _, s.twiceB u⟩
    | d => exact .inr ⟨_, _, s.twiceD u⟩

theorem total (w) : Total w := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih : ∀ v : Word, v.length < w.length → Total v :=
      fun v lt => prev v.length (by omega) v rfl
    match w with
    | [] => exact .inl fun _ => ⟨4, rfl⟩
    | [a] =>
      rcases bit a with rfl | rfl
      · exact .inl fun _ => ⟨4, rfl⟩
      · exact .inl fun _ => ⟨6, rfl⟩
    | a :: i :: w =>
      rcases bit a with rfl | rfl <;> rcases bit i with rfl | rfl
      · match w with
        | [] => exact .inl fun _ => ⟨4, rfl⟩
        | j :: w =>
          rcases bit j with rfl | rfl
          · exact .inl fun _ => ⟨4, rfl⟩
          match w with
          | [] => exact .inl fun _ => ⟨8, rfl⟩
          | k :: w =>
            rcases bit k with rfl | rfl
            · exact (ih w (by simp only [List.length_cons]; omega)).push
            · exact .inr ⟨_, _, .pair⟩
      · exact .inr ⟨_, _, .base⟩
      · exact (ih w (by simp only [List.length_cons]; omega)).turn (fun v lt => ih v (by simp only [List.length_cons]; omega))
      · match w with
        | [] => exact .inl fun _ => ⟨9, rfl⟩
        | j :: w =>
          rcases bit j with rfl | rfl
          · exact (ih w (by simp only [List.length_cons]; omega)).swap
          · exact .inr ⟨_, _, .triple⟩

end Decidability.M4N2.Few2.F13
