import Utmost.Local
import Utmost.Sweep

/-!
# Machine 43 and its right scan

Both halves are nearest cell first. F starts over a zero in C.
The first untouched left cell is read in B or C on return. A B
return always has an additional 1 on the right.
-/

namespace Decidability.M4N2.Narrow.N43

/-- Standard-format TM (4, 2): `---1LB_0LA1RC_1RD0LC_0RC1LA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (x : Word) := O :: O :: x
abbrev U (x : Word) := O :: I :: x
abbrev J (x : Word) := I :: I :: x

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Tag where
  | b | c

open Tag

def F (x l : Word) : Config 4 2 := .running 2 ⟨l,O,x⟩
abbrev D (x l : Word) := F (O :: x) l

def out : Tag → Word → Word → Config 4 2
  | b, x, l => .running 1 (Tape.atL l (I :: x))
  | c, x, l => .running 2 (Tape.atL l x)

def ret : Tag → Word → Word → Config 4 2
  | b, x, l => out b (U x) l
  | c, x, l => out c (O :: x) l

def wrap : Tag → Word → Word
  | b, x => O :: U x
  | c, x => O :: x

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 2 || q == 3) && t.head == O && t.right.isEmpty

abbrev Settles (k) := Rank.Reaches machine (stopAt perpetual) k

theorem goes (n : Nat) (q : Fin 4) (l : Word) (h : q = 2 ∨ q = 3) :
    (run machine n (.running q ⟨l,O,[]⟩)).isHalted = false := by
  induction n generalizing q l with
  | zero => rfl
  | succ n ih =>
    rcases h with rfl | rfl
    · exact ih 3 (I :: l) (.inr rfl)
    exact ih 2 (O :: l) (.inl rfl)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l,i,r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨h,rfl⟩,rfl⟩ := h
  rintro ⟨n,hn⟩
  exact Bool.false_ne_true ((goes n q l h).symm.trans hn)

theorem hit (x l) : Reaches machine (F (I :: x) l) (out b (I :: x) l) :=
  ⟨3,by cases l <;> rfl⟩

theorem pair (x l) : Reaches machine (F (P x) l) (F x (U l)) := ⟨2,rfl⟩

theorem one (x l) : Reaches machine (D (I :: x) l) (D x (I :: l)) := ⟨3,rfl⟩

theorem leftB (x l) : Reaches machine (out b x (U l)) (out b (U x) l) :=
  ⟨2,by cases l <;> rfl⟩

theorem carryB (x l) : Reaches machine (out b x (I :: l)) (out c (P x) l) :=
  ⟨3,by cases l <;> rfl⟩

theorem carryC (x l) : Reaches machine (out c x (I :: l)) (out c (O :: x) l) :=
  ⟨1,by cases l <;> rfl⟩

theorem shift (q x l) : Reaches machine (ret q x (I :: l)) (ret c (wrap q x) l) := by
  cases q with
  | b => exact carryB _ _
  | c => exact carryC _ _

end Decidability.M4N2.Narrow.N43
