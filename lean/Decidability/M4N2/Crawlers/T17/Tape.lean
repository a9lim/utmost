import Utmost.Local
import Utmost.Orbit

/-!
# T17 at the right frontier

In G a 1 waits on the left of D. The remaining left half starts with
a stack of frames m = 0 and n = 01, nearest first. R and P scan this
stack leftwards from B with 011 pending and A with 1 pending.
A return to G keeps zero, one or two of the pending bits on the right.
-/

namespace Decidability.M4N2.Crawlers.T17

/-- Standard-format TM (4, 2): `1LA0LB_0LC---_0RA1RD_1LD0RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev block (x : Word) := O :: I :: I :: x

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Frame where
  | m | n
  deriving DecidableEq

abbrev Stack := List Frame

inductive Mode where
  | P | R | R0 | R1 | R01 | R11 | R111

inductive Tag where
  | bare | one | two
  deriving DecidableEq

open Frame Mode Tag

instance {p : Tag → Prop} [DecidablePred p] : Decidable (∀ q : Tag, p q) := by
  exact decidable_of_iff (p bare ∧ p one ∧ p two)
    ⟨fun h q => by cases q; exact h.1; exact h.2.1; exact h.2.2, fun h => ⟨h _, h _, h _⟩⟩

def stack : Stack → Word → Word
  | [], l => l
  | m :: w, l => O :: stack w l
  | n :: w, l => O :: I :: stack w l

def A (l r : Word) : Config 4 2 := .running 0 (Tape.atL l r)
def B (l r : Word) : Config 4 2 := .running 1 (Tape.atL l r)
def D (l r : Word) : Config 4 2 := .running 3 (Tape.atL l r)
def G (l r : Word) : Config 4 2 := .running 3 (Tape.atR (I :: l) r)

def start (l : Word) (a : Mode) (w : Stack) (r : Word) : Config 4 2 :=
  match a with
  | P => A (stack w l) (I :: r)
  | R => B (stack w l) (block r)
  | R0 => B (stack w l) (block (O :: r))
  | R1 => B (stack w l) (block (I :: r))
  | R01 => B (stack w l) (block (O :: I :: r))
  | R11 => B (stack w l) (block (I :: I :: r))
  | R111 => B (stack w l) (block (I :: I :: I :: r))

def finish (l : Word) (q : Tag) (w : Stack) (r : Word) : Config 4 2 :=
  match q with
  | bare => G (stack w l) r
  | one => G (stack w l) (I :: r)
  | two => G (stack w l) (I :: O :: r)

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  ((q == 0 || q == 3) && t.head == O && t.left.isEmpty) ||
  (q == 3 && t.right.isEmpty &&
    match t.left with
    | 1 :: 0 :: 1 :: _ => true
    | 1 :: _ => t.head == O
    | _ => false)

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

theorem periodA (r) : run machine 1 (A [] r) = A [] (I :: r) := rfl
theorem periodD (r) : run machine 1 (D [] r) = D [] (I :: r) := rfl
theorem periodG (l) : run machine 3 (G l []) = G (O :: l) [] := rfl
theorem periodN (l) : run machine 16 (G (O :: I :: l) [I]) =
    G (O :: I :: O :: O :: l) [I] := rfl

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l,i,r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k,hk⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run machine k (.running q ⟨l,i,r⟩)).isHalted) ?_ hk
  symm
  rcases h with ⟨⟨rfl | rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,h⟩
  · exact not_halted_of_period (A []) (I :: ·) 1 (by decide) (fun _ => rfl) periodA k _
  · exact not_halted_of_period (D []) (I :: ·) 1 (by decide) (fun _ => rfl) periodD k _
  split at h
  · rcases bit i with rfl | rfl
    · exact not_halted_of_period (fun l => G l []) (O :: ·) 3 (by decide)
        (fun _ => rfl) periodG k _
    · exact not_halted_of_period (fun l => G (O :: I :: l) [I]) (O :: O :: ·)
        16 (by decide) (fun _ => rfl) periodN k _
  · have e := beq_iff_eq.mp h
    subst i
    exact not_halted_of_period (fun l => G l []) (O :: ·) 3 (by decide)
      (fun _ => rfl) periodG k _
  contradiction

theorem endG (l) : Settles (G l []) := by
  refine ⟨0, ?_⟩
  change perpetual 3 ⟨I :: l, O, []⟩ = true
  simp only [perpetual]
  split <;> try rfl
  rename_i h
  exact (h l rfl).elim

theorem readO (l r) : Reaches machine (G l (O :: r)) (G (O :: l) r) :=
  ⟨3,by cases r <;> rfl⟩

theorem readII (l r) : Reaches machine (G l (I :: I :: r)) (G (O :: I :: l) r) :=
  ⟨2,by cases r <;> rfl⟩

theorem readIOO (l r) : Reaches machine (G l (I :: O :: O :: r))
    (B l (block (I :: r))) := ⟨6,by cases l <;> rfl⟩

theorem readIOI (l r) : Reaches machine (G l (I :: O :: I :: r))
    (B l (block (O :: r))) := ⟨8,by cases l <;> rfl⟩

theorem lastI (l) : Reaches machine (G l [I]) (B l (block [I])) :=
  ⟨6,by cases l <;> rfl⟩

theorem lastIO (l) : Reaches machine (G l [I,O]) (B l (block [I])) :=
  ⟨6,by cases l <;> rfl⟩

theorem nR (l r) : Reaches machine (B (O :: I :: l) (block r))
    (G (O :: I :: O :: O :: l) r) := ⟨10,by cases r <;> rfl⟩

theorem nP (l r) : Reaches machine (A (O :: I :: l) (I :: r)) (B l (block r)) :=
  ⟨2,by cases l <;> rfl⟩

theorem mP (l r) : Reaches machine (A (O :: l) (I :: r)) (A l (I :: I :: r)) :=
  ⟨1,by cases l <;> rfl⟩

theorem mR (l r) : Reaches machine (B (O :: O :: l) (block r))
    (A (O :: l) (I :: block r)) := ⟨3,rfl⟩

end Decidability.M4N2.Crawlers.T17
