import Decidability.M4N2.Few2.F8.All
import Decidability.M4N2.Few2.F8.Left

/-!
# The remaining orbit of #8

On entering a new blank cell in B, run the left scan. Only
tag d can restart, and the next word is the d payload with a
single leading one. No condition on the right half is needed
for the scan lemma itself.
-/

namespace Decidability.M4N2.Few2.F8

open Tag Utmost

def right (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atR l w)

def Arrive (s : Config 4 2) (w : Word) : Tag → Prop
  | halt => Settles s
  | b x => Reaches machine s (right 1 x w)
  | d x => Reaches machine s (right 3 x w)

variable {l x y : Word} {r : Tag}

theorem overX (v w) :
    Reaches machine (left 2 (X v) w) (left 2 v (Q w)) :=
  ⟨3,by cases v <;> rfl⟩

theorem overOne (v w) :
    Reaches machine (left 2 (I :: v) w) (left 2 v (O :: w)) :=
  ⟨1,by cases v <;> rfl⟩

theorem bounce (v w) :
    Reaches machine (right 1 v (O :: w)) (left 2 v (I :: w)) :=
  ⟨1,by cases v <;> rfl⟩

theorem G.sound (p : G l r) (w) : Arrive (left 2 l w) w r := by
  induction p generalizing w with
  | nil | zero | zeros => exact ⟨2,rfl⟩
  | short => exact ⟨5,rfl⟩
  | hit => exact ⟨5,by cases w <;> rfl⟩
  | skip _ ih => exact Rank.reaches_of_reaches (overX _ _) (ih _)
  | onB _ ih | onD _ ih =>
    exact (overX _ _).trans ((ih _).trans ⟨3,by cases w <;> rfl⟩)
  | end1 _ ih => exact Rank.reaches_of_reaches (overOne _ _) (ih _)
  | pass _ ih => exact (overOne _ _).trans ((ih _).trans ⟨1,by cases w <;> rfl⟩)
  | cut _ _ ih jh =>
    exact Rank.reaches_of_reaches ((overOne _ _).trans ((ih _).trans (bounce _ _))) (jh _)
  | backB _ _ ih jh | backD _ _ ih jh =>
    exact (overOne _ _).trans ((ih _).trans
      ((bounce _ _).trans ((jh _).trans ⟨1,by cases w <;> rfl⟩)))

def Jump (y w : Word) : Prop := ∃ x, G w (d x) ∧ y = I :: x

abbrev wall (w) := right 1 w []

theorem jump_sound (p : Jump y l) : Reaches machine (wall l) (wall y) := by
  obtain ⟨x,g,rfl⟩ := p
  exact (bounce l []).trans ((g.sound _).trans ⟨1,rfl⟩)

theorem jump_measure (p : Jump y l) :
    y.length = l.length + 1 ∧ bits y < 2 * bits l := by
  obtain ⟨x,g,rfl⟩ := p
  obtain ⟨le,lt⟩ : Falls l x := g.falls
  exact ⟨congrArg Nat.succ le, by change 2 * bits x + 1 < _; omega⟩

theorem left_out (l : Word) : ∃ t, G l t :=
  ⟨_,runG_sound _ _ (Nat.le_refl _)⟩

theorem finish_wall (h : Acc Jump l) : Settles (wall l) := by
  induction h with
  | intro w _ prev =>
    obtain ⟨t,g⟩ := left_out w
    cases t with
    | halt => exact Rank.reaches_of_reaches (bounce w []) (g.sound _)
    | b => exact Rank.reaches_of_reaches ((bounce w []).trans (g.sound _)) ⟨1,rfl⟩
    | d =>
      have p : Jump _ w := ⟨_,g,rfl⟩
      exact Rank.reaches_of_reaches (jump_sound p) (prev _ p)

abbrev Termination := ∀ w, Acc Jump w

structure Solved (w : Word) : Prop where
  b : ∀ l, Settles (right 1 l w)
  d : ∀ l, Settles (right 3 l w)

theorem Solved.c {w} (h : Solved w) (l) : Settles (left 2 l w) := by
  obtain ⟨t,g⟩ := left_out l
  cases t with
  | halt => exact g.sound _
  | b => exact Rank.reaches_of_reaches (g.sound _) (h.b _)
  | d => exact Rank.reaches_of_reaches (g.sound _) (h.d _)

theorem Solved.one {w} (h : Solved w) : Solved (I :: w) :=
  ⟨fun v => Rank.reaches_of_reaches ⟨1,by cases w <;> rfl⟩ (h.d (O :: v)),
   fun v => Rank.reaches_of_reaches ⟨1,by cases w <;> rfl⟩ (h.b (I :: v))⟩

theorem solved (h : Termination) (w) : Solved w := by
  induction w with
  | nil => exact ⟨fun l => finish_wall (h l),fun _ => ⟨0,rfl⟩⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun l => Rank.reaches_of_reaches (bounce l _) (ih.one.c l),
        fun v => Rank.reaches_of_reaches ⟨1,by cases w <;> rfl⟩ (ih.d (I :: v))⟩
    · exact ih.one

theorem settled (h : Termination) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,w⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1,rfl⟩
      · cases l with
        | nil => exact Rank.reaches_of_reaches ⟨1,rfl⟩ ((solved h (O :: I :: w)).b [])
        | cons i l => exact Rank.reaches_of_reaches ⟨1,rfl⟩ ((solved h (i :: I :: w)).b l)
    · exact (solved h (i :: w)).b l
    · exact (solved h w).c (i :: l)
    · exact (solved h (i :: w)).d l

def wallDecider (h : Termination) := decideByStop machine walk (settled h)

theorem code_decided_of_termination (h : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 257707655) (wallDecider h) := by
  rw [← code_eq,TM.ofCode_code]
  exact machineDecidedBy_of_stop walk_sound _

end Decidability.M4N2.Few2.F8
