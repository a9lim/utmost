import Decidability.M4N2.CDScan.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the shared scan

The input 0w starts in D. The frontier configuration is C on a
blank with right word 0w and no cells left of the head. It writes
the extra 1 which acts on the result of the scan.
-/

namespace Decidability.M4N2.CDScan

open Variant Out Utmost

/-- #33 `---1LB_1LA1LC_1RD0LC_0RC0LA`, M6 `---1LB_1LA0LC_1RD0LC_0RC0LA`
and M7 `---1LB_1LA1RC_1RD0LC_0RC0LA`. -/
def machine (v : Variant) : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step 1 .L 1
  | 1, 0 => .step 1 .L 0
  | 1, 1 => match v with
    | plain => .step 1 .L 2
    | clear => .step 0 .L 2
    | turn => .step 1 .R 2
  | 2, 0 => .step 1 .R 3
  | 2, 1 => .step 0 .L 2
  | 3, 0 => .step 0 .R 2
  | 3, 1 => .step 0 .L 0
  | _, _ => .halt

def scan (w l : Word) : Config 4 2 := .running 3 ⟨l,O,w⟩

def left (q : Fin 4) (l w : Word) : Config 4 2 := .running q (Tape.atL l w)

def out (l : Word) : Out → Config 4 2
  | a x => left 0 l x
  | b x => left 1 l (I :: x)
  | c x => left 2 l x

abbrev wall (w) := left 2 [] (O :: w)

theorem one (v x l) : Reaches (machine v) (scan (I :: x) l) (scan x (I :: l)) :=
  ⟨3,rfl⟩

theorem pair (v x l) : Reaches (machine v) (scan (P x) l) (scan x (T l)) :=
  ⟨2,rfl⟩

theorem pushed (v l t) : Reaches (machine v) (out (I :: l) t) (out l (push v t)) := by
  cases t with
  | a | c => exact ⟨1,by cases l <;> rfl⟩
  | b =>
    cases v with
    | plain | clear => exact ⟨1,by cases l <;> rfl⟩
    | turn => exact ⟨3,by cases l <;> rfl⟩

theorem resume {v t y} (p : Resume v t y) (l) :
    Reaches (machine v) (out (T l) t) (scan y (I :: l)) := by
  cases p with
  | onC => exact ⟨2,rfl⟩
  | onB n =>
    cases v with
    | plain => exact False.elim (n rfl)
    | clear => exact ⟨2,rfl⟩
    | turn => exact ⟨4,rfl⟩

theorem Eval.sound {v x t} (p : Eval v x t) (l) :
    Reaches (machine v) (scan x l) (out l t) := by
  induction p generalizing l with
  | hit => exact ⟨5,by cases l <;> rfl⟩
  | one _ g => exact (CDScan.one _ _ _).trans ((g _).trans (pushed _ _ _))
  | pass _ g => exact (pair _ _ _).trans ((g _).trans ⟨2,by cases l <;> rfl⟩)
  | keep e _ g =>
    subst v
    exact (pair _ _ _).trans ((g _).trans ⟨4,by cases l <;> rfl⟩)
  | call _ p _ g h =>
    exact (pair _ _ _).trans ((g _).trans ((resume p _).trans
      ((h _).trans (pushed _ _ _))))

theorem Return.sound {v x y} (p : Return v x y) :
    Reaches (machine v) (wall x) (wall y) := by
  obtain ⟨t,g,h⟩ := p
  have e : out [] (push v t) = wall y := by
    cases h with
    | onC => rfl
    | onB n => simp only [push, if_neg n]; rfl
  rw [← e]
  exact (Reaches.of_step (show step (machine v) (wall x) = scan x [I] from rfl)).trans
    ((g.sound _).trans (pushed _ _ _))

/-- A nonempty cycle of word transformations may preserve a
prefix while growing an arbitrary suffix. A return always costs
at least one transition since it changes the length. -/
theorem perpetual {v} (f : Word → Word) (next : Word → Word)
    (step : ∀ s, Reaches (machine v) (wall (f s)) (wall (f (next s))))
    (diff : ∀ s, f s ≠ f (next s)) (s) :
    ¬ Halts (machine v) (wall (f s)) := by
  rintro ⟨k,h⟩
  induction k generalizing s with
  | zero => cases h
  | succ k ih =>
    obtain ⟨n,g⟩ := step s
    cases n with
    | zero =>
      have e : f s = f (next s) :=
        congrArg (fun c : Config 4 2 => match c with
          | .running _ t => t.right.drop 1
          | .halted _ => []) g
      exact diff s e
    | succ n =>
      apply ih (next s)
      rw [← g, ← run_add, show n+1+k = k+1+n by omega, run_add]
      cases e : run (machine v) (k+1) (wall (f s)) with
      | running => rw [e] at h; cases h
      | halted => rw [run_halted]; rfl

end Decidability.M4N2.CDScan
