import Decidability.M4N2.Gliders.T19M7.Tiles.M7Tiles

/-!
# The finite script and its recursive subroutine

One interpreter call can execute a whole nested loop. A repeated
active argument certifies failure of every finite evaluation.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Tiles

open Utmost Val

variable {a b v : Val} {w x y z r : Word} {n : Nat}

abbrev Solver := Word → Option Val

def applyOne (f : Solver) : Val → Option Val
  | halt => some halt
  | c x => some (c (R :: x))
  | d x => (f x).map turn

def Knows (f : Solver) : Prop := ∀ x v, f x = some v ↔ H x v

def play (f : Solver) : Word → Val → Bool
  | [], v => decide (v = halt)
  | i :: w, v =>
    if i = O then play f w (turn v)
    else match applyOne f v with
    | .none => false
    | some a => play f w a

variable {f : Solver}

theorem one_iff (p : Knows f) : applyOne f a = some b ↔ One a b := by
  constructor
  · intro h
    cases a with
    | halt => cases h; exact .stop
    | c => cases h; exact .keep _
    | d x =>
      obtain ⟨_,q,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .call ((p _ _).mp q)
  · intro h
    cases h with
    | stop | keep => rfl
    | call h => rw [applyOne,(p _ _).mpr h]; rfl

theorem play_iff (p : Knows f) (w : Word) (v : Val) :
    play f w v = true ↔ Accept v w := by
  induction w generalizing v with
  | nil =>
    simp only [play,decide_eq_true_eq]
    exact ⟨fun e => e.symm ▸ Accept.done, by intro a; cases a; rfl⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · simp only [play,if_true,ih]
      exact ⟨.zero,by intro h; cases h; assumption⟩
    rw [play,if_neg (by decide : I ≠ O)]
    constructor
    · split
      · intro h; contradiction
      · rename_i t e
        exact fun h => .one ((one_iff p).mp e) ((ih _).mp h)
    · intro h
      cases h with
      | one z t =>
        rw [(one_iff p).mpr z]
        exact (ih _).mpr t

theorem guard_of_knows (p : Knows f) : Guard (fun w => play f w (d [])) :=
  fun _ => play_iff p _ _

theorem decided_of_knows (p : Knows f) :
    MachineDecidedBy Sister.M (Sister.decideWith (reduce (guard_of_knows p))) :=
  decided (guard_of_knows p)

def probe : Nat → Solver
  | 0, _ => Option.none
  | _+1, [] => some halt
  | n+1, i :: x =>
    if i = R then some (turn (turn (carry x))) else
    ((probe n x).bind (applyOne (probe n))).bind (applyOne (probe n))

theorem probe_ok (n : Nat) : ∀ x v, probe n x = some v → H x v := by
  induction n with
  | zero => intro x v h; contradiction
  | succ n ih =>
    have step : ∀ a b, applyOne (probe n) a = some b → One a b := by
      intro a b h
      cases a with
      | halt => cases h; exact .stop
      | c => cases h; exact .keep _
      | d =>
        obtain ⟨_,q,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .call (ih _ _ q)
    intro x v h
    cases x with
    | nil => cases h; exact .empty
    | cons i x =>
      rcases bitRP i with rfl | rfl
      · cases h; exact .last x
      rw [probe,if_neg (by decide : P ≠ R)] at h
      obtain ⟨b,e,g⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,u,r⟩ := Option.bind_eq_some_iff.mp e
      exact .pair (ih _ _ u) (step _ _ r) (step _ _ g)

/-- Child u x means that evaluating H x requires evaluating H u. -/
inductive Child : Word → Word → Prop where
  | sub (x : Word) : Child x (P :: x)
  | left {x u : Word} : H x (d u) → Child u (P :: x)
  | right {x u : Word} {a : Val} : H x a → One a (d u) → Child u (P :: x)

def Need (a : Val) (Q : Word → Prop) : Prop :=
  match a with
  | d u => Q u
  | _ => True

theorem H.access (p : H x v) : Acc Child x := by
  refine H.rec (motive_1 := fun x _ _ => Acc Child x)
    (motive_2 := fun a _ _ => Need a (Acc Child)) ?_ ?_ ?_ ?_ ?_ ?_ p
  · exact .intro _ (by intro y e; cases e)
  · intro x
    exact .intro _ (by intro y e; cases e)
  · intro x a b v h g _ u j k
    constructor
    intro y e
    cases e with
    | sub => exact u
    | left r => cases h.unique r; exact j
    | right r s =>
      cases h.unique r
      cases g.unique s
      exact k
  · exact True.intro
  · exact fun _ => True.intro
  · exact fun _ a => a

theorem has_one (a : Val) (p : Need a (fun x => ∃ v, H x v)) : ∃ v, One a v := by
  cases a with
  | halt => exact ⟨_,.stop⟩
  | c x => exact ⟨_,.keep x⟩
  | d x =>
    obtain ⟨_,e⟩ := p
    exact ⟨_,.call e⟩

theorem access_iff (x : Word) : Acc Child x ↔ ∃ v, H x v := by
  refine ⟨?_,fun ⟨_,h⟩ => h.access⟩
  intro p
  induction p with
  | intro x _ ih =>
    cases x with
    | nil => exact ⟨_,.empty⟩
    | cons i x =>
      rcases bitRP i with rfl | rfl
      · exact ⟨_,.last _⟩
      obtain ⟨a,g⟩ := ih _ (.sub _)
      obtain ⟨b,e⟩ := has_one a (by
        cases a with
        | d => exact ih _ (.left g)
        | _ => exact True.intro)
      obtain ⟨v,q⟩ := has_one b (by
        cases b with
        | d => exact ih _ (.right g e)
        | _ => exact True.intro)
      exact ⟨_,.pair g e q⟩

theorem repeats (h : Child x x) : ¬ Acc Child x := by
  intro p
  induction p with
  | intro _ _ ih => exact ih _ h h

theorem trapped (h : Child x x) (r : Word) : ¬ Halts M (beginH x r) :=
  no_answer (fun e => repeats h ((access_iff x).mpr e)) r

theorem closed (h : Child x x) : ¬∃ v, H x v := fun h' => repeats h ((access_iff x).mpr h')

def endBlock : Word := [P,R,R,P,R,R,P,R]
def loopBody (i : Nat) : Word := put R (2*i+1) endBlock
def loopArg (i : Nat) : Word := P :: loopBody i
def middle (i : Nat) : Word := put P (i+1) [R,R,R,P,R,R,P,R]

theorem first_body (i : Nat) : H (loopBody i) (d (middle i)) := by
  have g : carry (put R (2*i) endBlock) = d (put P i [R,R,R,P,R,R,P,R]) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,put,put,carry,if_neg (by decide : R ≠ P),carry,
        if_neg (by decide : R ≠ P),ih]
      rfl
  have t := H.last (put R (2*i) endBlock)
  rw [g] at t
  exact t

theorem middle_zero : H (middle 0) (c (loopBody 0)) :=
  probe_ok 12 _ _ (by decide +kernel)

theorem second_body (i : Nat) : H (middle i) (c (loopBody i)) := by
  induction i with
  | zero => exact middle_zero
  | succ i ih =>
    rw [loopBody,Nat.mul_succ,show 2*i+2+1 = 2*i+1+2 by omega,put,put]
    exact .pair ih (.keep _) (.keep _)

theorem loop (i : Nat) : Child (loopArg i) (loopArg i) :=
  .right (first_body i) (.call (second_body i))

theorem forever (i : Nat) (r : Word) : ¬ Halts M (beginH (loopArg i) r) :=
  trapped (loop i) r

end Decidability.M4N2.Gliders.Scan.T19.Power.Tiles
