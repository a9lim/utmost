import Decidability.M4N2.Few.F5.EastLive

/-!
# A live block return of #5 with arbitrary suffix

The live cases cannot just be discarded. The witness below starts
with 28 blocks, gives a live XXX result and never returns again.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

open Letter Exit

theorem G.append {w x} (h : G w x) (r) : G (w ++ r) (x ++ r) := by
  induction h with
  | last => exact .last
  | more _ ih => exact .more ih

theorem Exit.append_m (r : Letters) (t : Exit Letters) :
    (m t).map (· ++ r) = m (t.map (· ++ r)) := by cases t <;> rfl

theorem F.append {w e} (h : F w e) (r) : F (w ++ r) (e.map (· ++ r)) := by
  induction h using F.rec (motive_2 := fun u t _ =>
      N (u.map (· ++ r)) (t.map (· ++ r))) with
  | glide g => exact .glide (g.append r)
  | xxx _ _ _ a b c => exact .xxx a b c
  | xxy _ _ _ a b c =>
    rw [Exit.append_m] at c
    exact .xxy a b c
  | pass => exact .pass
  | again _ g =>
    rw [Exit.append_m]
    exact .again g

namespace Example

def glide : Letters → Option Letters
  | [] => none
  | Y :: w => some (X :: Y :: X :: X :: w)
  | X :: w => (glide w).map putX

abbrev Probe := Letters → Option (Exit Letters)

def resume (f : Probe) : Exit Letters → Option (Exit Letters)
  | b x => some (b (Y :: x))
  | a x => (f (X :: x)).map m

def probe : Nat → Probe
  | 0, _ => none
  | _+1, X :: Y :: w => (glide w).map b
  | n+1, X :: X :: d :: w =>
    (probe n w).bind fun u => (resume (probe n) u).bind fun v =>
      resume (probe n) (match d with | X => v | Y => m v)
  | _+1, _ => none

variable {p x : Letters} {e t : Exit Letters}

theorem glide_sound (h : glide p = some x) : G p x := by
  induction p generalizing x with
  | nil => cases h
  | cons d p ih =>
    cases d with
    | Y => cases h; exact .last
    | X =>
      simp only [glide, Option.map_eq_some_iff] at h
      obtain ⟨_, g, rfl⟩ := h
      exact .more (ih g)

def Sound (f : Probe) := ∀ {p e}, f p = some e → F p e

theorem resume_sound {f} (s : Sound f) (h : resume f e = some t) : N e t := by
  cases e with
  | b => cases h; exact .pass
  | a =>
    simp only [resume, Option.map_eq_some_iff] at h
    obtain ⟨_, g, rfl⟩ := h
    exact .again (s g)

theorem sound (n) : Sound (probe n) := by
  induction n with
  | zero => intro p e h; cases h
  | succ n ih =>
    intro p e h
    match p with
    | X :: Y :: w =>
      simp only [probe, Option.map_eq_some_iff] at h
      obtain ⟨_, g, rfl⟩ := h
      exact .glide (glide_sound g)
    | X :: X :: d :: w =>
      simp only [probe, Option.bind_eq_some_iff] at h
      obtain ⟨_, g, _, a, b⟩ := h
      cases d with
      | X => exact .xxx (ih g) (resume_sound ih a) (resume_sound ih b)
      | Y => exact .xxy (ih g) (resume_sound ih a) (resume_sound ih b)
    | [] | [X] | [X, X] | Y :: _ => cases h

def seed : Letters :=
  [X, X, Y, X, X, Y, X, Y, X, X, Y, Y, Y, Y, X, X, X, X, Y, X, Y, X, Y, Y, Y]

def first : Letters :=
  [Y, Y, X, X, X, X, X, Y, X, X, X, X, Y, X, X, X, Y, X, X, Y, Y, X, X, X, Y, X, X]

def second : Letters :=
  [X, Y, X, X, X, X, X, X, X, Y, X, X, X, X, Y, X, X, X, Y, X, X, Y, Y, X, X, X, Y, X, X]

def third : Letters :=
  [X, Y, X, X, Y, Y, Y, X, X, X, X, X, Y, X, X, X, X, X, Y, X, X, Y, Y, X, X, X, Y, X, X]

theorem phase1 (r) : F (seed ++ r) (a (first ++ r)) :=
  (sound 24 (p := seed) (e := a first) (by decide +kernel)).append r

theorem phase2 (r) : F (X :: first ++ r) (b (second ++ r)) :=
  (sound 24 (p := X :: first) (e := b second) (by decide +kernel)).append r

theorem phase3 (r) : F (X :: second ++ r) (a (third ++ r)) :=
  (sound 24 (p := X :: second) (e := a third) (by decide +kernel)).append r

theorem live (r) : Live (third ++ r) :=
  .xxx (phase1 r) (phase2 r) (phase3 r)

theorem step (r) : Next (X :: third ++ r) (X :: X :: X :: seed ++ r) :=
  .xxx (phase1 r) (.again (phase2 r)) (.again (phase3 r))

theorem stop (r) : ¬ Next x (X :: third ++ r) := by
  intro h
  cases h with
  | xxy a _ _ =>
    cases a with
    | xxy b _ _ => cases b

end Example

end Decidability.M4N2.Few.F5.East
