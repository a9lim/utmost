import Decidability.M4N2.Gliders.T19M7.Cycles.TriCapped

/-!
# Moving between calls in the trit interpreter

A trace records actual productive steps of the interpreter. It cannot
continue after hit or when the program has finished.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}

inductive Hop (b : W) : Engine.Pair → Engine.Pair → Prop where
 | zero (x : W) (w : Word) : Hop b (callT (o x),w) (callT x,O :: O :: w)
 | one (x : W) (w : Word) : Hop b (callT (i x),w) (callT x,I :: O :: w)
 | marker (x : W) (w : Word) : Hop b (callT (t x),w) (go (nextW (t (jump b x))),w)
 | turnD (x : W) (w : Word) : Hop b (go (nextW x),I :: w) (go (exit x),w)
 | turnN (x : W) (w : Word) : Hop b (go (exit x),I :: w) (go (nextW (o x)),w)
 | tickD (x : W) (w : Word) : Hop b (go (nextW x),O :: w) (go (nextW (jump b x)),w)
 | tickN (x : W) (w : Word) : Hop b (go (exit x),O :: w) (callT x,I :: w)

inductive Trace (b : W) : Engine.Pair → Engine.Pair → Prop where
 | same (c : Engine.Pair) : Trace b c c
 | more {c d f : Engine.Pair} : Hop b c d → Trace b d f → Trace b c f

theorem Hop.step (e : Hop b f g) : Engine.step b f = g := by cases e <;> rfl

theorem Hop.det (d : Hop b f g) (e : Hop b f h) : g=h := d.step.symm.trans e.step

theorem Hop.append (d : Hop b (t₁,p) (t₂,q)) (s : Word) :
    Hop b (t₁,p++s) (t₂,q++s) := by
  cases d <;> constructor

theorem Hop.trace (d : Hop b f g) : Trace b f g := .more d (.same _)

theorem Trace.join (d : Trace b f g) (e : Trace b g h) : Trace b f h := by
  induction d with
  | same => exact e
  | more d _ ih => exact .more d (ih e)

theorem Trace.last (d : Trace b f g) (e : Hop b g h) : Trace b f h :=
  d.join e.trace

theorem Trace.append (d : Trace b (t₁,p) (t₂,q)) (s : Word) :
    Trace b (t₁,p++s) (t₂,q++s) := by
  generalize h₁ : (t₁,p) = f, h₂ : (t₂,q)=g at d
  induction d generalizing t₁ p with
  | same => cases h₁; cases h₂; exact .same _
  | @more c z f d _ ih =>
    cases h₁
    obtain ⟨t,w⟩ := z
    exact .more (d.append s) (ih rfl h₂)

theorem Trace.sameResult (d : Trace b f g) : Same b f g := by
  induction d with
  | same => exact fun _ _ => Iff.rfl
  | @more c g f u _ ih =>
    have a := Engine.correct b c
    rw [u.step] at a
    exact a.chain ih

theorem Trace.aligned (d : Trace b f g) (e : Trace b f h) :
    Trace b g h ∨ Trace b h g := by
  induction d with
  | same => exact .inl e
  | more d t ih =>
    cases e with
    | same => exact .inr (.more d t)
    | more e g =>
      cases d.det e
      exact ih g

theorem Trace.finished (d : Trace b (go v,[]) h) : h=(go v,[]) := by
  cases d with
  | same => rfl
  | more e => cases e

theorem Trace.observed (d : Trace e f (callT e,s)) : Boundary.Observe f s := by
  generalize he : (callT e,s) = g at d
  induction d with
  | same => subst_vars; exact .endAt _
  | more e _ ih =>
    apply Boundary.Observe.before
    rw [e.step]; exact ih he

theorem Trace.fromObservation (d : Boundary.Observe f s) : Trace e f (callT e,s) := by
  induction d with
  | endAt => exact .same _
  | @before f s d ih =>
    obtain ⟨t,w⟩ := f
    cases t with
    | callT x =>
      cases x with
      | e => exact (Boundary.dead w d).elim
      | o => exact .more (.zero _ _) ih
      | i => exact .more (.one _ _) ih
      | t => exact .more (.marker _ _) ih
    | go v =>
      cases w with
      | nil => exact ih
      | cons j w =>
        rcases bit j with rfl|rfl
        · cases v with
          | hit => exact (Boundary.dead _ d).elim
          | nextW => exact .more (.tickD _ _) ih
          | exit => exact .more (.tickN _ _) ih
        · cases v with
          | hit => exact (Boundary.dead _ d).elim
          | nextW => exact .more (.turnD _ _) ih
          | exit => exact .more (.turnN _ _) ih

theorem Trace.returned (d : EvalT (jump b) x v) (p : v≠hit) (w : Word) :
    Trace b (callT x,w) (go v,w) := by
  induction d generalizing w with
  | endWord | zeroEnd | oneEnd => contradiction
  | marker => exact (Hop.marker _ _).trace
  | zeroMore _ ih =>
    exact .more (.zero _ _) (((ih (by simp) _).last (.tickD _ _)).last (.tickD _ _))
  | zeroExit _ _ ih ih' =>
    have e := (ih (by simp) (O :: O :: w)).last (.tickN _ _)
    have f := ih' p w
    cases f with
    | more h t =>
      cases h
      exact .more (.zero _ _) (e.join t)
  | @oneMore x y v _ _ ih ih' =>
    have e := ((ih (by simp) (I :: O :: w)).last (.turnD _ _)).last (.tickN _ _)
    have f := ih' (by intro h; rw [h] at p; exact p rfl) (I :: w)
    apply Trace.more (.one _ _)
    apply e.join
    cases v with
    | hit => exact (p rfl).elim
    | nextW => exact f.last (.turnD _ _)
    | exit => exact f.last (.turnN _ _)
  | oneExit _ ih =>
    exact .more (.one _ _) (((ih (by simp) _).last (.turnN _ _)).last (.tickD _ _))

theorem Trace.eval (d : Suffix.Run (jump b) u w v) (p : v≠hit) (s : Word) :
    Trace b (go u,w++s) (go v,s) := by
  induction d with
  | nil => exact .same _
  | @one u v w d ih =>
    cases u with
    | hit => exact (d.start p rfl).elim
    | nextW => exact .more (.turnD _ _) (ih p)
    | exit => exact .more (.turnN _ _) (ih p)
  | @zero u r v w a d ih =>
    cases a with
    | stay => exact (d.start p rfl).elim
    | skip => exact .more (.tickD _ _) (ih p)
    | @work x a f =>
      have t : a≠hit := by rintro rfl; exact d.start p rfl
      have g := returned f t (I :: (w++s))
      apply Trace.more (.tickN _ _)
      apply g.join
      cases a with
      | hit => contradiction
      | nextW => exact .more (.turnD _ _) (ih p)
      | exit => exact .more (.turnN _ _) (ih p)

theorem Trace.positive (g : PCall x (nextW z)) (w : Word) :
    Trace (i e) (callT (i x),w) (callT z,I :: w) :=
  .more (.one _ _) (((returned g (by simp) _).last (.turnD _ _)).last (.tickN _ _))

abbrev Spins (x : W) := Trace (i e) (callT x,[]) (callT x,[I])

theorem spinDirect (g : Short.Direct x) : Spins (i x) :=
  Trace.positive g _

theorem spinZero (g : PCall x (nextW (o y))) (h : PCall y (exit x)) :
    Spins (o y) := by
  have t := (Trace.returned h (by simp) [O,O]).last (.tickN _ _)
  have f := Trace.positive g []
  cases f with
  | more m a =>
    cases m
    exact .more (.zero _ _) (t.join a)

theorem spin (p : Short.Around x) :
    Spins (i x) ∨ ∃ y, PCall x (nextW (o y)) ∧ PCall y (exit x) ∧ Spins (o y) := by
  rcases p with g|⟨y,g,h⟩
  · exact .inl (spinDirect g)
  · exact .inr ⟨_,g,h,spinZero g h⟩

/-- A final pending turn can be dropped on a trace between calls. -/
theorem Trace.dropTurn (d : Trace b (t₁,p ++ [I]) (callT x,q ++ [I])) :
    Trace b (t₁,p) (callT x,q) := by
  generalize h₁ : (t₁,p ++ [I]) = f, h₂ : (callT x,q ++ [I])=g at d
  induction d generalizing t₁ p with
  | same =>
    cases h₁
    cases Prod.mk.inj h₂
    rename_i a t
    cases a
    cases List.append_cancel_right t
    exact .same _
  | @more c z f d u ih =>
    cases h₁; cases h₂
    cases t₁ with
    | callT y =>
      cases d with
      | zero => exact .more (.zero _ _) (ih (p:=O::O::p) rfl rfl)
      | one => exact .more (.one _ _) (ih (p:=I::O::p) rfl rfl)
      | marker => exact .more (.marker _ _) (ih rfl rfl)
    | go v =>
      cases p with
      | nil =>
        cases d <;> cases u.finished
      | cons j p =>
        rw [List.cons_append] at d
        cases d with
        | tickD => exact .more (.tickD _ _) (ih rfl rfl)
        | tickN => exact .more (.tickN _ _) (ih (p:=I::p) rfl rfl)
        | turnD => exact .more (.turnD _ _) (ih rfl rfl)
        | turnN => exact .more (.turnN _ _) (ih rfl rfl)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel
