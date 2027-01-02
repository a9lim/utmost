import Decidability.M4N2.Gliders.T19M7.Programs.TriBuffer

/-!
# Detecting all terminating runs using the negative interpreter
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

theorem hit_call (p : EvalT (jump b) x hit) (w : Word) :
    ∃ s, Trace b (callT x,w) (callT e,s) := by
  generalize he : hit=v at p
  induction p generalizing w with
  | endWord => exact ⟨_,.same _⟩
  | marker | zeroMore | oneExit => contradiction
  | zeroEnd _ ih =>
    obtain ⟨_,g⟩ := ih (O::O::w) rfl
    exact ⟨_,.more (.zero _ _) g⟩
  | oneEnd _ ih =>
    obtain ⟨_,g⟩ := ih (I::O::w) rfl
    exact ⟨_,.more (.one _ _) g⟩
  | zeroExit p _ _ ih =>
    obtain ⟨_,g⟩ := ih w he
    cases g with
    | more m t =>
      cases m
      exact ⟨_,.more (.zero _ _) (((Trace.returned p (by simp) _).last (.tickN _ _)).join t)⟩
  | @oneMore x y r p _ _ ih =>
    cases r <;> try contradiction
    obtain ⟨_,g⟩ := ih (I::w) rfl
    exact ⟨_,.more (.one _ _)
      ((((Trace.returned p (by simp) _).last (.turnD _ _)).last (.tickN _ _)).join g)⟩

def Ends (b : W) (f : Engine.Pair) := ∃ g, Trace b f g ∧ End g

theorem Ends.pre (h : Ends b g) (p : Trace b f g) : Ends b f := by
  obtain ⟨_,a,t⟩ := h
  exact ⟨_,p.join a,t⟩

theorem invoke (p : EvalT (jump b) x v) (d : v≠hit) (w : Word) :
    Trace b (go (exit x),O::w) (go (turn v),w) := by
  have a := (Hop.tickN (b:=b) x w).trace.join (Trace.returned p d _)
  cases v with
  | hit => contradiction
  | nextW => exact a.last (.turnD _ _)
  | exit => exact a.last (.turnN _ _)

theorem run_end (p : Suffix.Run (jump b) u w v) : Ends b (go u,w) := by
  induction p with
  | nil => exact ⟨_,.same _,.data _⟩
  | @one u _ w _ ih =>
    cases u with
    | hit => exact ⟨_,.same _,.hit _⟩
    | nextW => exact ih.pre (Hop.turnD _ _).trace
    | exit => exact ih.pre (Hop.turnN _ _).trace
  | @zero u r v w a _ ih =>
    cases a with
    | stay => exact ⟨_,.same _,.hit _⟩
    | skip => exact ih.pre (Hop.tickD _ _).trace
    | @work x a f =>
      cases a with
      | hit =>
        obtain ⟨_,t⟩ := hit_call f (I::w)
        exact ⟨_,.more (.tickN _ _) t,.empty _⟩
      | nextW | exit => exact ih.pre (invoke f (by simp) _)

theorem ends (p : Meaning b f.1 f.2 v) : Ends b f := by
  obtain ⟨c,w⟩ := f
  cases c with
  | go => exact run_end p
  | callT x =>
    obtain ⟨r,h,g⟩ := p
    cases r with
    | hit =>
      obtain ⟨_,a⟩ := hit_call h w
      exact ⟨_,a,.empty _⟩
    | nextW | exit => exact (run_end g).pre (Trace.returned h (by simp) _)

theorem End.result (a : End f) (b : W) : ∃ v, Meaning b f.1 f.2 v := by
  cases a with
  | data => exact ⟨_,Suffix.Run.nil _⟩
  | empty => exact ⟨_,_,.endWord,Engine.stopped _ _⟩
  | hit => exact ⟨_,Engine.stopped _ _⟩

theorem Ends.result (a : Ends b f) : ∃ v, Meaning b f.1 f.2 v := by
  obtain ⟨g,t,h⟩ := a
  obtain ⟨v,p⟩ := h.result b
  obtain ⟨_,_⟩ := f
  obtain ⟨_,_⟩ := g
  exact ⟨_,t.sameResult.run_iff.mpr p⟩

theorem negative (f : Engine.Pair) : Ends e f := by
  obtain ⟨c,w⟩ := f
  cases c with
  | go u =>
    obtain ⟨_,p⟩ := run_total u w
    exact run_end (b:=e) p
  | callT x =>
    obtain ⟨v,h⟩ := solve x
    obtain ⟨_,g⟩ := run_total v w
    exact ends (b:=e) (f:=(callT x,w)) ⟨_,h,g⟩

theorem finite_iff (f : Engine.Pair) :
    (∃ v, Meaning (i e) f.1 f.2 v) ↔ ∃ k, Nominal (load f k) := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨g,t,a⟩ := ends p
    have d : Done f (total g-total f) :=
      ⟨g,t,a,by have := t.mono; omega⟩
    exact ⟨_,d.at_cost⟩
  · rintro ⟨_,h⟩
    obtain ⟨_,_,_,t,a,_⟩ := h.bound
    exact Ends.result ⟨_,t,a⟩

theorem blank_iff (f : Engine.Pair) :
    Blank f ↔ ∀ k, ¬Nominal (load f k) := by
  rw [←not_exists,←finite_iff]
  exact ⟨fun p ⟨_,g⟩ => p _ g,fun h _ p => h ⟨_,p⟩⟩

theorem at_end (a : Trace e f g) (p : End g) : Nominal f ↔ total g=total f := by
  constructor
  · rintro ⟨_,t,u,d⟩; cases End.join a t p u; exact d
  · exact fun d => ⟨_,a,p,d⟩

theorem first_at_data (a : Trace (i e) f (go v,[]))
    (p : total (go v,[])=total f+n) (k) :
    Trace e (load f (n+k)) (go (add v (pad k)),[]) := by
  have t := carry_trace a k
  rw [p,Nat.add_sub_cancel_left,Nat.add_comm k] at t
  exact t

theorem first_at_hit (a : Trace (i e) f (callT e,s))
    (p : total (callT e,s)=total f+n) :
    Trace e (load f n) (callT e,O::O::s) := by
  have t := carry_trace a 0
  rw [p,Nat.add_sub_cancel_left,Nat.zero_add] at t
  exact t.last (.zero _ _)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
