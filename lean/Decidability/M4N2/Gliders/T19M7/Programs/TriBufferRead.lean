import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferEval
import Decidability.M4N2.Gliders.T19M7.Gaps.TriWindow

/-!
# Translating arbitrary M7 trit configurations into binary programs

Every positive-endpoint question needs at most one negative trace
before yielding a complete answer or a binary M7 question.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

inductive Reply where
 | value (v : Tri.Result)
 | defer (w : Word)
 deriving Repr

def Reply.has : Reply → Tri.Result → Prop
 | .value v, u => u=v
 | .defer w, u => Full w u

def equivalent (f : Engine.Pair) (d : Reply) :=
  ∀ v, Meaning (i e) f.1 f.2 v ↔ d.has v

theorem transfer (a : Trace (i e) f g) : ∀ v, Meaning (i e) f.1 f.2 v ↔ Meaning (i e) g.1 g.2 v := by
  obtain ⟨_,_⟩ := f
  obtain ⟨_,_⟩ := g
  exact fun _ => a.sameResult.run_iff

theorem from_trace {d₀ : Reply} (t : Trace (i e) f g) (p : equivalent g d₀) : equivalent f d₀ :=
  fun _ => (transfer t _).trans (p _)

theorem data_eq (t : Trace (i e) f (go v,[])) :
    equivalent f (.value v) := by
  apply from_trace t
  intro u
  change Suffix.Run push v [] u ↔ u=v
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil _

theorem hit_eq (t : Trace (i e) f (callT e,s)) :
    equivalent f (.value hit) := by
  apply from_trace t
  intro v
  constructor
  · rintro ⟨_,h,g⟩
    cases h
    exact Suffix.Run.det g (Engine.stopped _ _)
  · rintro rfl
    exact ⟨_,.endWord,Engine.stopped _ _⟩

theorem hit_go (p : f.1=go hit) : equivalent f (.value hit) := by
  obtain ⟨c,w⟩ := f
  cases p
  intro v
  exact ⟨fun h => Suffix.Run.det (q:=push) h (Engine.stopped _ _),
    fun h => by change v=hit at h; rw [h]; exact Engine.stopped _ _⟩

theorem at_site (j s) :
    equivalent (site (2*j+1) s) (.defer (wrap j s)) := by
  rw [site,Band.tail1]
  have p : Trace (i e) (Lap.Site j s) (Lap.After j s) := (Hop.marker _ _).trace
  exact fun v => (transfer p v).trans (transfer (Travel.init j s) v).symm

theorem positive_zero (p : Record f 0 s) : equivalent f (.value hit) :=
  hit_eq (s:=s) p.visit

theorem positive_odd (p : Record f (2*j+1) s) : equivalent f (.value hit) := by
  apply from_trace p.receipt.1
  rw [site,Band.tail0]
  have a : ∀ k w, ∃ l, Trace (i e) (callT (Block.zeros k e),w) (callT e,l) :=
    fun k w => hit_call (zero_hit k) w
  obtain ⟨_,t⟩ := a j (I::O::s)
  exact hit_eq (.more (.one _ _) t)

theorem positive_even (p : Record f (2*j+2) s) :
    equivalent f (.defer (wrap j s)) := from_trace p.receipt.1 (at_site j s)

def atCall (n : Nat) (s : Word) : Reply :=
  if n=0 ∨ n%2=1 then .value hit else .defer (wrap (n/2-1) s)

theorem at_call (p : Record f n s) : equivalent f (atCall n s) := by
  rcases natCases n with ⟨j,rfl⟩|⟨j,rfl⟩
  · cases j with
    | zero => exact positive_zero p
    | succ j =>
      rw [atCall,if_neg (by omega),show 2*(j+1)/2-1=j by omega]
      rw [Nat.mul_succ] at p
      exact positive_even p
  · rw [atCall,if_pos (by omega)]
    exact positive_odd p

theorem data_add (p : Trace e f (go v,[])) (a : total f=total (go v,[])+n) :
    equivalent f (.value (add v (Short.pad n))) := by
  obtain ⟨d,l,q⟩ := p.lift
  have t := q (i e) e
  rw [grow_nil] at t
  rw [show n=d by omega]
  exact data_eq t

def read : Engine.Pair → Nat → Reply
 | (go v,_), n => .value (add v (Short.pad n))
 | (callT _,s), n => atCall n s

def compile (f : Engine.Pair) := read (evaluate f) (loss f)

theorem compile_ok (f) : equivalent f (compile f) := by
  obtain ⟨a,d⟩ := evaluate_result f
  unfold compile loss
  generalize evaluate f=g at *
  obtain ⟨k,h,_⟩ := a.lift
  rw [show total f-total g=k by omega]
  cases d with
  | hit => exact hit_go ((untouched a).mpr rfl)
  | empty => exact at_call ⟨a,h⟩
  | data => exact data_add a h

theorem equivalent.blank {d₀ : Reply} (h : equivalent f d₀) :
    Blank f ↔ ∀ v, ¬d₀.has v :=
  ⟨fun g v p => g v ((h v).mpr p),fun g v p => g v ((h v).mp p)⟩

theorem live_at_call (p : Record f (2*j+2) s) :
    Blank f ↔ Lap.LiveAt (Double.Seven.start (wrap j s)) := by
  rw [(positive_even p).blank]
  exact ⟨fun h => Lap.Blank.live h,fun h => h.blank⟩

theorem calls (x v) :
    PCall x v ↔ (compile (callT x,[])).has v := by
  rw [←compile_ok]
  constructor
  · exact fun p => ⟨_,p,.nil _⟩
  · rintro ⟨_,p,q⟩
    cases q; exact p

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
