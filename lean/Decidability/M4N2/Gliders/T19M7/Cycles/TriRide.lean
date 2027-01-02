import Decidability.M4N2.Gliders.T19M7.Cycles.TriDuality

/-!
# Restarting the T19 orbit

Between calls the terminal data state D(x) restarts as H(x) at the
empty program. Appending a turn and k zeros implements k such restarts.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

abbrev Call (x : W) : Engine.Pair := (callT x,[])
abbrev Out (x : W) : Engine.Pair := (go (nextW x),[])

inductive Ride : Nat → Engine.Pair → Engine.Pair → Prop where
 | plain {f g : Engine.Pair} : Trace e f g → Ride 0 f g
 | restart {k : Nat} {x : W} {f g : Engine.Pair} : Trace e f (Out x) → Ride k (Call x) g → Ride (k+1) f g

theorem Ride.before (p : Ride k g h) (t : Trace e f g) : Ride k f h := by
  cases p with
  | plain d => exact .plain (t.join d)
  | restart d a => exact .restart (t.join d) a

theorem Ride.join (p : Ride k f g) (q : Ride j g h) : Ride (k+j) f h := by
  induction p with
  | plain d => rw [Nat.zero_add]; exact q.before d
  | restart d _ ih => rw [Nat.succ_add]; exact .restart d (ih q)

theorem Ride.end (p : Ride k f g) (t : Trace e g h) : Ride k f h :=
  p.join (.plain t)

theorem Ride.last (p : Ride k f (Out x)) : Ride (k+1) f (Call x) :=
  p.join (.restart (.same _) (.plain (.same _)))

theorem Ride.bound (p : Ride k f g) : total g ≤ total f+k := by
  induction p with
  | plain d => exact decrease d
  | @restart k x f g t _ ih =>
    have a : width x ≤ total f := decrease t
    change total g ≤ width x+1+k at ih
    omega

theorem Ride.first (p : Ride k f g) (d : Clean f.1) (h : total g < total f+k) :
    ∃ n w a b, k=a+b ∧ Ride a f (Lap.Site n w) ∧ total (Lap.Site n w)=total f+a ∧
        Ride b (After n w) g := by
  have seg : ∀ {f g}, Trace e f g → Clean f.1 → total g < total f →
      ∃ n w, Trace e f (Lap.Site n w) ∧ total (Lap.Site n w)=total f ∧
        Trace e (After n w) g := by
    intro f g t c a
    obtain ⟨n,w,r,u,l⟩ := locate t c (k:=total f-1) (by omega) (by omega)
    exact ⟨n,w,r,by rw [(measures _ _).1]; omega,u⟩
  induction p with
  | plain t =>
    obtain ⟨n,w,a,c,b⟩ := seg t d h
    exact ⟨_,_,0,0,rfl,.plain a,c,.plain b⟩
  | @restart k x f g t r ih =>
    by_cases v : total (Out x) < total f
    · obtain ⟨n,w,a,c,b⟩ := seg t d v
      exact ⟨_,_,0,k+1,by omega,.plain a,c,.restart b r⟩
    have e : total (Call x) = total f+1 := by
      have g : total (Out x) ≤ total f := decrease t
      have : total (Call x) = total (Out x)+1 := rfl
      omega
    obtain ⟨n,w,a,b,z,c,u,p⟩ := ih trivial (by omega)
    exact ⟨_,_,a+1,b,by omega,.restart t c,by omega,p⟩

abbrev pad (k : Nat) : Word := put O k []
abbrev extraBits (k : Nat) : Word := I :: pad k

theorem pad_succ (k) : pad (k+1) = pad k ++ [O] := by
  rw [pad,pad,Control.put_append,←show put O 1 []=[O] by rfl,List.nil_append,←put_add]

theorem Ride.append (p : Ride k (t₁,w) (t₂,s)) :
    Trace e (t₁,w++extraBits k) (t₂,s++[I]) := by
  generalize h₁ : (t₁,w)=f, h₂ : (t₂,s)=g at p
  induction p generalizing t₁ w with
  | plain t =>
    cases h₁; cases h₂
    exact t.append [I]
  | @restart k x f g t _ ih =>
    cases h₁; cases h₂
    have d := ((t.append (extraBits (k+1))).last (.turnD _ _)).last (.tickN _ _)
    exact d.join (ih rfl rfl)

theorem endsN (p : Trace e (go v,w++extraBits k) (go (exit x),[])) :
    Ride k (go v,w) (Out x) := by
  induction k generalizing x with
  | zero => exact .plain (turnEnd p)
  | succ k ih =>
    rw [show extraBits (k+1) = extraBits k ++ [O] by
      rw [extraBits,extraBits,pad_succ,List.cons_append],← List.append_assoc] at p
    obtain ⟨z,t⟩ := Suffix.run_total v (w++extraBits k)
    obtain ⟨u,h⟩ := tick_total z
    have f := (runsTogether t (s:=[O]) (.zero h (.nil _))).det p.sameResult.finish
    cases h with
    | stay | skip => contradiction
    | @work y r g =>
      cases r <;> try contradiction
      cases f
      have q := Trace.eval (b:=e) t (by simp) []
      rw [List.append_nil] at q
      exact (ih q).last.end (Trace.returned g (by simp) [])

theorem ride_iff : Ride k (go v,w) (callT x,s) ↔
    Trace e (go v,w++extraBits k) (callT x,s++[I]) := by
  refine ⟨Ride.append,?_⟩
  intro p
  cases k with
  | zero => exact .plain (Trace.dropTurn p)
  | succ k =>
    rw [show extraBits (k+1) = extraBits k ++ [O] by
      rw [extraBits,extraBits,pad_succ,List.cons_append],← List.append_assoc] at p
    obtain ⟨y,a,b⟩ := Lap.cut p
    exact (endsN a).last.end (Trace.dropTurn (p:=[]) b)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
