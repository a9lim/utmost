import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferMacro

/-!
# Appending one trit 1 is P on the observed negative answer
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

def emit (f : Engine.Pair) : Option Word :=
  let g := evaluate f
  if empty_call g then some (put I (loss f) (O::O::g.2)) else none

theorem on_record (p : Record f k s) :
    emit f=some (put I k (O::O::s)) := by
  have a := p.2
  rw [emit,loss,final_eq p.1 (.empty _),show total f-total (callT e,s)=k by omega]
  rfl

theorem from_emit (p : emit f=some w) :
    ∃ k s, Record f k s ∧ w=put I k (O::O::s) := by
  by_cases a : empty_call (evaluate f)=true
  · obtain ⟨s,t⟩ := (record_iff f (loss f)).mpr ⟨a,rfl⟩
    rw [on_record t] at p
    exact ⟨_,_,t,(Option.some.inj p).symm⟩
  · simp [emit,a] at p

theorem emit_binary (w : Word) : emit (Lap.Enter w)=Space.probe w 0 := by
  cases h : Space.probe w 0 with
  | none =>
    cases t : emit (Lap.Enter w) with
    | none => rfl
    | some v =>
      obtain ⟨_,_,p,_⟩ := from_emit t
      have := Boundary.precise (Trace.observed p.1)
      rw [h] at this; contradiction
  | some v =>
    obtain ⟨k,s,rfl⟩ := (Boundary.action h).1
    have d := Trace.fromObservation (Boundary.see h)
    have l := Space.prefix_cost _ (show Control.prefixJ w.length w = some
      (put I k (O::O::s)) by rwa [Space.probe,put,List.append_nil] at h)
    exact on_record ⟨d,by
      simp only [length_put,List.length_cons] at l
      simp only [total,mass,score,width]; omega⟩

theorem emit_eq (a : total f=total g)
    (p : ∀ s, Trace e f (callT e,s) ↔ Trace e g (callT e,s)) :
    emit f=emit g := by
  cases h : emit f with
  | some v =>
    obtain ⟨k,s,⟨t,l⟩,rfl⟩ := from_emit h
    exact (on_record ⟨(p _).mp t,a.symm.trans l⟩).symm
  | none =>
    cases u : emit g with
    | none => rfl
    | some v =>
      obtain ⟨k,s,⟨t,l⟩,rfl⟩ := from_emit u
      rw [on_record ⟨(p _).mpr t,a.trans l⟩] at h; contradiction

theorem Record.right (p : Record f k s) :
    emit (Travel.grow f (i e))=Space.probe (put I k (O::O::s)) 0 := by
  rw [←emit_binary]
  apply emit_eq
  · have l := p.2
    rw [grow_weight p.clean]
    simp only [total,mass,score,width,length_put,List.length_cons] at l ⊢
    omega
  · intro w
    have d := p.move e (i e)
    have a := Boundary.lift_one (x:=e) (s:=w) k s
    constructor
    · intro t
      exact Trace.fromObservation (a.mpr (Trace.observed (earlier d (.empty _) t)))
    · intro t
      exact d.join (Trace.fromObservation (a.mp (Trace.observed t)))

theorem none_ext (p : emit f=none) (x : W) : emit (Travel.grow f x)=none := by
  cases h : emit (Travel.grow f x) with
  | none => rfl
  | some w =>
    obtain ⟨_,_,⟨t,_⟩,_⟩ := from_emit h
    obtain ⟨g,b,a⟩ := negative f
    obtain ⟨_,l,q⟩ := b.lift
    have d := q e x
    cases a with
    | empty => rw [on_record ⟨b,l⟩] at p; contradiction
    | hit => cases End.join t d (.empty _) (.hit _)
    | data => cases End.join t d (.empty _) (.data _)

theorem right (f : Engine.Pair) :
    emit (Travel.grow f (i e))=(emit f).bind Cross.explicit := by
  cases h : emit f with
  | none => exact none_ext h _
  | some w =>
    obtain ⟨_,_,p,rfl⟩ := from_emit h
    exact p.right

def powers (w : Word) : Nat → Option Word
 | 0 => some w
 | k+1 => (powers w k).bind Cross.explicit

theorem emit_zero (w : Word) :
    emit (load (Lap.Enter w) 0)=Space.probe (I::I::w) 0 := by
  rw [←emit_binary]
  apply emit_eq
  · simp only [load,Travel.grow,addData,add,cat,total,mass,score,List.length_cons,size,width]
    omega
  · intro s
    have t : Trace e (Lap.Enter (I::I::w)) (load (Lap.Enter w) 0) :=
      .more (.turnN _ _) (Hop.turnD _ _).trace
    exact ⟨t.join,earlier t (.empty _)⟩

theorem iterate (f n) :
    emit (load f (n+2))=(emit (load f n)).bind Cross.explicit := by
  rw [←extend_load,right]

theorem power (w k) :
    emit (load (Lap.Enter w) (2*k))=powers (I::I::w) (k+1) := by
  induction k with
  | zero => exact emit_zero _
  | succ k ih => rw [Nat.mul_succ,iterate,ih]; rfl

def passes (z : Option Word) := ∃ j s, z=some (put I (2*j+3) (O::O::s))

theorem deep_emit (f n) : Deep f n ↔ passes (emit (load f n)) := by
  constructor
  · rintro ⟨j,s,p⟩
    exact ⟨j,s,on_record p⟩
  · rintro ⟨j,s,h⟩
    obtain ⟨k,w,p,t⟩ := from_emit h
    have d := congrArg (Control.runLength I) t
    rw [Space.read_all (by decide : I≠O),Space.read_all (by decide : I≠O)] at d
    cases d
    exact ⟨_,_,p⟩

theorem always (w : Word) :
    Lap.LiveAt (Double.Seven.start w) ↔
      ∀ k, passes (powers (I::I::w) (k+1)) := by
  have t : Blank (Lap.Enter w) ↔ Lap.LiveAt (Double.Seven.start w) :=
    ⟨Lap.Blank.live,Lap.LiveAt.blank⟩
  simp only [←t,single_family,deep_emit,power]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
