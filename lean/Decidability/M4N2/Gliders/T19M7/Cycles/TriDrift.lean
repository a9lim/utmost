import Decidability.M4N2.Gliders.T19M7.Cycles.TriPump

/-!
# Reproducing a binary prefix

With no restriction on the appended word, a returning prefix of
period m corresponds exactly to a dependency cycle of cost m.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

def Writes (w p : Word) : Prop := March p.length w (w++p)

theorem Pump.writes (g : Pump x p) (h : p≠[]) :
    ∃ w, Writes w p ∧ width x ≤ w.length ∧ w.length < width x+p.length := by
  cases t : p.length with
  | zero => exact False.elim (h (List.length_eq_zero_iff.mp t))
  | succ k =>
    obtain ⟨_,u,_,d,a⟩ := call_grows g t
    exact ⟨_,by rw [Writes,t]; exact u,d,by omega⟩

theorem wrap_eq (h : wrap n s=wrap j l) : n=j ∧ s=l := by
  have t := congrArg (Control.runLength I) h
  rw [wrap,wrap,Space.read_all (by decide : I≠O),Space.read_all (by decide : I≠O)] at t
  obtain ⟨f,g⟩ := Prod.mk.inj (Option.some.inj t)
  exact ⟨by omega,(List.cons.inj g).2⟩

theorem March.adv (h : March (m+1) w q) : Advances w := by
  obtain ⟨_,p,_⟩ := h.move
  exact ⟨_,p⟩

theorem Writes.site (g : Writes w p) (h : p≠[]) :
    ∃ n s, w++p=wrap n s ∧ Goes (Site n s) (Site n (s++p)) := by
  cases e' : p.length with
  | zero => exact False.elim (h (List.length_eq_zero_iff.mp e'))
  | succ m =>
    rw [Writes,e'] at g
    have q := g.append p
    obtain ⟨n,s,a,_⟩ := Lap.forward g q.adv
    obtain ⟨j,l,b,d⟩ := Lap.forward q (q.append p).adv
    rw [a] at d b
    have r : wrap n (s++p)=wrap j l := by
      rw [← b,wrap,wrap,Control.put_append]; rfl
    obtain ⟨rfl,rfl⟩ := wrap_eq r
    have t : (wrap n s).length < (wrap n (s++p)).length := by
      have := q.len
      rw [a,b] at this; omega
    exact ⟨_,_,a,.more (.marker _ _) (from_after d t)⟩

theorem Writes.pump (g : Writes w p) (h : p≠[]) :
    ∃ x t, Pump x t ∧ Twist p t := by
  obtain ⟨_,_,_,d⟩ := g.site h
  exact site_pump d h

theorem writes_iff (m : Nat) (h : 0 < m) :
    (∃ w p, p.length=m ∧ Writes w p) ↔ ∃ x, Dependency.Path x m x := by
  constructor
  · rintro ⟨w,p,rfl,d⟩
    obtain ⟨x,t,f,q⟩ := d.pump (by rintro rfl; contradiction)
    rw [q.len]
    exact ⟨x,Trace.path f⟩
  · rintro ⟨x,d⟩
    obtain ⟨y,p,r,g⟩ := cycle_pump d h
    obtain ⟨_,f,_⟩ := g.writes (by rintro rfl; simp at r; omega)
    exact ⟨_,_,r,f⟩

def span (w : Word) := 2^(w.length+1)

theorem start_append (w s : Word) :
    Double.Seven.start (w++s) = Double.Seven.start w + span w * mask s := by
  rw [Double.Seven.start,Double.Seven.start,mask_app,span,Nat.pow_succ,Nat.mul_add,
    Nat.mul_comm (2^w.length) 2,Nat.mul_assoc]

theorem Writes.affine (p : Writes w q) (k : Nat) :
    nth q.length (Double.Seven.start w + span w*k) =
      Double.Seven.start w + span w*(mask q + 2^q.length*k) := by
  have t := (March.append p (Sister.flip (Double.bits k k))).num
  rw [List.append_assoc,start_append,start_append,mask_app,mask,Sister.flip_twice,
    digits (Nat.le_refl _)] at t
  exact t

theorem Writes.safe (p : Writes w q) (k : Nat) :
    EvenFor q.length (Double.Seven.start w + span w*k) := by
  have t := (March.append p (Sister.flip (Double.bits k k))).safe
  rw [start_append,mask,Sister.flip_twice,digits (Nat.le_refl _)] at t
  exact t

theorem Writes.positive (p : Writes w q) (h : q≠[]) :
    0 < Double.Seven.start w := by
  cases t : q.length with
  | zero => exact False.elim (h (List.length_eq_zero_iff.mp t))
  | succ k =>
    rw [Writes,t] at p
    exact p.pos

theorem Writes.forever (p : Writes w q) (h : q≠[]) (k : Nat) :
    LiveAt (Double.Seven.start w+span w*k) := by
  intro j
  induction j using Nat.strongRecOn generalizing k with
  | _ j ih =>
    have t := p.affine k
    have := p.positive h
    have u := List.length_pos_iff.mpr h
    by_cases v : j<q.length
    · refine ⟨?_,p.safe k j v⟩
      by_cases a : 0<nth j (Double.Seven.start w+span w*k)
      · exact a
      · have d : nth j (Double.Seven.start w+span w*k) = 0 := by omega
        have m := nth_sum j (q.length-j) (Double.Seven.start w+span w*k)
        rw [show j+(q.length-j)=q.length by omega,t,d,zero_nth] at m
        omega
    · rw [show j=q.length+(j-q.length) by omega,nth_sum,t]
      exact ih _ (by omega) _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
