import Decidability.M4N2.Gliders.T19M7.Cycles.TriPeriod

/-!
# Comparing visits with only turns pending

No productive step enters a call with an empty continuation.
Consequently the turn count orders these visits along any trace.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem bar_add (m n : Nat) : bar (m+n)=bar m ++ bar n := by
  rw [bar,put_add,bar,bar,Control.put_append,List.nil_append]

theorem bar_comm (m n : Nat) : bar m ++ bar n=bar n ++ bar m := by
  rw [← bar_add,Nat.add_comm,bar_add]

theorem drop (p : Goes (t₁,w++bar m) (callT x,s++bar m)) :
    Goes (t₁,w) (callT x,s) := by
  induction m with
  | zero =>
    rw [show bar 0=[] by rfl,List.append_nil,List.append_nil] at p
    exact p
  | succ m ih =>
    rw [bar_succ,← List.append_assoc,← List.append_assoc] at p
    exact ih p.dropTurn

def Along (x : W) (m : Nat) (y : W) :=
  Goes (callT x,[]) (callT y,bar m)

theorem ordered (p : Goes (callT x,bar n) (callT y,bar m)) :
    n ≤ m ∧ Along x (m-n) y := by
  by_cases t : n ≤ m
  · have h : bar m = bar (m-n) ++ bar n := by rw [← bar_add,Nat.sub_add_cancel t]
    rw [h] at p
    exact ⟨t,drop (w:=[]) p⟩
  · have h : bar n = bar (n-m) ++ bar m := by rw [← bar_add]; congr 1; omega
    rw [h] at p
    have d := (drop (s:=[]) p).no_empty
    have r := congrArg List.length (Prod.mk.inj d).2
    rw [bar_len,List.length_nil] at r; exfalso; omega

theorem segment (p : Goes f (callT x,bar n)) (d : Goes f (callT y,bar m))
    (h : n ≤ m) : Along x (m-n) y := by
  rcases p.aligned d with a|a
  · exact (ordered a).2
  · obtain ⟨l,r⟩ := ordered a
    rw [show n-m=0 by omega] at r
    have t : Goes (callT y,[]) (callT x,[]) := r
    cases t.no_empty
    rw [show m-n=0 by omega]; exact Trace.same _

theorem Along.join (p : Along x m y) (d : Along y n z) : Along x (m+n) z := by
  rw [Along,Nat.add_comm,bar_add]
  exact Trace.join p (Trace.append d (bar m))

theorem Along.unique (p : Along x m y) (d : Along x m z) : y=z := by
  have t := segment p d (Nat.le_refl _)
  rw [Nat.sub_self] at t
  have r : Goes (callT y,[]) (callT z,[]) := t
  cases r.no_empty
  rfl

theorem Along.carries (p : Along x m y) (d : Repeat k x) : Repeat k y := by
  have t := Along.join (x:=x) (y:=x) (m:=k) d p
  have u := segment p t (by omega)
  rw [show k+m-m=k by omega] at u
  exact u

def Meet (n : Nat) (x : W) :=
  ∃ w j, n=Double.Seven.start w ∧ Goes (Enter w) (callT x,bar j)

theorem padded (p : Double.Seven.start w=Double.Seven.start s) :
    w ++ bar s.length=s ++ bar w.length := by
  apply mask_equal
  · rw [List.length_append,List.length_append,bar_len,bar_len,Nat.add_comm]
  · unfold Double.Seven.start at p
    rw [mask_app,mask_app,bar_mask,bar_mask]; omega

theorem Meet.compare (a : Meet n x) (b : Meet n y) :
    (∃ i, Along x i y) ∨ ∃ i, Along y i x := by
  obtain ⟨w,j,rfl,h⟩ := a
  obtain ⟨s,m,t,d⟩ := b
  have p := Trace.append h (bar s.length)
  have q := Trace.append d (bar w.length)
  rw [padded t,← bar_add] at p
  rw [← bar_add] at q
  rcases Nat.le_total (j+s.length) (m+w.length) with c|c
  · exact .inl ⟨_,segment p q c⟩
  · exact .inr ⟨_,segment q p c⟩

theorem Repeat.multiple (p : Repeat k x) (n) : Repeat (k*n) x := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact Trace.same _
  | succ n ih =>
    rw [Nat.mul_succ]
    exact Along.join (m:=k*n) (n:=k) (y:=x) ih p

theorem Along.back (d : Along x n y) (p : Repeat (k+1) x) :
    ∃ j, Along y j x := by
  have a := p.multiple n
  exact ⟨_,segment d a (by rw [Nat.succ_mul]; omega)⟩

theorem Meet.transfer (a : Meet n x) (b : Meet n y) (p : Repeat (k+1) y)
    (q : Repeat m x) : Repeat m y := by
  rcases a.compare b with ⟨_,h⟩|⟨_,h⟩
  · exact h.carries q
  · obtain ⟨_,g⟩ := h.back p
    exact g.carries q

theorem Cycle.meet (p : Cycle (k+1) n) :
    ∃ x, Meet n x ∧ Repeat (k+1) x := by
  obtain ⟨w,x,t,h,d,_⟩ := p.rotate
  exact ⟨x,⟨_,1,t,(Trace.eval h (by simp) [O]).last (.tickN _ _)⟩,d⟩

theorem Repeat.meet (p : Repeat (k+1) x) :
    ∃ n, Meet n x ∧ Cycle (k+1) n := by
  obtain ⟨_,q,r,_⟩ := p.rotate
  exact ⟨_,⟨_,_,rfl,r⟩,q⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
