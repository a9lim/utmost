import Decidability.M4N2.Gliders.T19M7.Cycles.TriNext

/-!
# Bounding every turn of a periodic trit orbit

A binary return at the right total must have too many final ones
if the argument of a call is too wide.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

def LiveAt (n : Nat) := ∀ j, 0<nth j n ∧ nth j n % 2=0

def Below (m n : Nat) := ∀ j, nth j n < 2^m

theorem Cycle.live (p : Cycle (k+1) n) : LiveAt n := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    by_cases h : j<k+1
    · refine ⟨?_,p.2.2 _ h⟩
      by_cases r : 0<nth j n
      · exact r
      · have d : nth j n=0 := by omega
        have t := nth_sum j (k+1-j) n
        rw [show j+(k+1-j)=k+1 by omega,p.2.1,d,zero_nth] at t
        have := p.1; omega
    · rw [show j=k+1+(j-(k+1)) by omega,nth_sum,p.2.1]
      exact ih _ (by omega)

theorem LiveAt.forward (h : LiveAt (Double.Seven.start w)) (j : Nat) :
    ∃ n s, Goes (Enter w) (Site n s) ∧ (wrap n s).length=w.length+(j+1) ∧
      Double.Seven.start (wrap n s)=nth (j+1) (Double.Seven.start w) := by
  obtain ⟨v,a⟩ := realize (h (j+1)).1 (fun t _ => (h t).2)
  have f : LiveAt (Double.Seven.start v) := by
    intro i
    rw [← a.num,← nth_sum]; exact h _
  obtain ⟨_,q⟩ := realize (f 1).1 (fun t _ => (f t).2)
  obtain ⟨_,p,_⟩ := q.move
  obtain ⟨_,_,rfl,u⟩ := Lap.forward a ⟨_,p⟩
  exact ⟨_,_,u,a.len,a.num.symm⟩

theorem many_ones (pos : 0<Double.Seven.start w) (t : Double.Seven.start w<2^m) (g : m+k ≤ w.length) :
    ∃ p, w=p++bar (k+1) := by
  have one : ∀ w : Word, Double.Seven.start w<2^m → m≤w.length →
      0<w.length → ∃ p, w=p++[I] := by
    intro u h l r
    rcases Space.last_cell u with rfl|⟨p,j,rfl⟩
    · contradiction
    rcases bit j with rfl|rfl
    · have a := (bit_length p).1
      rw [List.length_append,List.length_cons,List.length_nil] at l
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ p.length+1 by omega)
      exfalso; omega
    · exact ⟨_,rfl⟩
  induction k generalizing w with
  | zero =>
    have u : 0<w.length := by cases w with
      | nil => exact False.elim (Nat.lt_irrefl 0 pos)
      | cons => exact Nat.succ_pos _
    exact one _ t (by omega) u
  | succ k ih =>
    obtain ⟨p,rfl⟩ := one _ t (by omega) (by omega)
    rw [show [I]=bar 1 by rfl,append_bar] at t pos
    rw [List.length_append,List.length_cons,List.length_nil] at g
    obtain ⟨u,rfl⟩ := ih pos t (by omega)
    exact ⟨u,by rw [bar_succ (k+1),List.append_assoc]⟩

theorem small (a : LiveAt (Double.Seven.start w)) (h : Below m (Double.Seven.start w))
    (l : w.length<m) (d : Goes (Enter w) (callT x,bar (k+1))) : width x < m := by
  by_cases r : width x < m
  · exact r
  obtain ⟨j,s,t,e',u⟩ := a.forward (width x+k-w.length-1)
  have f : (wrap j s).length=width x+k := by omega
  have g : total (Site j s) < total (callT x,bar (k+1)) := by
    rw [measure,f]
    change width x+k+1 < width x+1+(bar (k+1)).length
    rw [bar_len]; omega
  have c : Goes (Site j s) (callT x,bar (k+1)) := by
    rcases t.aligned d with q|q
    · exact q
    · exact False.elim (Nat.not_lt.mpr q.mono g)
  obtain ⟨p,z⟩ := many_ones (k:=k) (m:=m) (w:=wrap j s) (by rw [u]; exact (a _).1)
    (by rw [u]; exact h _) (by omega)
  obtain ⟨v,_,b⟩ := peel z.symm
  rw [b] at c
  have q := (drop (s:=[]) (w:=v) c).no_empty
  cases q
  rw [b,List.nil_append] at g
  exact False.elim (Nat.lt_irrefl _ g)

theorem Cycle.capped (p : Cycle (k+1) n) (h : Below m n) :
    ∃ x, Meet n x ∧ Repeat (k+1) x ∧ ∀ j y, Along x j y → width y < m := by
  obtain ⟨w,x,rfl,g,t,_⟩ := p.rotate
  have l : (w++[O]).length<m := by
    have d : Double.Seven.start (w++[O]) < 2^m := h 0
    have u := (bit_length w).1
    rw [List.length_append,List.length_cons,List.length_nil]
    by_cases q : w.length+1<m
    · exact q
    · have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show m ≤ w.length+1 by omega)
      exfalso; omega
  have v := (Trace.eval g (by simp) [O]).last (.tickN _ _)
  refine ⟨x,⟨_,1,rfl,v⟩,t,?_⟩
  intro j y b
  apply small (k:=j) p.live h l
  rw [bar_succ]
  exact v.join (Trace.append b [I])

def Highest (x : W) := ∀ j y, Along x j y → width y ≤ width x

def OnlyFixed (m : Nat) := ∀ x, width x < m → Highest x →
  ∀ k, Repeat (k+1) x → Repeat 1 x

theorem OnlyFixed.small (f : OnlyFixed m) (r : Repeat (k+1) x)
    (h : ∀ j y, Along x j y → width y < m) : Repeat 1 x := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ (h 0 x (Trace.same _)))
  | succ m ih =>
    by_cases q : toward x 1 x = true
    · exact (toward_iff _ _ _).mp q
    have nq : ¬Repeat 1 x := fun t => q ((toward_iff _ _ _).mpr t)
    apply ih (fun y d => f y (by omega))
    intro j y p
    have t := h j y p
    by_cases a : width y=m
    · have b : Highest y := by
        intro i z g
        have := h _ _ (p.join g)
        omega
      obtain ⟨_,l⟩ := p.back r
      exact False.elim (nq (l.carries (f y t b k (p.carries r))))
    · omega

theorem OnlyFixed.cycles (f : OnlyFixed m) (p : Cycle (k+1) n) (h : Below m n) :
    Double.Seven.B n=n := by
  obtain ⟨_,g,r,t⟩ := p.capped h
  exact ((periods g p r 0).mpr (f.small r t)).2.1

theorem OnlyFixed.classify (f : OnlyFixed m) (a : Covers j)
    (b : m ≤ 2*j+4) (p : Cycle (k+1) n) (h : Below m n) : ∃ i, n=root i := by
  have t : n<2^m := h 0
  exact Travel.covered a p.1 (f.cycles p h)
    (Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide : 0 < 2) b))

def Known (m : Nat) := ∀ x, width x < m → Highest x →
  ∀ k, Repeat (k+1) x → ∃ j, x=i (Short.known j)

theorem Known.fixed (g : Known m) : OnlyFixed m := by
  intro x l b k p
  obtain ⟨j,rfl⟩ := g x l b k p
  exact spinDirect (Block.child _ e j)

theorem Repeat.stationary (g : Repeat 1 x) (t : Along x j y) : y=x := by
  have p := g.multiple j
  rw [Nat.one_mul] at p
  exact t.unique p

theorem Known.classify (f : Known m) (p : Cycle (k+1) n) (h : Below m n) :
    ∃ j, n=root j := by
  obtain ⟨_,u,v,t⟩ := p.capped h
  have c : Cycle 1 n := (periods u p v 0).mpr (f.fixed.small v t)
  obtain ⟨w,rfl,a⟩ := c.canonical
  have d : wave (w++[O]) := (Travel.wave_iff _).mpr ⟨c.1,c.2.1⟩
  obtain ⟨x,g,t,l⟩ := fromWave d
  have z : Repeat 1 x := t
  have r : width x < m := by
    have u : Double.Seven.start (w++[O]) < 2^m := h 0
    have v := (bit_length w).1
    rw [l]
    by_cases q : w.length+1<m
    · exact q
    · have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show m ≤ w.length+1 by omega)
      exfalso; omega
  have b : Highest x := fun _ _ e => Nat.le_of_eq (congrArg width (z.stationary e))
  obtain ⟨j,rfl⟩ := f x r b 0 z
  exact ⟨j,code_only d g⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
