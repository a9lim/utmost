import Decidability.M4N2.Gliders.T19M7.Cycles.TriAlong

/-!
# Least periods agree

A visit relating two periodic points transports all their positive
periods. In particular existence at a given least period is equivalent.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem insert (d : Wave (k+1) (w++[O])) (h : Full w (exit x))
    (p : Repeat (m+1) x) : Wave (k+1+(m+1)) (w++[O]) := by
  obtain ⟨n,s,a,b⟩ := wave_site d
  rw [bar_succ,← List.append_assoc] at b
  obtain ⟨y,r,t⟩ := cut b
  have g : Full w (exit y) := r.sameResult.run_iff.mpr (Suffix.Run.nil _)
  cases h.det g
  have u := (Trace.eval h (by simp) [O]).last (.tickN _ _)
  have f := Trace.append p [I]
  rw [List.nil_append,show [I]=bar 1 by rfl,bar_comm] at f
  have z := (u.join f).join (t.append (bar (m+1)))
  rw [List.append_assoc s,← bar_succ,List.append_assoc s,← bar_add] at z
  have v : (w++[O]) ++ bar (k+1+(m+1)) = wrap n (s++bar (k+1+(m+1))) := by
    rw [a,wrap,Control.put_append]; rfl
  have e : Blank (Enter (w++[O])) := u.blank.mpr (p.blank _)
  have length := congrArg List.length v
  rw [List.length_append,bar_len] at length
  rw [Wave,v]
  exact backward z e length.symm

theorem nth_sum (m n k : Nat) : nth (m+n) k=nth n (nth m k) := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,nth,nth,ih]

theorem Cycle.cancel (c : Cycle (k+m) n) (p : Cycle k n) : Cycle m n := by
  have h := c.2.1
  rw [nth_sum,p.2.1] at h
  exact ⟨c.1,h,fun j l => c.2.2 j (by omega)⟩

theorem periods (d : Meet n x) (q : Cycle (k+1) n) (p : Repeat (j+1) x)
    (m : Nat) : Cycle (m+1) n ↔ Repeat (m+1) x := by
  constructor
  · intro h
    obtain ⟨_,u,f⟩ := h.meet
    exact u.transfer d p f
  · intro h
    obtain ⟨w,rfl,a⟩ := q.canonical
    obtain ⟨y,g,t,_⟩ := wave_call a
    have r : Meet (Double.Seven.start (w++[O])) y :=
      ⟨_,1,rfl,(Trace.eval g (by simp) [O]).last (.tickN _ _)⟩
    exact Cycle.cancel (k:=k+1) (m:=m+1) (insert a g (d.transfer r t h)).cycle q

def Least (f : Nat → Prop) (k : Nat) :=
  f (k+1) ∧ ∀ j, j<k → ¬f (j+1)

theorem least_iff {a b : Nat → Prop} (d : ∀ j, a (j+1) ↔ b (j+1)) :
    Least a k ↔ Least b k := by
  exact and_congr (d k) (forall_congr' fun j =>
    forall_congr' fun _ => not_congr (d j))

theorem least_period (k : Nat) :
    (∃ n, Least (fun j => Cycle j n) k) ↔
      ∃ x, Least (fun j => Repeat j x) k := by
  constructor
  · rintro ⟨n,d⟩
    have p : Cycle (k+1) n := d.1
    obtain ⟨x,a,b⟩ := p.meet
    exact ⟨x,(least_iff (periods a p b)).mp d⟩
  · rintro ⟨x,d⟩
    have p : Repeat (k+1) x := d.1
    obtain ⟨n,a,b⟩ := p.meet
    exact ⟨n,(least_iff (periods a b p)).mpr d⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
