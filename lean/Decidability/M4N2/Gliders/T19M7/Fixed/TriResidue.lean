import Decidability.M4N2.Gliders.T19M7.Cycles.TriBiject
import Decidability.M4N2.Gliders.T19M7.Settlement.TriBand

/-!
# Cutting M7 repetitions at the negative endpoint

Record the pending word when a negative trit call reaches empty
data. This record and the program up to its last zero determine
which part of a paired repetition crosses the M7 endpoint.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}

def Leaves (x : W) (s : Word) := Trace e (callT x,[]) (callT e,s)

theorem Leaves.unique (p : Leaves x w) (q : Leaves x s) : w=s :=
  Boundary.unique (Trace.observed p) (Trace.observed q)

theorem Leaves.hit (d : Leaves x w) : H x hit := by
  obtain ⟨_,h,t⟩ := Boundary.reaches (Trace.observed d)
  cases t
  exact h

theorem Leaves.zero (d : Leaves x w) : Leaves (o x) (w++[O,O]) :=
  Trace.more (.zero _ _) (Trace.append d [O,O])

theorem Leaves.one (d : Leaves x w) : Leaves (i x) (w++[I,O]) :=
  Trace.more (.one _ _) (Trace.append d [I,O])

theorem Leaves.again (d : Leaves y w) (p : H x (nextW y)) : Leaves (i x) (w++[I]) :=
  Trace.more (.one _ _) ((((Trace.returned (b:=e) p (by simp) _).last
    (.turnD _ _)).last (.tickN _ _)).join (Trace.append d [I]))

theorem Leaves.swap (d : Leaves (i y) w) (p : H x (exit y)) : Leaves (o x) w := by
  unfold Leaves at *
  cases d with
  | more m t =>
    cases m
    exact .more (.zero _ _) (((Trace.returned (b:=e) p (by simp) _).last (.tickN _ _)).join t)

theorem leaves (p : H x hit) : ∃ w, Leaves x w := by
  generalize he : hit=v at p
  induction p with
  | endWord => exact ⟨[],Trace.same _⟩
  | marker | zeroMore | oneExit => contradiction
  | zeroEnd _ ih =>
    obtain ⟨_,g⟩ := ih rfl
    exact ⟨_,g.zero⟩
  | oneEnd _ ih =>
    obtain ⟨_,g⟩ := ih rfl
    exact ⟨_,g.one⟩
  | zeroExit p _ _ ih =>
    obtain ⟨_,g⟩ := ih he
    exact ⟨_,g.swap p⟩
  | @oneMore x y r p _ _ ih =>
    cases r <;> try contradiction
    obtain ⟨_,g⟩ := ih rfl
    exact ⟨_,g.again p⟩

theorem Leaves.length (p : Leaves x s) : s.length ≤ width x := by
  obtain ⟨_,h,_⟩ := Trace.lift p
  change width x+1+0=0+1+s.length+_ at h
  omega

theorem Leaves.at_one (p : Leaves (i x) (w++[O])) :
    ∃ s, w=s++[I] ∧ Leaves x s := by
  obtain ⟨v,g⟩ := solve x
  cases v with
  | hit =>
    obtain ⟨s,t⟩ := leaves g
    have := p.unique t.one
    rw [show s++[I,O]=(s++[I])++[O] by simp] at this
    exact ⟨s,List.append_cancel_right this,t⟩
  | exit => cases p.hit.unique (.oneExit g)
  | nextW y =>
    obtain ⟨v,h⟩ := solve y
    cases v with
    | nextW | exit => cases p.hit.unique (.oneMore g h)
    | hit =>
      obtain ⟨_,t⟩ := leaves h
      exact False.elim ((by decide : O≠I) (Space.matching (p.unique (t.again g))).2)

/-- The last pending tick comes from a 00 or 10 expansion.
A 10 can also follow one call returning N. -/
theorem Leaves.last (p : Leaves x (w++[O])) :
    (∃ s y, w=s++[I] ∧ x=i y ∧ Leaves y s) ∨
    (∃ s y, w=s++[O] ∧ x=o y ∧ Leaves y s) ∨
    (∃ s y z, w=s++[I] ∧ x=o y ∧ H y (exit z) ∧ Leaves z s) := by
  cases x with
  | e =>
    have := p.unique (w:=w++[O]) (s:=[]) (Trace.same _)
    simp at this
  | t => cases p.hit.unique (.marker _)
  | i y =>
    obtain ⟨_,rfl,u⟩ := p.at_one
    exact .inl ⟨_,_,rfl,rfl,u⟩
  | o y =>
    obtain ⟨v,g⟩ := solve y
    cases v with
    | hit =>
      obtain ⟨s,t⟩ := leaves g
      have := p.unique t.zero
      rw [show s++[O,O]=(s++[O])++[O] by simp] at this
      exact .inr (.inl ⟨s,_,List.append_cancel_right this,rfl,t⟩)
    | nextW => cases p.hit.unique (.zeroMore g)
    | exit z =>
      obtain ⟨s,t⟩ := leaves ((Short.throughZero g).mp p.hit)
      cases p.unique (t.swap g)
      obtain ⟨_,rfl,u⟩ := t.at_one
      exact .inr (.inr ⟨_,_,_,rfl,rfl,g,u⟩)

def Reads (p : Word) (x : W) := Suffix.Run shift (exit e) p (exit x)

theorem read (g : wave (p++[O])) : ∃ x, Reads p x := by
  obtain ⟨v,h⟩ := run_total (exit e) p
  cases v with
  | hit =>
    obtain ⟨_,u⟩ := Cross.need (b:=e) (x:=e) h
    rw [missing g] at u; contradiction
  | nextW =>
    obtain ⟨_,t,_⟩ := before g
    cases t.det (run_pair h (by simp) (i e))
  | exit => exact ⟨_,h⟩

theorem Reads.toCall (d : Reads p x) :
    Trace e (go (exit e),p++[O]) (callT x,[I]) :=
  (Trace.eval (b:=e) d (by simp) [O]).last (.tickN _ _)

theorem Reads.record (d : Reads p x) (h : Leaves x s) :
    Boundary.Start e (p++[O]) (s++[I]) :=
  (d.toCall.join (Trace.append h [I])).observed

theorem Reads.leaf (d : Reads p x) (g : wave (p++[O])) (a : p=wrap n s) :
    Leaves x (s++[O]) := by
  subst p
  have t : Space.probe (wrap n s++[O]) 0 =
      some (put I (2*n+2) (O::O::((s++[O])++[I]))) := by
    rw [g,wrap,Control.put_append,Control.put_append,put]
    rfl
  have f := Trace.fromObservation (Boundary.see t)
  rcases d.toCall.aligned f with v|v
  · exact Trace.dropTurn (p:=[]) v
  · have := (Trace.dropTurn (q:=[]) v).no_empty
    simp at this

theorem Reads.close (d : Reads (wrap n s) x) (h : Leaves x (s++[O])) :
    wave (wrap n s++[O]) := by
  have u := Boundary.precise (d.record h)
  rw [wave,u]
  simp only [wrap,Control.put_append,length_put,List.length_append,List.length_cons,
    List.length_nil]
  rw [show 2*n+1+(s.length+1+1+(0+1))-(s.length+(0+1)+(0+1))=2*n+2 by omega,put]
  rfl

theorem start (g : wave (p++[O])) : ∃ n s, p=wrap n s := by
  obtain ⟨n,s,a⟩ := Travel.leading g
  rcases Space.last_cell s with rfl|⟨u,b,rfl⟩
  · have d : p++[O]=put I (2*n+1) [O]++[O] := by
      rw [Control.put_append]; exact a
    obtain rfl := (Space.matching d).1
    obtain ⟨x,h,_⟩ := before g
    rw [Full,Cross.turn_odd,Cross.onD] at h
    cases h
  · have d : p++[O]=wrap n u ++[b] := by
      rw [wrap,Control.put_append]; exact a
    exact ⟨_,_,(Space.matching d).1⟩

theorem negative (p : Word) : wave (p++[O]) ↔
    ∃ n s x, p=wrap n s ∧ Reads p x ∧ Leaves x (s++[O]) := by
  constructor
  · intro g
    obtain ⟨n,s,a⟩ := start g
    obtain ⟨x,h⟩ := read g
    exact ⟨n,s,x,a,h,h.leaf g a⟩
  · rintro ⟨_,_,_,rfl,u,g⟩
    exact u.close g

theorem Reads.padded (p : Reads (wrap n s) x) :
    ∃ j, (wrap n s).length=width x+j+1 ∧ Full (wrap n s) (exit (Band.putTail x j)) := by
  obtain ⟨k,d,g⟩ := run_extend p (by simp)
  have f : Full (wrap n s) (exit (cat x (Short.pad k))) := g (i e) e
  change 1 + (wrap n s).length=width x+1+k at d
  cases k with
  | zero =>
    have t := Budget.lower f (by simp)
    rw [initialScore,score,show Short.pad 0=e by rfl,cat_e] at t
    rw [if_pos (show O ∈ wrap n s by simp [wrap,contains])] at t
    exfalso; omega
  | succ k =>
    have e : Short.pad (k+1)=Band.tail k := by
      rw [Short.pad,show k+1=1+k by omega,asc_add]
      exact Band.next _ _ 0 _ rfl |>.trans (by rw [Nat.zero_add])
    rw [e] at f
    exact ⟨_,by omega,f⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue
