import Decidability.M4N2.Gliders.T19M7.Cycles.TriLap

/-!
# Cutting at the last zero

In a trace that changes the final pending bit from zero to one,
the interpreter must have just started a call with a single
turn pending at some point.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem cut (p : Trace b (t₁,w++[O]) (t₂,s++[I])) :
    ∃ x, Trace b (t₁,w) (go (exit x),[]) ∧
      Trace b (callT x,[I]) (t₂,s++[I]) := by
  generalize h₁ : (t₁,w++[O])=f, h₂ : (t₂,s++[I])=g at p
  induction p generalizing t₁ w with
  | same =>
    have t := (Space.matching (Prod.mk.inj (h₁.trans h₂.symm)).2).2
    contradiction
  | @more c z f d r ih =>
    cases h₁; cases h₂
    cases t₁ with
    | callT y =>
      cases d with
      | zero =>
        obtain ⟨_,u,v⟩ := ih (w:=O::O::w) rfl rfl
        exact ⟨_,.more (.zero _ _) u,v⟩
      | one =>
        obtain ⟨_,u,v⟩ := ih (w:=I::O::w) rfl rfl
        exact ⟨_,.more (.one _ _) u,v⟩
      | marker =>
        obtain ⟨_,u,v⟩ := ih (w:=w) rfl rfl
        exact ⟨_,.more (.marker _ _) u,v⟩
    | go v =>
      cases w with
      | nil =>
        cases d with
        | tickN => exact ⟨_,.same _,r⟩
        | tickD =>
          have := congrArg (fun z : Engine.Pair => z.2.length) r.finished
          simp at this
      | cons j w =>
        rw [List.cons_append] at d
        cases d with
        | tickN =>
          obtain ⟨_,u,v⟩ := ih (w:=I::w) rfl rfl
          exact ⟨_,.more (.tickN _ _) u,v⟩
        | tickD =>
          obtain ⟨_,u,v⟩ := ih (w:=w) rfl rfl
          exact ⟨_,.more (.tickD _ _) u,v⟩
        | turnD =>
          obtain ⟨_,u,v⟩ := ih (w:=w) rfl rfl
          exact ⟨_,.more (.turnD _ _) u,v⟩
        | turnN =>
          obtain ⟨_,u,v⟩ := ih (w:=w) rfl rfl
          exact ⟨_,.more (.turnN _ _) u,v⟩

abbrev bar (n : Nat) := put I n []

theorem bar_succ (m : Nat) : bar (m+1)=bar m ++ [I] := by
  rw [bar,bar,Control.put_append,put,← put_end]; rfl

theorem bar_len (m : Nat) : (bar m).length=m := by simp [bar,length_put]

theorem bar_mask (m : Nat) : mask (bar m)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [bar_succ,mask_app,ih,show mask [I]=0 by rfl,Nat.mul_zero]

theorem append_bar (w m) :
    Double.Seven.start (w++bar m)=Double.Seven.start w := by
  rw [Double.Seven.start,mask_app,bar_mask,Nat.mul_zero,Nat.add_zero]; rfl

def Wave (k : Nat) (w : Word) := March k w (w++bar k)
def Repeat (k : Nat) (x : W) := Goes (callT x,[]) (callT x,bar k)

theorem peel (d : w++bar m = wrap n s) :
    ∃ r, w=wrap n r ∧ s=r++bar m := by
  induction m generalizing s with
  | zero =>
    rw [show bar 0=[] by rfl,List.append_nil] at d
    exact ⟨_,d,by rw [show bar 0=[] by rfl,List.append_nil]⟩
  | succ m ih =>
    rw [bar_succ,← List.append_assoc] at d
    rcases Space.last_cell s with rfl|⟨u,b,rfl⟩
    · have h : (w ++ bar m) ++ [I] = put I (2*n+1) [O] ++ [O] := by
        rw [Control.put_append]; exact d
      have := (Space.matching h).2; contradiction
    · have h : (w ++ bar m) ++ [I] = wrap n u ++ [b] := by
        rw [wrap,Control.put_append]; exact d
      obtain ⟨p,rfl⟩ := Space.matching h
      obtain ⟨z,f,rfl⟩ := ih p
      exact ⟨z,f,by rw [bar_succ,List.append_assoc]⟩

theorem March.append (d : March m w p) (s) : March m (w++s) (p++s) := by
  induction d with
  | done => exact .done _
  | more h _ ih =>
    rw [Space.probe,put,List.append_nil] at h
    exact .more (Sister.local_call h s) ih

theorem wave_site (d : Wave (m+1) w) :
    ∃ n r, w=wrap n r ∧ Goes (Enter w) (Site n (r++bar (m+1))) := by
  unfold Wave at d
  obtain ⟨_,h,_⟩ := d.move
  rw [Space.probe,put,List.append_nil] at h
  obtain ⟨_,_,p,t⟩ := forward d ⟨_,Sister.local_call h _⟩
  obtain ⟨_,f,rfl⟩ := peel p
  exact ⟨_,_,f,t⟩

theorem wave_call (p : Wave (m+1) (w++[O])) :
    ∃ x, Full w (exit x) ∧ Repeat (m+1) x ∧
      w.length+1 ≤ width x ∧ width x ≤ w.length+1+m := by
  obtain ⟨n,s,d,t⟩ := wave_site p
  rw [bar_succ,← List.append_assoc] at t
  obtain ⟨x,h,g⟩ := cut t
  have a : Full w (exit x) := h.sameResult.run_iff.mpr (Suffix.Run.nil _)
  have f := arrival d a
  have r := (Trace.dropTurn (p:=[]) g).join (f.append (bar m))
  have b := Budget.lower a (by simp)
  have z : O ∈ w := by
    rcases Space.last_cell s with rfl|⟨u,j,rfl⟩
    · have r : w++[O]=put I (2*n+1) [O]++[O] := by
        rw [Control.put_append]; exact d
      rw [(Space.matching r).1,contains]; simp
    · have r : w++[O]=put I (2*n+1) (O::O::u)++[j] := by
        rw [Control.put_append]; exact d
      rw [(Space.matching r).1,contains]; simp
  rw [initialScore,if_pos z,score] at b
  have c := g.mono
  have q := congrArg List.length d
  simp only [wrap,total,mass,width,width_zero,length_put,List.length_append,
    List.length_cons,List.length_nil] at q b c
  exact ⟨_,a,r,by omega,by omega⟩

theorem Repeat.blank (p : Repeat (m+1) x) (w : Word) : Blank (callT x,w) := by
  rintro _ ⟨_,r,_⟩
  exact Dependency.cycle (Trace.path p) (by rw [bar_len]; omega) r

theorem call_grows (p : Goes (callT x,[]) (callT x,q)) (l : q.length=m+1) :
    ∃ w, March (m+1) w (w++q) ∧ Goes (Enter w) (callT x,q) ∧
       width x ≤ w.length ∧ w.length ≤ width x+m := by
  have t : total (callT x,[]) < total (callT x,q) := by
    simp only [total,List.length_nil,l]; omega
  obtain ⟨n,s,a,b⟩ := Trace.locate p trivial t
  have h := a.mono
  have u : total (Site n s) < total (callT x,q) := by
    by_cases v : total (Site n s) < total (callT x,q)
    · exact v
    · have eq := sep (spill n s) b (Nat.le_of_not_gt v)
      cases eq
      exact False.elim (Dependency.cycle (Trace.path p) (by rw [l]; omega) (.marker _))
  change total (callT x,[]) ≤ total (Site n s) at h
  rw [measure] at h u
  simp only [total,mass,List.length_nil,l] at h u
  cases b with
  | same => exact False.elim (Dependency.cycle (Trace.path p) (by rw [l]; omega) (.marker _))
  | more d g =>
    cases d
    have r := (Travel.init n s).join g
    have z := r.join (a.append (q))
    have e : wrap n (s++q) = wrap n s ++ q := by
      rw [wrap,wrap,Control.put_append]; rfl
    refine ⟨_,?_,r,by omega,by omega⟩
    rw [← e]
    have no : Blank (callT x,q) := by
      rintro _ ⟨_,u,_⟩
      exact Dependency.cycle (Trace.path p) (by omega) u
    apply backward z (r.blank.mpr no)
    rw [e,List.length_append,l]

theorem call_wave (p : Repeat (m+1) x) :
    ∃ w, Wave (m+1) w ∧ Goes (Enter w) (callT x,bar (m+1)) ∧
       width x ≤ w.length ∧ w.length ≤ width x+m :=
  call_grows p (bar_len _)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
