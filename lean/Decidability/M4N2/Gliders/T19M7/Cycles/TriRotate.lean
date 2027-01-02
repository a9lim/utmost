import Decidability.M4N2.Gliders.T19M7.Cycles.TriWave

/-!
# Rotating a binary wave back to a repeating trit call

Use the shortest binary representative, ending in zero. Just before
executing that zero the positive interpreter is in state N. The data
in that state give the repeated call.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}

theorem runsTogether {a : W → W} {r : Tri.Result}
    (d : Suffix.Run a u w v) (f : Suffix.Run a v s r) :
    Suffix.Run a u (w++s) r := by
  induction d with
  | nil => exact f
  | zero t _ ih => exact .zero t (ih f)
  | one _ ih => exact .one (ih f)

theorem noData (p : wave w) (g : Full w v) (d : v≠hit) : False := by
  have t := (restart p).mp g
  have u := runsTogether g (s:=[I]) (.one (.nil _))
  have a := t.det u
  cases v <;> first | contradiction | cases a

theorem leading (g : wave w) : ∃ n s, w = wrap n s := by
  obtain ⟨k,s,h⟩ := (Cross.action g).1
  cases k with
  | zero => exact ((by decide : I ≠ O) (List.cons.inj h).1).elim
  | succ k =>
    rw [put] at h
    have d := (List.cons.inj h).2
    rcases Space.last_cell s with rfl|⟨u,b,rfl⟩
    · have a : w ++ [I] = put I k [O] ++ [O] := by
        rw [Control.put_append]; exact d
      have := (Space.matching a).2
      contradiction
    · have a : w ++ [I] = put I k (O :: O :: u) ++ [b] := by
        rw [Control.put_append]; exact d
      obtain ⟨rfl,_⟩ := Space.matching a
      rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [wave,Space.probe,put,List.append_nil] at g
        cases e : List.length (put I (2*j) (O :: O :: u)) with
        | zero => rw [e,Control.prefixJ] at g; contradiction
        | succ k =>
          rw [e,Space.even_run] at g
          exact ((by decide : O ≠ I) (List.cons.inj (Option.some.inj g)).1).elim
      · exact ⟨_,_,rfl⟩

theorem missing (p : wave (w++[O])) : Space.probe w 0 = none := by
  cases t : Space.probe w 0 with
  | none => rfl
  | some y =>
    rw [Space.probe,put,List.append_nil] at t
    have d := Sister.local_call t [O]
    rw [wave,d] at p
    have r := Space.matching (y:=I :: (w++[O])) (b:=I) (Option.some.inj p)
    have := r.2
    contradiction

theorem before (g : wave (w++[O])) :
    ∃ x, Full w (exit x) ∧ width x=w.length+1 := by
  obtain ⟨v,h,d,_⟩ := on_failure (missing g)
  cases v with
  | hit => contradiction
  | nextW =>
    have u := runsTogether h (s:=[O]) (.zero (.skip _) (.nil _))
    exact (noData g u (by simp)).elim
  | exit x =>
    have t := final_score (missing g) h d
    have m : O ∈ w := by
      obtain ⟨n,s,a⟩ := leading g
      rcases Space.last_cell s with rfl|⟨v,b,rfl⟩
      · have d : w++[O]=put I (2*n+1) [O]++[O] := by
          rw [Control.put_append]; exact a
        rw [(Space.matching d).1,contains]; simp
      · have d : w++[O]=put I (2*n+1) (O::O::v)++[b] := by
          rw [Control.put_append]; exact a
        rw [(Space.matching d).1,contains]; simp
    rw [initialScore,if_pos m,score] at t
    exact ⟨_,h,by omega⟩

theorem arrival (p : w++[O] = wrap n s) (h : Full w (exit x)) :
    Trace (i e) (callT (t (Block.zeros n e)),s) (callT x,[I]) := by
  rcases Space.last_cell s with rfl|⟨u,b,rfl⟩
  · have d : w++[O]=put I (2*n+1) [O]++[O] := by
      rw [Control.put_append]; exact p
    rw [(Space.matching d).1,Full,Cross.turn_odd,Cross.onD] at h
    cases h
  · have d : w++[O]=wrap n u ++[b] := by
      rw [wrap,Control.put_append]; exact p
    obtain ⟨rfl,rfl⟩ := Space.matching d
    rw [Full,wrap,Cross.turn_odd,Cross.onD,Cross.onD] at h
    have a := (Trace.eval h (by simp) [O]).last (.tickN _ _)
    exact .more (.marker _ _) a

theorem atMarker (p : wave (wrap n s)) :
    Trace (i e) (go (exit e),wrap n s)
      (callT (t (Block.zeros n e)),s ++ [I]) := by
  rw [wave,wrap,Control.put_append] at p
  have g : Space.probe (wrap n s) 0 =
      some (put I (2*n+2) (O :: O :: (s ++ [I]))) := p
  have := read g
  rwa [Short.padEven] at this

theorem circle (g : wave (w++[O])) (h : Full w (exit x)) (p : w++[O] = wrap n s) :
    Trace (i e) (callT x,[]) (callT (t (Block.zeros n e)),s) := by
  obtain ⟨z,h₀,r⟩ := before g
  cases h.det h₀
  have d := (Trace.eval h (by simp) [O]).last (.tickN _ _)
  have f := atMarker (p ▸ g : wave (wrap n s))
  rw [p] at d
  apply Trace.dropTurn
  rcases d.aligned f with a|a
  · exact a
  · have len := congrArg List.length p
    have eq := sep (f := (callT (t (Block.zeros n e)), s ++ [I])) ⟨n,rfl⟩ a (by
      simp only [wrap,total,mass,width,width_zero,length_put,List.length_append,
        List.length_cons,List.length_nil] at len ⊢
      omega)
    rw [eq]
    exact .same _

theorem spins (g : wave (w++[O])) (h : Full w (exit x)) : Spins x := by
  obtain ⟨n,s,p⟩ := leading g
  exact (circle g h p).join (arrival p h)

theorem fromWave (g : wave (w++[O])) :
    ∃ x, Full w (exit x) ∧ Spins x ∧ width x=w.length+1 := by
  obtain ⟨_,h,t⟩ := before g
  exact ⟨_,h,spins g h,t⟩

theorem unique (g : wave (w++[O])) (h : Full w (exit x))
    (d : wave (p++[O])) (u : Full p (exit x)) : w=p := by
  obtain ⟨n,s,a⟩ := leading g
  obtain ⟨j,l,b⟩ := leading d
  obtain ⟨y,c,e₁⟩ := before g
  obtain ⟨z,f,e₂⟩ := before d
  cases h.det c
  cases u.det f
  have t := uniqueSpill (circle g h a) (circle d u b) ⟨_,rfl⟩ ⟨_,rfl⟩ (by
    have r := congrArg List.length a
    have v := congrArg List.length b
    simp only [wrap,total,mass,width,width_zero,length_put,List.length_append,
      List.length_cons,List.length_nil] at r v ⊢
    omega)
  obtain ⟨tt,rfl⟩ := Prod.mk.inj t
  have r := congrArg width (W.t.inj (Engine.State.callT.inj tt))
  rw [width_zero,width_zero] at r
  obtain rfl : j=n := by omega
  exact List.append_cancel_right (a.trans b.symm)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel
