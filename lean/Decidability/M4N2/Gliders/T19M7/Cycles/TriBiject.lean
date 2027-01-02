import Decidability.M4N2.Gliders.T19M7.Cycles.TriFixed

/-!
# Bijection of one-turn repetitions with positive fixed points
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}

open Double.Seven

theorem Trace.no_empty (d : Trace b f (callT x,[])) : f=(callT x,[]) := by
  generalize e : (callT x,([] : Word)) = g at d
  induction d with
  | same => rfl
  | more p _ ih =>
    cases ih e
    cases p <;> cases e

theorem Trace.pinned (d : Trace b (callT x,[I]) (callT y,[I])) : x=y := by
  have g := (Trace.dropTurn (p:=[]) (q:=[]) d).no_empty
  cases g; rfl

theorem spinning (a : Spins x) : ∃ w, wave (w++[O]) ∧ Full w (exit x) := by
  obtain ⟨n,s,g,t,_⟩ := rotateTrace a
  rcases Space.last_cell (wrap n s) with f|⟨w,j,f⟩
  · have := congrArg List.length f
    simp only [wrap,length_put,List.length_cons,List.length_nil] at this
    exfalso; omega
  rw [f] at g t
  rcases bit j with rfl|rfl
  · obtain ⟨y,h,_⟩ := before g
    have d := (Trace.eval h (by simp) [O]).last (.tickN _ _)
    have r : x=y := by
      rcases t.aligned d with l|l
      · exact l.pinned
      · exact l.pinned.symm
    exact ⟨w,g,r ▸ h⟩
  · cases (Trace.dropTurn (q:=[]) t).no_empty

theorem shortest_eq (d : Double.Seven.start (w++[O])=Double.Seven.start (p++[O])) : w=p := by
  obtain ⟨a,b⟩ := bit_length w
  obtain ⟨c,f⟩ := bit_length p
  have r : w.length=p.length := by
    rcases Nat.lt_trichotomy w.length p.length with h|h|h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show w.length+2 ≤ p.length+1 by omega)
      exfalso; omega
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show p.length+2 ≤ w.length+1 by omega)
      exfalso; omega
  apply List.append_cancel_right (bs := [O])
  apply mask_equal
  · simp [r]
  · unfold Double.Seven.start at d; omega

def Joined (x : W) (n : Nat) : Prop :=
  ∃ w, wave (w++[O]) ∧ Full w (exit x) ∧ n=Double.Seven.start (w++[O])

theorem Joined.same_nat (d : Joined x m) (g : Joined x n) : m=n := by
  obtain ⟨_,p,q,rfl⟩ := d
  obtain ⟨_,t,h,rfl⟩ := g
  rw [unique p q t h]

theorem Joined.same_trits (d : Joined x n) (g : Joined y n) : x=y := by
  obtain ⟨_,p,q,rfl⟩ := d
  obtain ⟨_,_,h,t⟩ := g
  cases shortest_eq t
  exact Result.exit.inj (q.det h)

theorem Joined.bounds (d : Joined x n) :
    2^width x ≤ n ∧ n < 2^(width x+1) := by
  obtain ⟨w,p,q,rfl⟩ := d
  obtain ⟨_,t,r⟩ := before p
  cases q.det t
  rw [r]; exact bit_length _

theorem join_trit (x : W) : (∃ n, Joined x n) ↔ Spins x := by
  constructor
  · rintro ⟨_,w,p,q,_⟩; exact spins p q
  · intro p
    obtain ⟨_,h,t⟩ := spinning p
    exact ⟨_,_,h,t,rfl⟩

theorem join_nat (n : Nat) : (∃ x, Joined x n) ↔ 0<n ∧ Double.Seven.B n=n := by
  constructor
  · rintro ⟨_,w,p,_,rfl⟩; exact (wave_iff _).mp p
  · rintro ⟨p,h⟩
    obtain ⟨_,_,t,g,d,_⟩ := fixed_call p h
    exact ⟨_,_,g,d,t⟩

theorem join_code (j : Nat) : Joined (i (Short.known j)) (root j) :=
  ⟨_,code_wave j,code_reads j,(code_value j).symm⟩

theorem Joined.known (d : Joined x n) : x=i (Short.known j) ↔ n=root j := by
  constructor
  · rintro rfl; exact d.same_nat (join_code _)
  · rintro rfl; exact d.same_trits (join_code _)

theorem classification :
    (∀ n, 0<n → Double.Seven.B n=n → ∃ j, n=root j) ↔
      ∀ x, Short.Around x → ∃ j, x=Short.known j := by
  constructor
  · intro d x p
    have r : ∀ a, Spins a → ∃ j, a=i (Short.known j) := by
      intro a t
      obtain ⟨n,h⟩ := (join_trit _).mpr t
      obtain ⟨u,v⟩ := (join_nat _).mp ⟨_,h⟩
      obtain ⟨j,f⟩ := d n u v
      exact ⟨_,h.known.mpr f⟩
    rcases spin p with t|⟨_,_,_,t⟩
    · obtain ⟨_,h⟩ := r _ t
      exact ⟨_,W.i.inj h⟩
    · obtain ⟨_,h⟩ := r _ t
      contradiction
  · intro d n p h
    obtain ⟨x,g⟩ := (join_nat _).mpr ⟨p,h⟩
    have := g.bounds.2
    exact covered (k:=width x) (fun x _ => d x) p h (Nat.lt_of_lt_of_le this
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

theorem direct_iff (x : W) : Spins (i x) ↔ Short.Direct x := by
  refine ⟨?_,spinDirect⟩
  intro d
  rcases (Dependency.one_iff x).mp d.path with p|⟨y,h,_⟩
  · exact p
  · rcases d.aligned (Trace.positive h []) with t|t <;> cases t.pinned

theorem pair_iff (y : W) : Spins (o y) ↔
    ∃ x, PCall y (exit x) ∧ PCall x (nextW (o y)) :=
  (zero_iff y).trans (Dependency.viaZero y)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel
