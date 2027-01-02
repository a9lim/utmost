import Decidability.M4N2.Gliders.T19M7.Cycles.TriMinus

/-!
# A bijection of direct arithmetic self-calls with fixed trit data on T19
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem snoc (w) : Double.c (w++[I])=Double.c w + 2^w.length := by
  have t := sum (w++[I])
  rw [mask_app,show mask [I]=0 by rfl,Nat.mul_zero,Nat.add_zero,
    List.length_append,List.length_cons,List.length_nil,Nat.pow_succ] at t
  have := sum w; omega

theorem trim (w : Word) (p : 1<Double.c w) : ∃ t, Double.c w=Double.c (t++[I]) := by
  rcases Space.last_cell w with rfl|⟨w,j,rfl⟩
  · rw [Double.ce] at p; contradiction
  · rcases bit j with rfl|rfl
    · rw [c0] at p ⊢
      exact trim w p
    · exact ⟨_,rfl⟩
termination_by w.length
decreasing_by simp_all

theorem index_succ (n w) : index (n+1) w = 4*index n w := by
  rw [index,index,Body,Body,Nat.mul_succ]
  exact Double.twiceCode _

theorem shaped (a : Double.E k) (p : Double.Image k) : ∃ n w, k=index n w := by
  induction a with
  | odd j =>
    obtain ⟨m,rfl,e⟩ := Double.oddImage p
    have := e.pos
    have t := Double.rep_ok (n:=m+1) (by omega)
    obtain ⟨w,f⟩ := trim _ (by rw [t]; omega)
    refine ⟨0,w,?_⟩
    change 2*(2*m)+1=Double.c (O :: O :: (w++[I]))
    rw [Double.co,Double.co,←f,t]; omega
  | @four j a ih =>
    have q := Double.strip (Double.strip (x:=2*j) ((show 4*j=2*(2*j) by omega) ▸ p))
    obtain ⟨n,w,rfl⟩ := ih q
    exact ⟨n+1,w,(index_succ _ _).symm⟩

theorem Direct.shape (p : Direct k) : ∃ n w, k=index n w := by
  rcases Double.direct p with h|⟨j,rfl,a,b⟩
  · exact ⟨0,[],h⟩
  · obtain ⟨n,w,rfl⟩ := shaped a b
    exact ⟨n+1,w,(index_succ _ _).symm⟩

theorem idx (n w) : index n w=Double.c (Body n w++[I]) := by
  rw [index,Body,Body,Control.put_append]; rfl

theorem bounds (n w) : 2^(Body n w).length < index n w ∧
    index n w < 2^((Body n w).length+1) := by
  have p := Double.pos (Body n w)
  have f := sum (Body n w)
  have a : 0 < mask (Body n w) := by
    rw [Body,digits_one,mo]
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
  rw [idx,snoc,Nat.pow_succ]
  constructor <;> omega

theorem index_inj (p : index n w=index j s) : n=j ∧ w=s := by
  have a := bounds n w
  have b := bounds j s
  have d : (Body n w).length = (Body j s).length := by
    rcases Nat.lt_trichotomy (Body n w).length (Body j s).length with h|h|h
    · have := Nat.pow_le_pow_right (by decide : 0<2) h; exfalso; omega
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0<2) h; exfalso; omega
  rw [idx,idx,snoc,snoc,d] at p
  have g := sum (Body n w)
  have := sum (Body j s)
  rw [d] at g
  obtain ⟨h,rfl⟩ := form_eq (mask_equal d (show mask (Body n w) = mask (Body j s) by omega))
  exact ⟨by omega,rfl⟩

def Match (x : W) (k : Nat) := ∃ n w, Rel n w x ∧ k=index n w

theorem Match.same_index (p : Match x n) (q : Match x j) : n=j := by
  obtain ⟨_,_,a,rfl⟩ := p
  obtain ⟨_,_,b,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := a.same_word b
  rfl

theorem Match.same_data (p : Match x n) (q : Match y n) : x=y := by
  obtain ⟨_,_,a,rfl⟩ := p
  obtain ⟨_,_,b,h⟩ := q
  obtain ⟨rfl,rfl⟩ := index_inj h
  exact a.same_data b

theorem Match.size (p : Match x n) : 2^(width x-1) < n ∧ n < 2^width x := by
  obtain ⟨_,_,a,rfl⟩ := p
  rw [a.width_eq,Nat.add_sub_cancel]
  exact bounds _ _

theorem trit_match (x) : Cycle x ↔ ∃ k, Match x k := by
  constructor
  · intro p
    obtain ⟨n,w,h⟩ := p.find
    exact ⟨_,n,w,h,rfl⟩
  · rintro ⟨_,_,_,p,_⟩; exact p.loop

theorem nat_match (k) : Direct k ↔ ∃ x, Match x k := by
  constructor
  · intro p
    obtain ⟨n,w,rfl⟩ := p.shape
    obtain ⟨x,h⟩ := (direct_rel _ _).mp p
    exact ⟨x,n,w,h,rfl⟩
  · rintro ⟨_,_,_,p,rfl⟩; exact (direct_rel _ _).mpr ⟨_,p⟩

theorem five : Match (t e) 5 :=
  ⟨0,[],⟨.same _,.same _⟩,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
