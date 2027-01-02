import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthScale

/-!
# Bounded scalar decrements are precisely eventually periodic decrements
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse Rays Tiles.Golden
variable {x y z u v w a b c r s : W} {m n j k d l p : Nat} {t₁ : Result}

def Seq (n j) := Gap (path n j)
def Cycle (n k) := ∀ j, Seq n (k+j)=Seq n j
def Repeats (n) := ∃ i j, Cycle (path n i) (j+1)

theorem path_cat (n i j) : path n (i+j)=path (path n i) j := by
  induction i generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,path,ih,path]

theorem path_at (n i j) : Seq n (i+j)=Seq (path n i) j := by
  rw [Seq,path_cat]; rfl

theorem Repeats.prev (p : Repeats (path n k)) : Repeats n := by
  obtain ⟨i,j,t⟩ := p
  exact ⟨k+i,_,by rw [path_cat]; exact t⟩

theorem Repeats.back (p : Repeats (G n)) : Repeats n :=
  Repeats.prev (k:=1) p

theorem flat_seq (n j) : Seq (flat n) j=1 := by
  induction j generalizing n with
  | zero =>
    have := flatHi n
    rw [Seq,path,Gap,exterior]; omega
  | succ j ih =>
    rw [Seq,path,onward]
    exact ih _

theorem flat_rep (n) : Repeats (flat n) :=
  ⟨0,0,fun _ => (flat_seq n _).trans (flat_seq n _).symm⟩

theorem hit_rep : Repeats 0 := by
  refine ⟨0,0,fun j => ?_⟩
  rw [Nat.add_comm 1 j,Seq,path,path,zero_G]; rfl

theorem direct_rep {b : Bool} (p : direct k x=some b) : Repeats (codeN x) := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    apply Repeats.back
    rw [direct] at p
    have d := correct x
    rw [codeN,G,d.num]
    cases t : play x with
    | hit => rw [number,phi_zero]; exact hit_rep
    | exit u => rw [number,(sides _).2]; exact flat_rep _
    | nextW u =>
      rw [t] at p
      rw [number,(sides _).1]
      exact ih p

theorem same_seq (p : Forever u) (h : Pre u x) (j) :
    Seq (codeN x) j=Seq (codeN u) j := by
  obtain ⟨v,a⟩ := p j
  obtain ⟨w,b⟩ := (p j).extend h
  obtain ⟨z,rfl⟩ := prefix_route a h b
  rw [Seq,Seq,arrive a,arrive b]
  obtain ⟨_,q⟩ := p.loop a 1
  obtain ⟨_,t,_⟩ := q.first
  exact dec_data t (by simp) _

theorem periodic_return (p : Route Takes (k+1) u (cat u s)) (a : Pre u x) :
    Cycle (codeN x) (k+1) := by
  have t := (prefix_repeat p (Nat.succ_pos _) (Pre.self u)).forever
  intro j
  rw [same_seq t a,same_seq t a,path_at,arrive p]
  exact same_seq t ⟨_,rfl⟩ _

theorem Key.periodic (p : Key x) : Repeats (codeN x) := by
  obtain ⟨_,_,_,_,_,h,t,g⟩ := p
  exact ⟨_,_,by rw [arrive h]; exact periodic_return g t⟩

theorem periodic (p : Finishes x) : Repeats (codeN x) := by
  obtain ⟨k,v,f⟩ := p
  cases a : direct k x with
  | some => exact direct_rep a
  | none =>
    rw [test,a,count] at f
    by_cases h : probe k (capacity k) x=true
    · exact ((check _ _ _).mp h).key.periodic
    simp only [if_neg h] at f; contradiction

theorem bound_init (n k) : ∃ c, ∀ j, j<k → Seq n j≤c := by
  induction k with
  | zero => exact ⟨0,fun j l => by omega⟩
  | succ k ih =>
    obtain ⟨c,p⟩ := ih
    refine ⟨c+Seq n k,fun i l => ?_⟩
    by_cases h : i=k
    · rw [h]; omega
    have := p i (by omega)
    omega

theorem Repeats.limited (p : Repeats n) : Limited n := by
  obtain ⟨b,j,t⟩ := p
  obtain ⟨c,h⟩ := bound_init n (b+(j+1))
  refine ⟨c,fun a => ?_⟩
  change Seq n a≤c
  induction a using Nat.strongRecOn with
  | _ a ih =>
    by_cases l : a<b+(j+1)
    · exact h a l
    obtain ⟨u,rfl⟩ : ∃ u, a=b+(j+1+u) := ⟨a-(b+(j+1)),by omega⟩
    rw [path_at,t,←path_at]
    exact ih _ (by omega)

theorem scalar (x) : Limited (codeN x) ↔ Finishes x :=
  ⟨limited_end,fun h => (periodic h).limited⟩

theorem tail_limit (h : Limited n) : Limited (G n) := by
  obtain ⟨d,p⟩ := h
  exact ⟨_,fun j => p (j+1)⟩

theorem recurrence (n) : Limited n ↔ Repeats n := by
  refine ⟨fun h => Repeats.back ?_,Repeats.limited⟩
  have t := tail_limit h
  rcases orbit_cases n with e|⟨k,e⟩|⟨k,e⟩
  · rw [e]; exact hit_rep
  · rw [e]; exact flat_rep _
  rw [e,←unpack_ok k] at t ⊢
  exact periodic (limited_end t)

theorem all_limited : (∀ n, Limited n) ↔ Stops := by
  refine ⟨fun h x => limited_end (h _),?_⟩
  intro s n
  apply Repeats.limited
  apply Repeats.back
  rcases orbit_cases n with e|⟨k,e⟩|⟨k,e⟩
  · rw [e]; exact hit_rep
  · rw [e]; exact flat_rep _
  rw [e,←unpack_ok k]
  exact periodic (s _)

theorem all_repeats : (∀ n, Repeats n) ↔ Stops :=
  (forall_congr' (fun n => (recurrence n).symm)).trans all_limited

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
