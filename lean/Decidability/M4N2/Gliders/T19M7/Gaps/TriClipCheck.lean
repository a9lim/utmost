import Decidability.M4N2.Gliders.T19M7.Gaps.TriClipLoop

/-!
# An executable finite check for bounded M7 recursion
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

open Dependency

theorem collide (a : Nat → Nat) (d : Nat) (b : ∀ j, j≤d → a j<d) :
    ∃ i j, i<j ∧ j≤d ∧ a i=a j := by
  induction d generalizing a with
  | zero => exfalso; have := b 0 (Nat.le_refl _); omega
  | succ d ih =>
    by_cases h : ∃ i : Fin (d+1), a i.val=a (d+1)
    · obtain ⟨i,e⟩ := h
      exact ⟨_,_,i.isLt,Nat.le_refl _,e⟩
    have r : ∀ i, i≤d → a i ≠ a (d+1) :=
      fun i l e => h ⟨⟨i,by omega⟩,e⟩
    let g (i : Nat) := if a i=d then a (d+1) else a i
    have u : ∀ i, i≤d → g i<d := by
      intro i l
      have := b i (by omega)
      have := b (d+1) (Nat.le_refl _)
      have := r i l
      unfold g; split <;> omega
    obtain ⟨i,j,x,y,z⟩ := ih g u
    refine ⟨i,j,x,by omega,?_⟩
    have := r i (by omega)
    have := r j y
    unfold g at z
    split at z <;> split at z <;> omega

def Segment (m n k : Nat) : Prop :=
  ∀ i, i<k → 0<atBit m i n ∧ atBit m i n%2=0

theorem Segment.collision (h : Segment m n (2^m)) :
    ∃ i j, i<j ∧ j<2^m ∧ atBit m i n=atBit m j n := by
  have p := Nat.two_pow_pos m
  have bound : ∀ j, j≤2^m-1 → (atBit m j n)/2-1 < 2^m-1 := by
    intro j l
    have := h j (by omega)
    have t := atBit_lt m j n
    rw [Nat.pow_succ] at t
    omega
  obtain ⟨i,j,a,b,c⟩ := collide _ _ bound
  have := h i (by omega)
  have := h j (by omega)
  exact ⟨i,j,a,by omega,by omega⟩

theorem Segment.safe (h : Segment m n (2^m)) : Safe m n := by
  obtain ⟨i,j,a,b,c⟩ := h.collision
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases q : t<j
    · exact h t (by omega)
    change 0<atBit m t n ∧ atBit m t n%2=0
    rw [show t=j+(t-j) by omega,atBit_sum,← c,← atBit_sum]
    exact ih _ (by omega)

def checkClip (m : Nat) : Nat → Nat → Bool
 | 0,_ => true
 | k+1,n =>
    let r := clip m n
    if r=0 ∨ r%2≠0 then false
    else
      let v := Double.Seven.B r
      if v=r then true else checkClip m k v

theorem atBit_head (m n k) :
    atBit m (k+1) n=atBit m k (Double.Seven.B (clip m n)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atBit,ih]; rfl

theorem atBit_fixed (a : Double.Seven.B (clip m n)=clip m n) (k) :
    atBit m k n=clip m n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [atBit,ih,a,clip_clip]

theorem checkClip_spec (m k n) : checkClip m k n=true ↔ Segment m n k := by
  induction k generalizing n with
  | zero => exact ⟨fun _ i h => (Nat.not_lt_zero i h).elim,fun _ => rfl⟩
  | succ k ih =>
    rw [checkClip]
    dsimp only
    split
    · rename_i h
      constructor
      · intro t; contradiction
      · intro p
        have g := p 0 (Nat.succ_pos _)
        rw [atBit] at g
        rcases h with t|t
        · exact (Nat.ne_of_gt g.1 t).elim
        · exact (t g.2).elim
    · rename_i h
      have value : 0<clip m n ∧ clip m n%2=0 := ⟨Nat.pos_of_ne_zero (fun q => h (.inl q)),
        Decidable.byContradiction (fun q => h (.inr q))⟩
      split
      · rename_i e
        refine ⟨fun _ i _ => ?_,fun _ => rfl⟩
        rw [atBit_fixed e]; exact value
      · rw [ih]
        constructor
        · intro p i u
          cases i with
          | zero => rw [atBit]; exact value
          | succ i => rw [atBit_head]; exact p _ (by omega)
        · intro p i u
          rw [← atBit_head]; exact p _ (by omega)

def testClip (m n : Nat) := checkClip m (2^m) n

theorem testClip_spec (m n) : testClip m n=true ↔ Safe m n := by
  rw [testClip,checkClip_spec]
  exact ⟨Segment.safe,fun p i _ => p i⟩

theorem testClip_program (m w) :
    testClip m (Double.Seven.start w)=true ↔ Blank (Enter w) ∧ Box m (Enter w) :=
  (testClip_spec _ _).trans (safe_iff _ _)

theorem Safe.monotone (h : Safe m n) (l : m≤j) : Safe j n := by
  obtain ⟨w,rfl⟩ := representative h.positive h.even
  obtain ⟨p,b⟩ := (safe_iff _ _).mp h
  exact (safe_iff _ _).mpr ⟨p,fun _ _ d => Nat.le_trans (b d) l⟩

theorem Safe.period (h : Safe m n) :
    ∃ i j, i+(j+1)<2^m ∧ atBit m (j+1) (atBit m i n)=atBit m i n := by
  have p : Segment m n (2^m) := fun j _ => h j
  obtain ⟨i,j,a,b,c⟩ := p.collision
  exact ⟨i,j-i-1,by omega,by rw [← atBit_sum,show i+(j-i-1+1)=j by omega,c]⟩

theorem Safe.root (h : Safe m n) (c : IsSelf (m+2)) (f : Known (m+1)) :
    ∃ i t, i+1<2^m ∧ clip m (nth i n)=Double.Seven.root t := by
  obtain ⟨i,j,l,b⟩ := h.period
  obtain ⟨t,a⟩ := (h.tail i).classify b c f
  exact ⟨i,t,by omega,by rw [← h.project,a]⟩

theorem Safe.linear (h : Safe m n) (g : Double.Seven.B (clip m n)=clip m n) (j) :
    nth j n=clip m n+2^j*(n-clip m n) := by
  have r : clip m n≤n := Nat.mod_le _ _
  induction j with
  | zero => rw [nth,Nat.pow_zero,Nat.one_mul]; omega
  | succ j ih =>
    have t := (h.on_orbit j).affine
    rw [← h.project,atBit_fixed g,g] at t
    rw [nth_sum,nth,nth,Nat.pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc]; omega

theorem Safe.drift (h : Safe m n) (c : IsSelf (m+2)) (f : Known (m+1)) :
    ∃ i t k, i+1<2^m ∧ Double.Seven.root t < 2^(m+1) ∧
       ∀ j, nth (i+j) n=Double.Seven.root t+2^(m+1)*(2^j*k) := by
  obtain ⟨i,t,b,e⟩ := h.root c f
  have g : Double.Seven.B (clip m (nth i n))=clip m (nth i n) := by
    rw [e]; exact fixed t
  refine ⟨i,t,(nth i n)/2^(m+1),b,by rw [← e]; exact clip_lt _ _,?_⟩
  intro j
  have d : clip m (nth i n)+2^(m+1)*(nth i n/2^(m+1))=nth i n := Nat.mod_add_div _ _
  have a : nth i n - clip m (nth i n)=2^(m+1)*(nth i n/2^(m+1)) := by omega
  rw [nth_sum,(h.on_orbit i).linear g j,a,e,Nat.mul_left_comm (2^j) (2^(m+1))]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
