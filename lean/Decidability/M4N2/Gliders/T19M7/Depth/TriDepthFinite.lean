import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthWalk

/-!
# An exact finite bound on the number of prefix states

Count all possible values of takeW, including the empty word.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

def capacity : Nat → Nat
 | 0 => 1
 | k+1 => 1+2*capacity (k-1)+capacity (k-2)
termination_by k => k

theorem capacity_pos (k) : 0<capacity k := by
  cases k <;> rw [capacity] <;> omega

def index : Nat → W → Nat
 | 0,_ => 0
 | _+1,e => 0
 | k+1,o x => 1+index (k-1) x
 | k+1,i x => 1+capacity (k-1)+index (k-1) x
 | k+1,t x => 1+2*capacity (k-1)+index (k-2) x
termination_by structural _ x => x

theorem index_lt (k x) : index k x<capacity k := by
  induction x generalizing k with
  | e => cases k <;> rw [index] <;> exact capacity_pos _
  | o x ih | i x ih | t x ih =>
    cases k with
    | zero => exact capacity_pos _
    | succ k =>
      have := ih (k-1)
      have := ih (k-2)
      rw [index,capacity]
      omega

theorem code (h : index k x=index k y) : takeW k x=takeW k y := by
  induction x generalizing k y with
  | e =>
    cases k with
    | zero => simp only [takeW]
    | succ k => cases y <;> simp only [index] at h <;> first | rfl | omega
  | o x ih | i x ih | t x ih =>
    cases k with
    | zero => simp only [takeW]
    | succ k =>
      have := index_lt (k-1) x
      cases y with
      | e => rw [index,index] at h; omega
      | o y | i y | t y =>
        have := index_lt (k-1) y
        rw [index,index] at h
        rw [takeW,takeW]
        first | exfalso; omega | exact congrArg _ (ih (by omega))

theorem clipped (k x n) : takeW k (atK k x n)=atK k x n := by
  have once (k z) : takeW k (takeW k z)=takeW k z := by
    induction z generalizing k with
    | e => cases k <;> rfl
    | o z ih | i z ih | t z ih =>
      cases k <;> simp only [takeW,ih]
  cases n <;> rw [atK] <;> exact once _ _

theorem again (k x) :
    ∃ n j, n+(j+1)≤capacity k ∧ atK k x n=atK k x (n+(j+1)) := by
  obtain ⟨n,l,g,b,h⟩ := Lap.collide (fun a => index k (atK k x a)) (capacity k)
    (fun _ _ => index_lt _ _)
  have f := code h
  rw [clipped,clipped] at f
  exact ⟨n,l-n-1,by omega,by rwa [show n+(l-n-1+1)=l by omega]⟩

theorem Test.between (h : Test k (n+j) x) :
    ∃ z, Route Takes j (atK k x n) z ∧ Pre (atK k x (n+j)) z := by
  induction j with
  | zero => exact ⟨_,.done _,Pre.self _⟩
  | succ j ih =>
    obtain ⟨_,a,⟨u,rfl⟩⟩ := ih (fun i l => h i (by omega))
    obtain ⟨v,p⟩ := h (n+j) (by omega)
    obtain ⟨_,_,f⟩ := lift p u
    refine ⟨_,a.join (.one f),?_⟩
    rw [←Nat.add_assoc,atK,next_eq p]
    exact (cut k _).1.thenPre ⟨_,rfl⟩

def Key (x : W) := ∃ n j y u s, Route Takes n x y ∧ Pre u y ∧
  Route Takes (j+1) u (cat u s)

theorem found (h : Test k (capacity k) x) :
    ∃ n j y u s, n+(j+1)≤capacity k ∧ width u≤k+2 ∧ Route Takes n x y ∧
      Pre u y ∧ Route Takes (j+1) u (cat u s) := by
  obtain ⟨n,j,l,r⟩ := again k x
  have t : Test k n x := fun i b => h i (by omega)
  obtain ⟨y,f⟩ := t.lower.runs
  obtain ⟨z,g,⟨s,e⟩⟩ := Test.between
    (show Test k (n+(j+1)) x from fun i a => h i (by omega))
  rw [←r] at e
  exact ⟨n,j,y,_,s,l,atK.width_bound _ _ _,f,t.project f,by rwa [←e]⟩

theorem Test.key (h : Test k (capacity k) x) : Key x := by
  obtain ⟨_,_,_,_,_,_,_,p,a,b⟩ := found h
  exact ⟨_,_,_,_,_,p,a,b⟩

theorem runs (P : W → Prop) (h : ∀ i, i<capacity k → P (atK k x i)) :
    ∀ i, P (atK k x i) := by
  obtain ⟨n,j,l,r⟩ := again k x
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases b : i<capacity k
    · exact h i b
    obtain ⟨v,rfl⟩ : ∃ v, i=n+(j+1)+v := ⟨i-(n+(j+1)),by omega⟩
    rw [←atK.agree r]
    apply ih <;> omega

theorem Test.pump (h : Test k (capacity k) x) (t) : Test k t x :=
  fun j _ => runs _ h j

theorem Test.thin (h : Test k (capacity k) x) : Thin (k+2) x :=
  fun i => (h.pump i).lower

theorem local_test (p : Blocked d (capacity (d+1)) x) :
    Key x ∧ Thin (d+3) x := ⟨p.upper.key,p.upper.thin⟩

theorem Enough.small (p : Enough (d+1) u x) (t : Small d x) : Small d u := by
  obtain ⟨b,e⟩ := p
  rcases e with rfl|e
  · exact t
  obtain ⟨a,z,h,l,g⟩ := t
  exact ⟨_,_,h.pair b (by omega),l,g⟩

theorem Blocked.guard (p : Blocked d n x) :
    ∀ j, j<n → Small d (atK (d+1) x j) := by
  intro j l
  have t : Blocked d j x := fun i b => p i (by omega)
  obtain ⟨_,f⟩ := t.runs
  exact (t.project f).small (p j l _ f)

theorem exact_test (d x) :
    Thin d x ↔ ∀ i, i<capacity (d+1) → Small d (atK (d+1) x i) := by
  constructor
  · intro p
    exact (p _).guard
  · intro p
    have t : Test (d+1) (capacity (d+1)) x := fun i b => (p i b).step
    exact fun _ j _ _ f => (runs _ p j).extend ((t.pump j).project f)

theorem sharp (d x) : Thin d x ↔ Blocked d (capacity (d+1)) x :=
  ⟨fun h => h _,fun p => (exact_test _ _).mpr p.guard⟩

theorem atK_initial (h : takeW k x=takeW k y) (n) : atK k x n=atK k y n :=
  by simpa only [Nat.zero_add] using atK.agree (n:=0) (j:=0) h n

theorem same (h : takeW (d+1) x=takeW (d+1) y) : Thin d x ↔ Thin d y := by
  rw [exact_test,exact_test]
  simp only [atK_initial h]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
