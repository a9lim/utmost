import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthHigh

/-!
# An executable test for T19 from a bounded-prefix hypothesis
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

variable {f : Bool}

def direct : Nat → W → Option Bool
 | 0,_ => none
 | n+1,x =>
   match play x with
   | hit => some true
   | exit _ => some false
   | nextW v => direct n v

theorem pass (p : Takes x y) : (Accept x ↔ Accept y) := by
  constructor
  · intro h
    cases h with
    | done g => cases p.unique g
    | step g t => cases uniqueTakes p g; exact t
  exact .step p

theorem direct_ok (h : direct n x=some f) : f=true ↔ Accept x := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rw [direct] at h
    have d := correct x
    cases r : play x with
    | hit =>
      rw [r] at h d
      cases h
      exact iff_of_true rfl (.done d)
    | exit u =>
      rw [r] at h d
      cases h
      apply iff_of_false (by decide)
      intro a
      cases a with
      | done g | step g => cases d.unique g
    | nextW y =>
      rw [r] at h d
      exact (ih h).trans (pass d).symm

theorem more (n x) : direct n x=none ↔ Run n x := by
  induction n generalizing x with
  | zero => exact iff_of_true rfl ⟨_,.done _⟩
  | succ n ih =>
    rw [direct]
    have d := correct x
    cases r : play x with
    | hit | exit =>
      rw [r] at d
      apply iff_of_false (by intro h; cases h)
      rintro ⟨_,p⟩
      obtain ⟨_,g,_⟩ := p.first
      cases d.unique g
    | nextW y =>
      rw [r] at d
      constructor
      · intro t
        obtain ⟨_,p⟩ := (ih _).mp t
        exact ⟨_,.more d p⟩
      · rintro ⟨_,p⟩
        obtain ⟨_,g,h⟩ := p.first
        cases uniqueTakes d g
        exact (ih _).mpr ⟨_,h⟩

def probe (k : Nat) : Nat → W → Bool
 | 0,_ => true
 | n+1,x =>
    match play (takeW k x) with
    | nextW v => probe k n v
    | _ => false

theorem atK_succ (p : Takes (takeW k x) y) (n) :
    atK k x (n+1)=atK k y n := by
  induction n with
  | zero => rw [atK,atK,atK,next_eq p]
  | succ n ih => rw [atK,ih,atK]

theorem check (k n x) : probe k n x=true ↔ Test k n x := by
  induction n generalizing x with
  | zero => exact iff_of_true rfl (fun _ a => False.elim (Nat.not_lt_zero _ a))
  | succ n ih =>
    rw [probe]
    have d := correct (takeW k x)
    cases r : play (takeW k x) with
    | hit | exit =>
      rw [r] at d
      apply iff_of_false (by intro h; cases h)
      intro t
      obtain ⟨_,p⟩ := t 0 (by omega)
      cases d.unique p
    | nextW y =>
      rw [r] at d
      constructor
      · intro h j a
        cases j with
        | zero => exact ⟨_,d⟩
        | succ j =>
          rw [atK_succ d]
          exact (ih y).mp h _ (by omega)
      · intro h
        apply (ih y).mpr
        intro j a
        rw [←atK_succ d]
        exact h _ (by omega)

def counters : Nat → Nat × Nat × Nat
 | 0 => (1,1,1)
 | n+1 =>
   let (v,u,w) := counters n
   (1+2*u+w,v,u)

theorem count (n) : counters n=(capacity n,capacity (n-1),capacity (n-2)) := by
  induction n with
  | zero => rw [counters,capacity]
  | succ n ih =>
    rw [counters,ih,capacity]
    rw [show n+1-1=n by omega,show n+1-2=n-1 by omega]

def test (x : W) (k : Nat) : Option Bool :=
  match direct k x with
  | some b => some b
  | none => if probe k (counters k).1 x then some false else none

theorem ok (h : test x k=some f) : f=true ↔ Accept x := by
  rw [test,count] at h
  cases a : direct k x with
  | some b =>
    rw [a] at h
    cases h
    exact direct_ok a
  | none =>
    rw [a] at h
    by_cases t : probe k (capacity k) x=true
    · simp only [if_pos t] at h
      cases h
      exact iff_of_false (by decide) ((check _ _ _).mp t).key.no
    · simp only [if_neg t] at h
      contradiction

theorem absent (x k) : test x k=none ↔ Run k x ∧ ¬Test k (capacity k) x := by
  rw [←more,←check,test,count]
  cases direct k x <;> cases probe k (capacity k) x <;> simp only [Bool.false_eq_true,
    if_false,if_true,reduceCtorEq,not_false_eq_true,not_true_eq_false,
    and_true,and_false]

theorem deep_iff (x) : Deep x ↔ ∀ k, test x k=none := by
  constructor
  · intro h k
    exact (absent x k).mpr ⟨h.1 _,fun g => h.2 g.key⟩
  · intro p
    refine ⟨fun k => ((absent x k).mp (p k)).1,?_⟩
    intro h
    obtain ⟨k,t⟩ := (finite_iff _).mp h
    exact ((absent x k).mp (p k)).2 t

def Finishes (x) := ∃ k b, test x k=some b
def Stops := ∀ x, Finishes x
def NoDeep := ∀ x, Forever x → Key x

theorem finishes (x) : Finishes x ↔ ¬Deep x := by
  rw [deep_iff]
  constructor
  · rintro ⟨k,b,t⟩ h
    rw [h] at t; contradiction
  · intro h
    classical
    by_cases a : Finishes x
    · exact a
    refine (h fun k => ?_).elim
    cases d : test x k with
    | none => rfl
    | some b => exact (a ⟨_,_,d⟩).elim

theorem stops_iff : Stops ↔ NoDeep := by
  constructor
  · intro p x t
    obtain ⟨k,b,h⟩ := p x
    have := (more k x).mpr (t _)
    rw [test,this,count] at h
    by_cases f : probe k (capacity k) x=true
    · exact ((check _ _ _).mp f).key
    simp only [if_neg f] at h
    contradiction
  · exact fun g x => (finishes x).mpr (fun t => t.2 (g _ t.1))

def More (x : W) (j i : Nat) := j=i+1 ∧ test x i=none

theorem accessible (p : Finishes x) : Acc (More x) 0 := by
  obtain ⟨k,b,t⟩ := p
  have g : ∀ a i, k=i+a → Acc (More x) i := by
    intro a
    induction a with
    | zero =>
      intro i e
      refine ⟨i,fun _ h => ?_⟩
      rw [e,Nat.add_zero,h.2] at t
      contradiction
    | succ a ih =>
      intro i e
      exact ⟨i,fun j h => ih j (by rw [h.1]; omega)⟩
  exact g k 0 (Nat.zero_add k).symm

def seek (x i) (a : Acc (More x) i) : {v : Bool // (v=true ↔ Accept x)} :=
  @Acc.rec _ (More x)
    (fun _ _ => {v : Bool // (v=true ↔ Accept x)})
    (fun i _ rec => match e : test x i with
      | some v => ⟨v,ok e⟩
      | none => rec (i+1) ⟨rfl,e⟩) i a

def solveAll (p : Stops) (x) := (seek x 0 (accessible (p x))).val

theorem oracle (p : Stops) : Tri.Oracle (solveAll p) :=
  fun _ => (seek _ 0 (accessible (p _))).property

theorem decided (p : Stops) :
    Utmost.MachineDecidedBy Live.T19Machine
      (Live.decider (checks (orbit_test (oracle p)))) :=
  Tri.decided (oracle p)

theorem all_stops (h : Stack.All) : Stops :=
  fun x => (finishes x).mpr (fun g => g.unknown (h x))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
