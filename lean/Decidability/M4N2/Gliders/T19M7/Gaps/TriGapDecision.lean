import Decidability.M4N2.Gliders.T19M7.Gaps.TriGapPump

/-!
# An executable halting test from the bounded-gap hypothesis on M7

Try doubling finite tests. Every positive answer witnesses an odd term.
A nonhalting certificate can be either a zero or one sufficiently long
block of small gaps.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Double.Seven
variable {m n j k a b d : Nat}
local notation "F" => Double.Seven.B
local notation "Hit" => Double.Seven.Hits

theorem hit_next (h : n%2=0) : Hit n ↔ Hit (F n) := by
  constructor
  · rintro ⟨i,t⟩
    cases i with
    | zero => rw [nth,h] at t; contradiction
    | succ i => exact ⟨i,t⟩
  · rintro ⟨i,t⟩; exact ⟨i+1,t⟩

theorem no_hit (h : LiveAt n) : ¬Hit n := by
  rintro ⟨i,t⟩
  rw [(h i).2] at t; contradiction

theorem no_zero_hit : ¬Hit 0 := by
  rintro ⟨i,t⟩
  rw [zero_nth] at t; contradiction

theorem even_cons (h : n%2=0) (p : EvenFor k (F n)) : EvenFor (k+1) n := by
  intro i e
  cases i with
  | zero => exact h
  | succ i => exact p i (by omega)

structure TooWide (n d k : Nat) : Prop where
  positive : 0<nth k n
  even : EvenFor k n
  large : ∃ i, i<k ∧ d<gap (nth i n)

inductive Check (n d k : Nat) where
 | hit : Hit n → Check n d k
 | zero : (¬ Hit n) → (¬ LiveAt n) → Check n d k
 | small : GoodBlock n d k → Check n d k
 | wide : TooWide n d k → Check n d k

def advance (h : n%2=0) (c : Check (F n) d k) : Check n d (k+1) :=
  match c with
  | .hit p => .hit ((hit_next h).mpr p)
  | .zero p q => .zero (fun a => p ((hit_next h).mp a)) (fun l => q (l.tail 1))
  | .small p =>
    if u : gap n≤d then .small ⟨p.positive,even_cons h p.even,by
      intro i e
      cases i with
      | zero => exact u
      | succ i => exact p.bound _ (by omega)⟩
    else .wide ⟨p.positive,even_cons h p.even,0,Nat.succ_pos _,Nat.lt_of_not_ge u⟩
  | .wide p => .wide ⟨p.positive,even_cons h p.even,by
      obtain ⟨i,a,b⟩ := p.large
      exact ⟨i+1,by omega,b⟩⟩

theorem zero_off : ¬ LiveAt 0 := fun h => Nat.lt_irrefl 0 (h 0).1

def survey (d : Nat) : (k n : Nat) → Check n d k
 | 0,n => if t : n=0 then .zero (t.symm ▸ no_zero_hit) (t.symm ▸ zero_off)
           else .small ⟨Nat.pos_of_ne_zero t,fun _ l => by omega,fun _ l => by omega⟩
 | k+1,n => if t : n=0 then .zero (t.symm ▸ no_zero_hit) (t.symm ▸ zero_off) else
             if h : n%2=0 then advance h (survey d k (F n)) else .hit ⟨0,by rw [nth]; omega⟩

inductive Verdict (n d k : Nat) where
 | done (b : Bool) : (b=true ↔ Hit n) → Verdict n d k
 | more : TooWide n d k → Verdict n d k

def attempt (n m : Nat) : Verdict n (2^(m+1)-1) (2^(m+1)) :=
  match survey (2^(m+1)-1) (2^(m+1)) n with
  | .hit h => .done true (iff_of_true rfl h)
  | .zero h _ => .done false (iff_of_false (by decide) h)
  | .small h => .done false (iff_of_false (by decide)
      (no_hit (h.long (by have := Nat.two_pow_pos (m+1); omega)).1))
  | .wide h => .more h

def test (n m : Nat) : Option Bool :=
  match attempt n m with
  | .done b _ => some b
  | .more _ => none

theorem test_ok {v} (h : test n m=some v) : v=true ↔ Hit n := by
  unfold test at h
  split at h
  · cases h; assumption
  · contradiction

theorem test_more (h : test n m=none) : TooWide n (2^(m+1)-1) (2^(m+1)) := by
  unfold test at h
  split at h
  · contradiction
  · assumption

theorem TooWide.before (h : TooWide n d k) (p : i<k) :
    0<nth i n ∧ nth i n%2=0 := ⟨positive_before h.positive (Nat.le_of_lt p),h.even i p⟩

def Wild (n : Nat) := LiveAt n ∧ ¬∃ d, Bounded n d

theorem wild_iff : Wild n ↔ ∀ m, test n m=none := by
  constructor
  · rintro ⟨h,p⟩ m
    unfold test attempt
    cases eq : survey (2^(m+1)-1) (2^(m+1)) n with
    | hit a => exact (no_hit h a).elim
    | zero _ a => exact (a h).elim
    | small a =>
      have t := a.long (by have := Nat.two_pow_pos (m+1); omega)
      exact (p ⟨_,t.2⟩).elim
    | wide => rfl
  · intro a
    refine ⟨fun i => (test_more (a i)).before (Double.Seven.power_bound i),?_⟩
    rintro ⟨d,h⟩
    obtain ⟨i,_,u⟩ := (test_more (a d)).large
    have := h i
    have := Double.Seven.power_bound d
    omega

theorem bounded_before (h : Bounded (nth j n) d) : ∃ k, Bounded n k := by
  obtain ⟨b,t⟩ := finite_gap n j
  refine ⟨max b d,fun i => ?_⟩
  by_cases a : i<j
  · have := t i a; omega
  · have v := h (i-j)
    rw [← nth_sum,show j+(i-j)=i by omega] at v
    omega

theorem Wild.tail (h : Wild n) (j) : Wild (nth j n) :=
  ⟨h.1.tail j,by rintro ⟨_,u⟩; exact h.2 (bounded_before u)⟩

theorem Wild.high (h : Wild n) (j m) :
    ∃ i, i<2^(m+1) ∧ 2^(m+1)≤gap (nth (j+i) n) := by
  obtain ⟨i,l,a⟩ := (test_more (wild_iff.mp (h.tail j) m)).large
  exact ⟨_,l,by rw [nth_sum]; omega⟩

def Finishes (n : Nat) := ∃ k b, test n k=some b
def Stops := ∀ n, Finishes n
def NoWild := ∀ n, LiveAt n → ∃ d, Bounded n d

theorem finishes_iff (n) : Finishes n ↔ ¬Wild n := by
  rw [wild_iff]
  constructor
  · rintro ⟨k,b,t⟩ g
    rw [g] at t; contradiction
  · intro h
    classical
    by_cases f : Finishes n
    · exact f
    apply False.elim
    apply h
    intro i
    cases t : test n i with
    | none => rfl
    | some b => exact (f ⟨_,_,t⟩).elim

theorem stops_iff : Stops ↔ NoWild := by
  constructor
  · intro p n h
    obtain ⟨m,b,g⟩ := p n
    unfold test attempt at g
    cases eq : survey (2^(m+1)-1) (2^(m+1)) n with
    | hit a => exact (no_hit h a).elim
    | zero _ a => exact (a h).elim
    | small a => exact ⟨_,(a.long (by have := Nat.two_pow_pos (m+1); omega)).2⟩
    | wide => rw [eq] at g; contradiction
  · intro p n
    exact (finishes_iff _).mpr (fun g => g.2 (p _ g.1))

def Larger (n j i : Nat) := j=i+1 ∧ test n i=none

theorem accessible (p : Finishes n) : Acc (Larger n) 0 := by
  obtain ⟨k,b,t⟩ := p
  have g : ∀ a i, k=i+a → Acc (Larger n) i := by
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

def seek (n i : Nat) (a : Acc (Larger n) i) : {v : Bool // (v=true ↔ Hit n)} :=
  @Acc.rec _ (Larger n)
    (fun _ _ => {v : Bool // (v=true ↔ Hit n)})
    (fun i _ rec => match e : test n i with
      | some v => ⟨v,test_ok e⟩
      | none => rec (i+1) ⟨rfl,e⟩) i a

def solve (p : Stops) (n) := (seek n 0 (accessible (p n))).val

theorem oracle (p : Stops) : Double.Seven.Oracle (solve p) :=
  fun _ => (seek _ 0 (accessible (p _))).property

theorem decided (p : Stops) :
    Utmost.MachineDecidedBy Sister.M (Sister.decideWith (Double.Seven.checks (oracle p))) :=
  Double.Seven.decided (oracle p)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
