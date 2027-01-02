import Decidability.M4N2.Gliders.T19M7.Tiles.T19GoldOrbit

/-!
# Two closed families and a ternary alphabet

The image of G consists of zero and two types of codes. The first
type has a fixed decrement forever. Split the argument of the second
type by three prefix maps. One of these is also a closed family.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Rays

open Utmost Tiles Tiles.Golden
variable {n m k i j : Nat}

def q (n : Nat) := Golden.A n - 1
def lo (n : Nat) := Golden.B n - 1
abbrev hi := Golden.B
def lock (n : Nat) := q (Golden.B n)
def flat (n : Nat) := Golden.A (Golden.A n)
def core (n : Nat) := Golden.A (Golden.B n)

theorem oneq (n : Nat) : q n + 1 = Golden.A n := Nat.sub_add_cancel (posA _)
theorem onelo (n : Nat) : lo n + 1 = Golden.B n := Nat.sub_add_cancel (Nat.le_of_lt (ltB _))
theorem af (n : Nat) : Golden.A (Golden.A n) = Golden.B n + 1 := AA _
theorem ac (n : Nat) : Golden.A (Golden.B n) = Golden.B n + Golden.A n + 1 := AB _
theorem AQ (n : Nat) : Golden.A (q n) = lo n := by
  change phi (q n+1) = Golden.B n-1
  rw [oneq,← phi_A,Nat.add_sub_cancel]
theorem AL (n : Nat) : Golden.A (lo n) = lock n := by
  change phi (lo n+1) = Golden.A (Golden.B n)-1
  rw [onelo,← phi_B,Nat.add_sub_cancel]

theorem qA (n : Nat) : q (Golden.A n) = Golden.B n := by rw [q,af,Nat.add_sub_cancel]
theorem q_zero : q 0 = 0 := by rw [q,A0]
theorem qlo (n : Nat) : q (lo n) = hi (q n) := by
  rw [← AQ,qA]
theorem qhi (n : Nat) : q (hi n) = lock n := rfl
theorem qlock (n : Nat) : q (lock n) = hi (lo n) := by
  rw [← AL,qA]
theorem qq (n : Nat) : q (q n) + 2 = Golden.B n := by
  have u := oneq (q n)
  rw [AQ] at u
  rw [show 2 = 1+1 from rfl,← Nat.add_assoc,u,onelo]

theorem sides (n : Nat) : phi (flat n) = core n ∧ phi (core n) = flat (lo n) := by
  constructor
  · rw [flat,af,phi_next]; rfl
  · change phi (Golden.A (Golden.B n)) = flat (lo n)
    rw [← Nat.add_sub_cancel (phi _) 1,phi_A]
    change lo (Golden.B n) = Golden.A (Golden.A (lo n))
    rw [← AQ,AL]; rfl

theorem flatHi (n : Nat) : 2 < flat n := by
  have h := ltB n
  rw [flat,af]; omega
theorem coreHi (n : Nat) : 2 < core n := by
  have h := ltB n
  rw [core,ac]; omega

theorem exterior (n : Nat) : f (flat n) = flat n - 1 :=
  simple (flatHi _) (simpleAA n)

theorem onward (n : Nat) : G (flat n) = flat (q n) := by
  rw [G,exterior,flat,af,Nat.add_sub_cancel]
  change phi (Golden.B n) = Golden.A (Golden.A (q n))
  rw [AQ,AL]
  exact (by rw [← AL]; change phi (Golden.B n) = phi (lo n+1); rw [onelo])

theorem f_core (n : Nat) : f (core n) = G (G (f (Golden.A n+1))) := by
  have e := downAB n
  unfold Z at e
  have t := posA n
  have d : 2*core n-phi (core n) = Golden.A n+1 := by unfold core; omega
  rw [nested (coreHi _) (nestAB _),d]; rfl

theorem f_zero : f (core 0) = 0 := by
  have g : G 0 = 0 := by rw [G,stop (by decide),phi_zero]
  rw [f_core,A0,stop (by decide),g,g]

theorem f_hi (n : Nat) : f (core (hi n)) = G (G (core n)) := by
  have e : Golden.A (hi n)+1 = Golden.B (Golden.A n) := (B_A n).symm
  have g : 2 < Golden.B (Golden.A n) := by rw [← e]; exact Nat.lt_trans (coreHi n) (Nat.lt_succ_self _)
  rw [f_core,e,simple g (simpleB _),← e,Nat.add_sub_cancel]; rfl

theorem f_lo (n : Nat) : f (core (lo n)) = G (G (f (core n))) := by
  rw [f_core,AL,lock,oneq]; rfl

theorem f_lock (n : Nat) : f (core (lock n)) = flat (lock (q n)) := by
  have e : Golden.A (lock n) + 1 = Golden.B (Golden.B n) := by rw [lock,AQ,onelo]
  have g : 2 < Golden.B (Golden.B n) := by
    have := ltB n
    change 2 < Golden.A (Golden.B n)+Golden.B n+1; omega
  rw [f_core,e,simple g (simpleB _)]
  change G (G (lo (Golden.B n))) = _
  rw [← AQ]
  change G (G (Golden.A (lock n))) = _
  have s : Golden.A (lock n) = flat (lo n) := by rw [← AL]; rfl
  rw [s,onward,onward,qlo,qhi]

theorem onward_lock (n : Nat) : G (core (lock n)) = core (lock (q n)) := by
  rw [G,f_lock,(sides _).1]

theorem decrement (n : Nat) : f (core (lock n)) + 6 = core (lock n) := by
  rw [f_lock,flat,af,core,ac]
  have t := qq (lo n)
  rw [qlo,qhi] at t
  have g : Golden.A (lock n) = Golden.B (lo n)+1 := by rw [← AL,af]
  have d : Golden.A (lock (q n)) = lo (Golden.B (q n)) := AQ _
  have r : Golden.B (q n) + 1 = lock n := by
    change hi (q n) + 1 = lock n
    rw [← qlo,oneq,AL]
  have z : Golden.A (Golden.B (q n)) + 1 = Golden.B (lo n) := by
    change phi (Golden.B (q n)+1) + 1 = _
    rw [r,← AL]
    exact phi_A _
  have y := onelo (Golden.B (q n))
  change lo (Golden.B (q n)) + 1 = Golden.A (Golden.B (q n)) + Golden.B (q n) + 1 at y
  rw [Golden.B,Golden.B]
  omega

theorem closed (family : Nat → Nat) (p : ∀ i, 2 < family i)
    (e : ∀ i, G (family i) = family (q i)) (n : Nat) : ¬ Hits (family n) := by
  rintro ⟨k,g⟩
  induction k generalizing n with
  | zero =>
    change family n = 0 at g
    have := p n; omega
  | succ k ih => rw [path,e] at g; exact ih _ g

theorem no_flat (n : Nat) : ¬ Hits (flat n) := closed _ flatHi onward n
theorem no_lock (n : Nat) : ¬ Hits (core (lock n)) :=
  closed (fun k => core (lock k)) (fun _ => coreHi _) onward_lock n

theorem q_grow (p : 0 < n) : n < q n := by
  have g : n+1 < Golden.A n := grow (by omega)
  have := oneq n; omega

theorem cases3 (n : Nat) :
    n = 0 ∨ (∃ i, n = lo i) ∨ (∃ i, n = hi i) ∨ ∃ i, n = lock i := by
  by_cases h : n = 0
  · exact .inl h
  rcases partition (show 0 < n by omega) with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rcases partition (Nat.zero_lt_succ t) with ⟨i,g⟩ | ⟨i,g⟩
    · have r : t = q i := Nat.succ.inj (g.trans (oneq i).symm)
      rw [r,AQ]; exact .inr (.inl ⟨i,rfl⟩)
    · have r : t = lo i := Nat.succ.inj (g.trans (onelo i).symm)
      rw [r,AL]; exact .inr (.inr (.inr ⟨i,rfl⟩))
  · exact .inr (.inr (.inl ⟨t,rfl⟩))

theorem lo_more (n : Nat) : n < lo n := by
  have h := onelo n; unfold Golden.B at h
  have := posA n; omega

theorem hi_more (n : Nat) : n < hi n := Nat.lt_trans (lo_more _) (by
  change lo n < Golden.B n; rw [← onelo]; omega)

theorem lock_more (n : Nat) : n < lock n := by
  rw [← AL]
  exact Nat.lt_trans (lo_more _) (A_bounds _).1

theorem orbit_cases (n : Nat) :
    G n = 0 ∨ (∃ k, G n = flat k) ∨ ∃ k, G n = core k := by
  rw [G]
  rcases f_bound n with h | ⟨h,_⟩
  · exact .inl (by rw [h,phi_zero])
  obtain ⟨m,e⟩ : ∃ m, f n = m+1 := ⟨f n-1,by omega⟩
  rcases partition (show 0 < m by omega) with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [e]; exact .inr (.inl ⟨k,rfl⟩)
  · rw [e]; exact .inr (.inr ⟨k,rfl⟩)

theorem zero_G : G 0 = 0 := by rw [G,stop (by decide),phi_zero]

theorem fixed : G 17 = 17 := by
  have h : core (lock 0) = 17 := by
    have u : Golden.B 0 = 2 := by unfold Golden.B; rw [A0]
    have v : lock 0 = 3 := by rw [lock,u,q]; change phi 3-1 = 3; rw [phi_three]
    have g : Golden.A 3 = 6 := phi_eq (by decide) (by decide) (by unfold Fits; decide)
    rw [core,v,ac]; unfold Golden.B; rw [g]
  rw [← h,onward_lock,q_zero]

theorem twice (p : 0 < n) :
    phi (phi n)+1 = phi n+n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [phi_next,phi_A]
    unfold Golden.B; omega

theorem gap {t r : Nat} (_p : 0 < r) (g : r ≤ t) :
    phi r + (t-r) ≤ phi t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : r = t+1
    · subst r; omega
    have := phi_lt (show t < t+1 by omega)
    have := ih (by omega)
    omega

theorem for_three (n : Nat) (p : 0 < f (core n)) :
    0 < f (f (Golden.A n+1)) ∧
    f (f (Golden.A n+1)) < f (Golden.A n+1) ∧ f (Golden.A n+1) < Golden.A n+1 ∧
    f (core n) + 2*((Golden.A n+1) - f (f (Golden.A n+1))) + 1 ≤ core n := by
  let m := Golden.A n+1
  let t := f (f m)
  let r := f (phi t)
  have e : f (core n) = phi r := f_core n
  have a : 0 < r := by
    by_cases h : r = 0
    · rw [e,h,phi_zero] at p; omega
    omega
  have h : r < phi t := by
    rcases f_bound (phi t) with g|g
    · exact (Nat.ne_of_gt a g).elim
    · exact g.2
  have u : 0 < t := by
    by_cases g : t = 0
    · rw [g,phi_zero] at h; omega
    omega
  have v : t < f m := by
    rcases f_bound (f m) with g|g
    · exact (Nat.ne_of_gt u g).elim
    · exact g.2
  have w : f m < m := by
    rcases f_bound m with g|g
    · omega
    · exact g.2
  have z : phi (phi m) = core n := by
    rw [show phi m = flat n from rfl,(sides _).1]
  have i := phi_lt h
  have j := gap u (Nat.le_of_lt (Nat.lt_trans v w))
  have b := twice u
  have c := twice (show 0 < m by omega)
  refine ⟨u,v,w,?_⟩
  change f (core n) + 2*(m-t)+1 ≤ core n
  omega

theorem five (p : 0 < f (core n)) : f (core n) + 5 ≤ core n := by
  obtain ⟨_,a,b,h⟩ := for_three n p
  omega

theorem many (k : Nat) (p : 0 < f (core k))
    (h : (∃ i, k = lo i) ∨ ∃ i, k = hi i) :
    f (core k) + 13 ≤ core k := by
  obtain ⟨u,v,w,c⟩ := for_three k p
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · have a : Golden.A (lo i)+1 = core i := by rw [AL,lock,oneq]; rfl
    rw [a] at u v w c
    have := five (show 0 < f (core i) by omega)
    omega
  · have e : Golden.A (hi i) = core i := rfl
    have t : f (core i+1) = core i := by
      have g : core i+1 = Golden.B (Golden.A i) := (B_A i).symm
      have h := coreHi i
      rw [simple (by omega) (by rw [g]; exact simpleB _),Nat.add_sub_cancel]
    rw [e,t] at u v w c
    have := five u
    omega

/-- After a single step, seeing either small decrement certifies nonreachability. -/
theorem small (p : 0 < f (G n)) (h : G n ≤ f (G n)+12) : ¬ Hits (G n) := by
  rcases orbit_cases n with e|⟨k,e⟩|⟨k,e⟩
  · rw [e,stop (by decide)] at p; exact (Nat.lt_irrefl _ p).elim
  · rw [e]; exact no_flat _
  · rw [e] at p h ⊢
    rcases cases3 k with rfl|a|a|⟨t,rfl⟩
    · rw [f_zero] at p; exact (Nat.lt_irrefl _ p).elim
    · have := many k p (.inl a); exact (Nat.not_lt_of_le h this).elim
    · have := many k p (.inr a); exact (Nat.not_lt_of_le h this).elim
    · exact no_lock _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Rays
