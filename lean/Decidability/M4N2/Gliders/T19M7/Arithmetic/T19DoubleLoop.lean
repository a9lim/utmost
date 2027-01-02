import Decidability.M4N2.Gliders.T19M7.Arithmetic.T19Double

/-!
# Where the arithmetic recursion can call itself

A returning call at n more than doubles n. Thus the entire part of the
graph below the bound 4*n can be evaluated in increasing order of n.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Double

variable {n y x z k : Nat} {b : Option Nat}

abbrev Gives (n y : Nat) := A n (some y)

theorem E.pos (d : E n) : n > 0 := by
  induction d <;> omega

theorem E.inv (d : E (4*n)) : E n := by
  generalize e : 4*n = m at d
  cases d with
  | odd => exfalso; omega
  | @four k h => exact (show k = n by omega) ▸ h

theorem E.full (p : 0 < n) : E n ∨ ∃ k, n = 2*k ∧ E k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n%2=0
    · rcases ih (n/2) (by omega) (by omega) with a | ⟨k,g,d⟩
      · exact .inr ⟨_,by omega,a⟩
      · exact .inl ((show 4*k = n by omega) ▸ d.four)
    · exact .inl ((show 2*(n/2)+1 = n by omega) ▸ E.odd _)

theorem E.split (d : E n) : (∃ i, n = 2*i+1) ∨ ∃ i, n = 4*i ∧ E i := by
  cases d with
  | odd i => exact .inl ⟨_,rfl⟩
  | four h => exact .inr ⟨_,rfl,h⟩

theorem casesG (p : Gives n y) :
    (∃ i z, n = 2*i+1 ∧ Gives (i+1) z ∧ y = 2*z) ∨
    (∃ i, n = 2*i ∧ E i ∧ y = 4*i+1) ∨
    (∃ i m z, n = 4*i ∧ E i ∧ Gives i m ∧ Gives m z ∧ y = 2*z) := by
  unfold Gives at p
  generalize t : some y = u at p
  cases p with
  | one | wall | stop => contradiction
  | base h =>
    cases t
    exact .inr (.inl ⟨_,rfl,h,rfl⟩)
  | @half i u a =>
    cases u with
    | none => contradiction
    | some z =>
      cases t
      exact .inl ⟨_,_,rfl,a,rfl⟩
  | @pair i x u d a g =>
    cases u with
    | none => contradiction
    | some z =>
      cases t
      exact .inr (.inr ⟨_,_,_,rfl,d,a,g,rfl⟩)

theorem grows (p : Gives n y) : 2*n < y := by
  unfold Gives at p
  generalize t : some y = u at p
  induction p generalizing y with
  | one | wall | stop => contradiction
  | base => cases t; omega
  | @half i u a ih =>
    cases u with
    | none => contradiction
    | some z =>
      cases t
      have := ih rfl
      unfold twice; omega
  | @pair i x u d a g ih ig =>
    cases u with
    | none => contradiction
    | some z =>
      cases t
      have := ih rfl
      have := ig rfl
      unfold twice; omega

theorem half_iff : Gives (2*n+1) y ↔ ∃ z, Gives (n+1) z ∧ y = 2*z := by
  constructor
  · intro a
    rcases casesG a with ⟨i,z,e,d,rfl⟩ | ⟨i,e,d,rfl⟩ | ⟨i,m,z,e,d,h,g,rfl⟩
    · exact ⟨_,(show i = n by omega) ▸ d,rfl⟩
    · exfalso; omega
    · exfalso; omega
  · rintro ⟨z,a,rfl⟩; exact A.half a

theorem base_iff (d : E n) : Gives (2*n) y ↔ y = 4*n+1 := by
  constructor
  · intro a
    rcases casesG a with ⟨i,z,e,h,rfl⟩ | ⟨i,e,h,rfl⟩ | ⟨i,m,z,e,h,g,q,rfl⟩
    · omega
    · omega
    · exact (h.noDouble ((show n = 2*i by omega) ▸ d)).elim
  · rintro rfl; exact A.base d

theorem pair_iff (d : E n) :
    Gives (4*n) y ↔ ∃ m z, Gives n m ∧ Gives m z ∧ y = 2*z := by
  constructor
  · intro a
    rcases casesG a with ⟨i,z,e,h,rfl⟩ | ⟨i,e,h,rfl⟩ | ⟨i,m,z,e,h,g,q,rfl⟩
    · exfalso; omega
    · exact (d.noDouble ((show i = 2*n by omega) ▸ h)).elim
    · exact ⟨_,_,(show i = n by omega) ▸ g,q,rfl⟩
  · rintro ⟨m,z,a,g,rfl⟩; exact A.pair d a g

def Image (x : Nat) := ∃ i, Gives i x

theorem strip (a : Image (2*x)) : Image x := by
  obtain ⟨i,d⟩ := a
  rcases casesG d with ⟨k,z,e,h,t⟩ | ⟨k,e,h,t⟩ | ⟨k,m,z,e,h,g,q,t⟩
  · exact ⟨_,(show z = x by omega) ▸ h⟩
  · exfalso; omega
  · exact ⟨_,(show z = x by omega) ▸ q⟩

theorem odd_answer (a : Gives n (2*x+1)) : n = x ∧ ∃ i, x = 2*i ∧ E i := by
  rcases casesG a with ⟨k,z,e,h,t⟩ | ⟨k,e,h,t⟩ | ⟨k,m,z,e,h,g,q,t⟩
  · exfalso; omega
  · exact ⟨by omega,k,by omega,h⟩
  · exfalso; omega

theorem oddImage (a : Image (2*x+1)) : ∃ i, x = 2*i ∧ E i := by
  obtain ⟨_,d⟩ := a
  exact (odd_answer d).2

theorem oddLoop (a : Gives (2*n+1) (4*(2*n+1))) : n = 2 := by
  obtain ⟨y,d,t⟩ := half_iff.mp a
  rw [show y = 2*(2*n+1) by omega] at d
  obtain ⟨i,rfl,e⟩ := oddImage (strip ⟨_,d⟩)
  obtain ⟨z,h,t⟩ := half_iff.mp d
  rw [show z = 2*(2*i)+1 by omega] at h
  have v := (odd_answer h).1
  omega

theorem five : Gives 5 20 :=
  A.half (n := 2) (A.half (n := 1) (A.base (.odd 0)))

theorem direct (a : Gives n (4*n)) :
    n = 5 ∨ ∃ k, n = 4*k ∧ E k ∧ Image k := by
  have d : Image n := strip (strip (x := 2*n)
    ⟨_,(show 4*n = 2*(2*n) by omega) ▸ a⟩)
  rcases casesG a with ⟨i,z,e,_,_⟩ | ⟨i,e,d',t⟩ | ⟨i,m,z,e,h,g,q,t⟩
  · subst n
    have := oddLoop a
    exact .inl (by omega)
  · exfalso; omega
  · exact .inr ⟨_,e,h,strip (strip (x := 2*i) ((show n = 2*(2*i) by omega) ▸ d))⟩

theorem large (a : Gives n x) (g : Gives x z) (h : 2*z ≤ 4*(4*n)) :
    x < 4*n ∧ z < 4*x := by
  have := grows a
  have := grows g
  constructor <;> omega

def evenTwos (n : Nat) : Bool :=
  if n = 0 then false else
  if n%2 = 1 then true else !(evenTwos (n/2))
termination_by n
decreasing_by omega

theorem etDouble (p : 0 < n) :
    evenTwos (2*n) = !(evenTwos n) := by
  rw [evenTwos,if_neg (by omega),if_neg (by omega),show 2*n/2=n by omega]

theorem et (d : E n) : evenTwos n = true := by
  induction d with
  | odd k => rw [evenTwos,if_neg (by omega),if_pos (by omega)]
  | @four n d ih =>
    rw [show 4*n=2*(2*n) by omega,etDouble (by have := d.pos; omega),etDouble d.pos,ih]
    rfl

def cap (n y : Nat) := if y ≤ 4*n then y else 0

def tab (n : Nat) : Nat :=
  if n ≤ 1 then 0 else
  if n%2 = 1 then cap n (2 * tab (n/2+1)) else
  if evenTwos n then
    let x := tab (n/4)
    if 0 < x ∧ x < n then cap n (2 * tab x) else 0
  else 2*n+1
termination_by n
decreasing_by all_goals omega

theorem cap_pos (p : y > 0) : cap n z = y ↔ z = y ∧ y ≤ 4*n := by
  unfold cap
  split
  · constructor
    · rintro rfl; exact ⟨rfl,by omega⟩
    · exact And.left
  · constructor
    · intro; exfalso; omega
    · rintro ⟨rfl,_⟩; omega

theorem tab_odd (p : 0 < n) : tab (2*n+1) = cap (2*n+1) (2*tab (n+1)) := by
  rw [tab,if_neg (by omega),if_pos (by omega),show (2*n+1)/2=n by omega]

theorem tab_base (d : E n) : tab (2*n) = 4*n+1 := by
  have p := d.pos
  rw [tab,if_neg (by omega),if_neg (by omega),etDouble p,et d,if_neg (by decide)]
  omega

theorem tab_four (d : E n) :
    tab (4*n) =
      if 0 < tab n ∧ tab n < 4*n then cap (4*n) (2*tab (tab n)) else 0 := by
  have p := d.pos
  rw [tab,if_neg (by omega),if_neg (by omega),if_pos (et d.four),show 4*n/4=n by omega]

theorem tab_gives (p : 0 < n) (t : 0 < tab n) :
    Gives n (tab n) ∧ tab n ≤ 4*n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases E.full p with d | ⟨m,rfl,d⟩
    · rcases d.split with ⟨i,rfl⟩ | ⟨i,rfl,e⟩
      · cases i with
        | zero => rw [show 2*0+1=1 by rfl,tab,if_pos (by decide)] at t; contradiction
        | succ i =>
          obtain ⟨g,b⟩ := (cap_pos t).mp (tab_odd (n := i+1) (by omega)).symm
          have a := (ih (i+1+1) (by omega) (by omega) (by omega)).1
          exact ⟨half_iff.mpr ⟨_,a,g.symm⟩,b⟩
      · have d := tab_four e
        split at d
        · rename_i h
          obtain ⟨g,b⟩ := (cap_pos t).mp d.symm
          have a := (ih i (by omega) (by omega) h.1).1
          have f := (ih (tab i) h.2 h.1 (by omega)).1
          exact ⟨(pair_iff e).mpr ⟨_,_,a,f,g.symm⟩,b⟩
        · exfalso; omega
    · rw [tab_base d]
      exact ⟨A.base d,by omega⟩

theorem gives_tab (a : Gives n y) (b : y ≤ 4*n) : tab n = y := by
  induction n using Nat.strongRecOn generalizing y with
  | _ n ih =>
    rcases casesG a with ⟨i,z,rfl,h,rfl⟩ | ⟨i,rfl,d,rfl⟩ | ⟨i,m,z,rfl,d,h,g,rfl⟩
    · have p := grows h
      by_cases e : i = 0
      · omega
      rw [tab_odd (by omega),ih _ (by omega) h (by omega),cap,if_pos b]
    · exact tab_base d
    · have j := d.pos
      have t := grows h
      have f := large h g b
      rw [tab_four d,ih i (by omega) h (Nat.le_of_lt f.1),if_pos ⟨by omega,f.1⟩,
        ih m f.1 g (Nat.le_of_lt f.2),cap,if_pos b]

theorem exact_tab (p : 0 < n) (q : 0 < y) : tab n = y ↔ Gives n y ∧ y ≤ 4*n := by
  constructor
  · rintro rfl; exact tab_gives p q
  · exact fun h => gives_tab h.1 h.2

theorem equality (p : 0 < n) : tab n = 4*n ↔ Gives n (4*n) := by
  rw [exact_tab p (by omega)]
  simp

end Decidability.M4N2.Gliders.Scan.T19.Power.Double
