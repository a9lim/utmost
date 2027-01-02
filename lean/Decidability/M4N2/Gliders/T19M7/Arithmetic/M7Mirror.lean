import Decidability.M4N2.Gliders.T19M7.Arithmetic.M7Double

/-!
# Reflection between the two binary tape boundaries

A successful A call below twice a power of two is exactly a positive
B call reflected in that power. The correspondence can be iterated,
using only a bound on the final A result.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Double.Seven

variable {n m k i j x y z u v : Nat}

theorem reflected (s : n+m=2^k) (p : 0 < m) (d : E n) : E m := by
  induction d generalizing m k with
  | odd i =>
    cases k with
    | zero => rw [Nat.pow_zero] at s; exfalso; omega
    | succ k =>
      rw [Nat.pow_succ] at s
      exact (show 2*(m/2)+1=m by omega) ▸ E.odd _
  | @four i e ih =>
    have := e.pos
    match k with
    | 0 => rw [Nat.pow_zero] at s; exfalso; omega
    | 1 => rw [Nat.pow_one] at s; exfalso; omega
    | k+2 =>
      rw [Nat.pow_succ,Nat.pow_succ] at s
      have g := ih (m := m/4) (k := k) (by omega) (by omega)
      exact (show 4*(m/4)=m by omega) ▸ g.four

def Mirror (n m h : Nat) :=
  (∀ y, Gives n y → y < 2*h → B m + y = 2*h) ∧
  (0 < B m → Gives n (2*h-B m))

theorem mirrorHalf (a : Mirror (i+1) j k) : Mirror (2*i+1) (2*j+1) (k*2) := by
  unfold Mirror
  rw [odd]
  constructor
  · intro y g t
    obtain ⟨z,h,rfl⟩ := half_iff.mp g
    have := a.1 _ h (by omega)
    omega
  · intro p
    exact half_iff.mpr ⟨_,a.2 (by omega),by omega⟩

theorem mirrorBase (e : E i) (d : E j) (s : i+j=k) :
    Mirror (2*i) (2*j) (k*2) := by
  have := d.pos
  unfold Mirror
  rw [base d]
  constructor
  · intro y g _
    have := (base_iff e).mp g
    omega
  · intro _
    exact (base_iff e).mpr (by omega)

theorem mirrorFour (e : E i) (d : E j) (s : i+j=k) (a : Mirror i j k)
    (b : ∀ x y, x+y=k*2 → 0<x → Mirror x y (k*2)) :
    Mirror (4*i) (4*j) (k*2*2) := by
  unfold Mirror
  rw [nested d]
  constructor
  · intro y g t
    obtain ⟨m,z,h,f,rfl⟩ := (pair_iff e).mp g
    have := grows h
    have := grows f
    have l := a.1 _ h (by omega)
    have r := (b m (B j) (by omega) (by omega)).1 _ f (by omega)
    omega
  · intro p
    have h : 0 < B j := by
      by_cases q : B j = 0
      · rw [q,zero] at p; omega
      · omega
    have t := a.2 h
    have := grows t
    have u := bound d.pos
    have c := b (2*k-B j) (B j) (by omega) (by omega)
    exact (pair_iff e).mpr ⟨_,_,t,c.2 (by omega),by omega⟩

theorem mirror (s : n+m=2^k) (p : 0 < n) : Mirror n m (2^k) := by
  induction k using Nat.strongRecOn generalizing n m with
  | _ k ih =>
    by_cases g : m = 0
    · subst m
      constructor
      · intro y a t; have := grows a; omega
      · rw [zero]; intro; contradiction
    cases k with
    | zero => rw [Nat.pow_zero] at s; exfalso; omega
    | succ k =>
      rw [Nat.pow_succ] at s ⊢
      rcases E.full p with a | ⟨i,rfl,e⟩
      · rcases a.split with ⟨i,rfl⟩ | ⟨i,rfl,e⟩
        · have q : i+1 + m/2=2^k := by omega
          have u := ih k (by omega) q (by omega)
          conv => arg 2; rw [show m = 2*(m/2)+1 by omega]
          exact mirrorHalf u
        · cases k with
          | zero => rw [Nat.pow_zero] at s; exfalso; omega
          | succ l =>
            rw [Nat.pow_succ] at s ⊢
            have d : i+m/4=2^l := by omega
            have f := reflected d (by omega) e
            conv => arg 2; rw [show m = 4*(m/4) by omega]
            refine mirrorFour e f d (ih _ (by omega) d e.pos) ?_
            intro x y g p
            rw [← Nat.pow_succ] at g ⊢
            exact ih _ (by omega) g p
      · have d : i+m/2=2^k := by omega
        have f := reflected d (by omega) e
        conv => arg 2; rw [show m = 2*(m/2) by omega]
        exact mirrorBase e f d

theorem exact (s : n+m=2^k) (p : 0 < n) :
    0 < B m ↔ ∃ y, Gives n y ∧ y < 2^(k+1) := by
  rw [Nat.pow_succ]
  constructor
  · intro a
    exact ⟨_,(mirror s p).2 a,by have := Nat.two_pow_pos k; omega⟩
  · rintro ⟨y,a,h⟩
    have := (mirror s p).1 _ a (by omega)
    omega

inductive IterA : Nat → Nat → Nat → Prop where
  | start (x : Nat) : IterA 0 x x
  | next {i n x y : Nat} : Gives n x → IterA i x y → IterA (i+1) n y

theorem IterA.grows (a : IterA i n x) : 2^i*n ≤ x := by
  induction a with
  | start => simp
  | @next i n x y g _ ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (Double.grows g))) ih

theorem IterA.positive (a : IterA i n x) (h : 0 < n) : 0 < x :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) h) a.grows

theorem reflectSteps (s : n+m=2^k) (p : 0 < n) (a : IterA i n y)
    (t : y < 2^(k+i)) : nth i m + y = 2^(k+i) := by
  induction a generalizing m k with
  | start => rw [nth,Nat.add_zero, Nat.add_comm m]; exact s
  | @next i n x y g f ih =>
    rw [show k+(i+1)=1+k+i by omega] at t ⊢
    have e : x < 2^(1+k) := by
      by_cases h : x < 2^(1+k)
      · exact h
      · have d : 2^(1+k+i) ≤ y := by
          rw [Nat.add_comm,Nat.pow_add]
          exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt h)) f.grows
        omega
    rw [Nat.pow_add,Nat.pow_one] at e
    have u := (mirror s p).1 _ g e
    rw [nth]
    exact ih (by rw [Nat.pow_add,Nat.pow_one]; omega) (by have := Double.grows g; omega) t

theorem unreflectSteps (s : n+m=2^k) (p : 0 < n) (h : 0 < nth i m) :
    ∃ y, IterA i n y ∧ y < 2^(k+i) := by
  induction i generalizing n m k with
  | zero =>
    rw [nth] at h
    exact ⟨_,.start n,by rw [Nat.add_zero]; omega⟩
  | succ i ih =>
    rw [nth] at h
    have a : 0 < B m := by
      by_cases e : B m = 0
      · rw [e,zero_nth] at h; contradiction
      · omega
    obtain ⟨x,g,d⟩ := (exact s p).mp a
    rw [Nat.pow_succ] at d
    have u := (mirror s p).1 _ g (by omega)
    have z : x + B m = 2^(k+1) := by rw [Nat.pow_succ]; omega
    obtain ⟨y,f,t⟩ := ih z (by have := Double.grows g; omega) h
    exact ⟨y,.next g f,by rw [show k+(i+1) = k+1+i by omega]; exact t⟩

theorem threshold (s : n+m=2^k) (p : 0 < n) (i : Nat) :
    0 < nth i m ↔ ∃ y, IterA i n y ∧ y < 2^(k+i) := by
  constructor
  · exact unreflectSteps s p
  · rintro ⟨y,a,t⟩
    have := reflectSteps s p a t
    omega

theorem oddMirror (s : n+m=2^k) (p : 0 < n) (h : 0 < k) :
    Hits m ↔ ∃ i y, IterA i n y ∧ y % 2 = 1 ∧ y < 2^(k+i) := by
  have two : ∀ i, ∃ t, 2^(k+i) = t*2 := by
    intro i
    exact ⟨2^(k+i-1),by rw [← Nat.pow_succ,show (k+i-1).succ = k+i by omega]⟩
  constructor
  · rintro ⟨i,d⟩
    obtain ⟨y,a,t⟩ := unreflectSteps (i := i) s p (by omega)
    have := reflectSteps s p a t
    obtain ⟨z,e⟩ := two i
    exact ⟨i,y,a,by omega,t⟩
  · rintro ⟨i,y,a,d,t⟩
    have := reflectSteps s p a t
    obtain ⟨z,e⟩ := two i
    exact ⟨i,by omega⟩

theorem constant (n m : Nat) (k) (s : n+m=2^k) (p : 0 < n)
    (fixed : B m = m) (q : 0 < m) (i) :
    IterA i n (2^(k+i)-m) := by
  have move : ∀ i, nth i m = m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [nth,fixed,ih]
  obtain ⟨y,a,t⟩ := unreflectSteps (i := i) s p (by rw [move]; exact q)
  have := reflectSteps s p a t
  rw [move] at this
  rw [show 2^(k+i)-m=y by omega]
  exact a

theorem power_bound (m) : m < 2^(m+1) := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem uniqueA (a : Gives n x) (b : Gives n y) : x = y := by
  have p : 0 < n := by
    rcases casesG a with ⟨_,_,e,_,_⟩ | ⟨_,e,d,_⟩ | ⟨_,_,_,e,d,_,_,_⟩
    · omega
    · have := d.pos; omega
    · have := d.pos; omega
  have q := power_bound (x+y+n)
  have l := mirror (n := n) (m := 2^(x+y+n+1)-n) (k := x+y+n+1) (by omega) p
  have := l.1 _ a (by omega)
  have := l.1 _ b (by omega)
  omega

theorem sum (w) : c w + mask w = 2^w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have := pos w
    rcases bit a with rfl | rfl
    · rw [co,mo,start,List.length_cons,Nat.pow_succ]; omega
    · rw [ci,mi,start,List.length_cons,Nat.pow_succ]; omega

theorem same_input (w) : 2*c w + start w = 2^(w.length+1) := by
  have := sum w; rw [start,Nat.pow_succ]; omega

theorem viaA (w) : Sister.Accepts w ↔
    ∃ i y, IterA i (2*c w) y ∧ y % 2 = 1 ∧ y < 2^(w.length+1+i) :=
  (iff_hits w).trans (oddMirror (same_input w) (by have := pos w; omega) (by omega))

theorem below (w) (i) : 0 < nth i (start w) ↔
    ∃ y, IterA i (2*c w) y ∧ y < 2^(w.length+1+i) :=
  threshold (same_input w) (by have := pos w; omega) _

theorem ones (l) (x) : value (CDScan.ones l x)+1 = 2^l*(value x+1) := by
  induction l with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; rfl
  | succ l ih =>
    change value (I :: CDScan.ones l x)+1 = _
    rw [lowI,Nat.pow_succ,Nat.mul_right_comm,← ih]; omega

theorem keyValue (j x) :
    value (M7.key j x) + 1092 = 2^(12+2*j)*(3+4*value x) := by
  have a := ones (2*j+1) (O :: I :: x)
  rw [lowO,lowI,Nat.pow_succ,
    show 2*(2*value x+1)+1=3+4*value x by omega,
    Nat.mul_right_comm] at a
  change value (O :: O :: I :: I :: I :: I :: O :: I :: I :: I :: O ::
    CDScan.ones (2*j+1) (O :: I :: x)) + 1092 = _
  rw [Nat.pow_add,Nat.mul_assoc]
  simp only [lowO,lowI,show 2^12=(4096 : Nat) by decide]
  omega

def root (j : Nat) := value (M7.key j [])
def stride (j : Nat) := 2^(14+2*j)

theorem root_eq (j) : root j + 1092 = 3*2^(12+2*j) := by
  rw [root,keyValue,lowNil,Nat.mul_comm]

theorem root_pos (j) : 0 < root j := (read (M7.returns j [])).1.pos

theorem root_small (j) : root j < stride j := by
  have a := root_eq j
  rw [stride,show 14+2*j=12+2*j+2 by omega,Nat.pow_add]
  omega

theorem key (j x) : value (M7.key j x) = root j + stride j*value x := by
  have a := keyValue j x
  have p := root_eq j
  rw [Nat.mul_add,← Nat.mul_assoc (2^(12+2*j)) 4 (value x),
    Nat.mul_comm (2^(12+2*j)) 3] at a
  rw [stride,show 14+2*j=12+2*j+2 by omega,Nat.pow_add,show 2^2=4 by decide]
  omega

theorem drift (j k) :
    B (root j + stride j*k) = root j + stride j*(2*k) := by
  have h := (read (M7.returns j (bits k k))).2.2
  rw [key,key,lowO,digits (Nat.le_refl k)] at h
  exact h.symm

theorem fixed (j) : B (root j) = root j := by simpa using drift j 0

theorem ray (j k i) :
    nth i (root j + stride j*k) = root j + stride j*(2^i*k) := by
  induction i generalizing k with
  | zero => simp [nth]
  | succ i ih => rw [nth,drift,ih,Nat.pow_succ,Nat.mul_assoc]

theorem perturbed (j i) :
    IterA i (stride j-root j) (2^(14+2*j+i)-root j) := by
  have p := root_small j
  apply constant _ _ _ _ (by omega) (fixed j) (root_pos j)
  unfold stride at *
  omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Double.Seven
