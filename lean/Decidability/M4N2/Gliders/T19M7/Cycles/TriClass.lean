import Decidability.M4N2.Gliders.T19M7.Cycles.TriLimit

/-!
# Direct M7 self-calls with few ones before the first two
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Short

open W Result Joint Suffix Tiles.Golden.TriPos Block

variable {x a b y z : W} {v u : Tri.Result} {m n j k : Nat}

theorem push_not_zero (x y : W) : push x ≠ o y := by
  cases x <;> intro g <;> contradiction

theorem push_twice (p : push (push x) = i (o y)) : x = i y := by
  generalize h : push x = z at p
  cases z with
  | e => cases p
  | o z => exact (push_not_zero _ _ h).elim
  | i => contradiction
  | t z =>
    cases p
    cases x <;> first | contradiction | cases h; rfl

theorem push_eq (h : push (push x) = t x) : x = e := by
  cases x with
  | e => rfl
  | i => contradiction
  | o x =>
    change t (push x) = t (o x) at h
    exact (push_not_zero _ _ (W.t.inj h)).elim
  | t x => change t (o x) = t (t x) at h; cases h

theorem fromOne (g : PCall (i x) (nextW (i y))) : ∃ z, PCall x (exit z) ∧ push z = y := by
  generalize h : nextW (i y) = v at g
  cases g with
  | oneExit p => cases h; exact ⟨_,p,rfl⟩
  | @oneMore _ _ a _ _ => cases a <;> cases h
  | oneEnd => contradiction

abbrev Direct (x : W) := PCall x (nextW (i x))

theorem strip0 : Direct (o x) ↔ Direct x := by
  constructor
  · intro p
    unfold Direct at p
    generalize h : nextW (i (o x)) = v at p
    cases p with
    | zeroMore p =>
      have := push_twice (Result.nextW.inj h.symm)
      rw [this] at p
      exact p
    | zeroExit _ r =>
      subst v
      obtain ⟨_,_,f⟩ := fromOne r
      exact (push_not_zero _ _ f).elim
    | zeroEnd => contradiction
  · intro p; exact .zeroMore p

theorem stripZeros (n : Nat) : Direct (zeros n x) ↔ Direct x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros,strip0,ih]

theorem avoidThree (a b c d : Nat) (x : W) :
    ¬Direct (zeros a (i (zeros b (i (zeros c (i (zeros d (t x)))))))) := by
  rw [stripZeros]
  intro p
  obtain ⟨z,f,_⟩ := fromOne p
  cases f.unique (double _ _ _ _ _)

theorem qshape (h : push (push x) = i y) : ∃ z, y=o z := by
  cases x with
  | e => cases h
  | o => cases h
  | t => cases h
  | i => cases h; exact ⟨_,rfl⟩

theorem solveLast (h : push (push (ones n (push (push x)))) = i (zeros n (t x))) :
    n = 1 ∧ x=e := by
  cases n with
  | zero =>
    obtain ⟨z,g⟩ := qshape h
    cases g
  | succ n =>
    rw [zeros] at h
    have d := push_twice h
    rw [ones] at d
    have j := W.i.inj d
    cases n with
    | zero => exact ⟨rfl,push_eq j⟩
    | succ => cases j

theorem solveGap
    (h : o (asc (i e) (2*m) (ones n (push (push x)))) = zeros m (i (zeros n (t x)))) :
    m = 1 ∧ n = 1 ∧ x=e := by
  cases m with
  | zero => cases h
  | succ m =>
    rw [zeros] at h
    have a := W.o.inj h
    cases m with
    | zero => exact ⟨rfl,solveLast a⟩
    | succ m =>
      rw [Nat.mul_succ,asc,asc,zeros] at a
      exact False.elim (push_not_zero _ _ a)

theorem atTwo (a b c : Nat) (x : W) :
    Direct (zeros a (i (zeros b (i (zeros c (t x)))))) ↔
      b=1 ∧ c=1 ∧ x=e := by
  rw [stripZeros]
  constructor
  · intro p
    have g := p.unique (double _ x 0 b c)
    exact solveGap (W.i.inj (W.i.inj (Result.nextW.inj g.symm)))
  · rintro ⟨rfl,rfl,rfl⟩
    exact child _ _ 0

theorem directShape (p : Direct x) :
    ∃ y k, H x (nextW y) ∧ width x+1=width y+k ∧ i x=cat y (Short.pad k) := by
  have g := (self x).mp p
  unfold limited at g
  cases h : play x with
  | hit => rw [h] at g; cases g
  | exit => rw [h] at g; cases g
  | nextW y =>
    rw [h] at g
    have d : H x (nextW y) := h ▸ correct x
    have l := d.fits
    change width y ≤ width x+1 at l
    exact ⟨_,width x+1-width y,d,by omega,Result.nextW.inj g.symm⟩

/-- Only appending the carry at an all-zero word can exceed unit growth. -/
theorem extra (d : width x+1 < width (push x)) : ∃ n, x=zeros n e := by
  induction x with
  | e => exact ⟨0,rfl⟩
  | o x ih =>
    change width x+2+1 < width (push x)+2 at d
    obtain ⟨n,rfl⟩ := ih (by omega)
    exact ⟨n+1,rfl⟩
  | i | t => simp only [push,jump,width] at d; exfalso; omega

theorem upper (k : Nat) (x : W) (p : ∀ n, x ≠ zeros n e) :
    width (asc (i e) k x) ≤ width x + k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [show k+1=1+k by omega,asc_add]
    have t : width (push x) ≤ width x+1 := by
      by_cases d : width x+1 < width (push x)
      · obtain ⟨j,f⟩ := extra d
        exact (p _ f).elim
      · omega
    have r : ∀ n, push x ≠ zeros n e := by
      intro n
      cases n with
      | zero => cases x <;> intro e' <;> contradiction
      | succ => exact push_not_zero _ _
    have a := ih (push x) r
    change width (asc _ k (push x)) ≤ _
    omega

def endsI : W → Bool
  | e => false
  | o x | t x => endsI x
  | i e => true
  | i x => endsI x

theorem right (x : W) (p : y ≠ e) : endsI (cat x y)=endsI y := by
  induction x with
  | e => rfl
  | o _ ih | t _ ih => exact ih
  | i x ih =>
    have t : cat x y ≠ e := by cases x <;> simp [cat,p]
    rw [cat]
    cases h : cat x y <;> first | contradiction | rw [h] at ih; exact ih

theorem endsZero (n : Nat) : endsI (zeros n e)=false := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem endsOne (n : Nat) : endsI (ones n (i e))=true := by
  cases n with
  | zero => rfl
  | succ n =>
    have z : ones (n+1) (i e) = cat (ones (n+1) e) (i e) := by
      induction n <;> simp_all [ones,cat]
    rw [z,right _ (by simp)]
    rfl

theorem carryEnd (n k : Nat) :
    endsI (asc (i e) (k+1) (zeros (n+1) e))=true := by
  rw [show k+1=1+k by omega,asc_add]
  change endsI (asc _ k (push _))=_
  rw [push,asc,early]
  change endsI (asc _ k (i (ones n (i e))))=_
  have p : ones n (i e) ≠ e := by cases n <;> simp [ones]
  have z : ∀ j, zeros j (ones n (i e)) ≠ e ∧ endsI (zeros j (ones n (i e)))=true := by
    intro j
    induction j with
    | zero => exact ⟨p,endsOne n⟩
    | succ j ih => exact ⟨by simp [zeros],ih.2⟩
  rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [even_on_i]
    obtain ⟨d,r⟩ := z j
    cases t : zeros j (ones n (i e)) <;> first | contradiction | rw [t] at r; exact r
  · rw [asc,even_on_i]
    exact (z j).2

theorem pick (y : W) : (∃ n, y = zeros n e) ∨ ∀ n, y ≠ zeros n e := by
  induction y with
  | e => exact .inl ⟨0,rfl⟩
  | o y ih =>
    rcases ih with ⟨n,rfl⟩|r
    · exact .inl ⟨n+1,rfl⟩
    · right; intro n h
      cases n with
      | zero => contradiction
      | succ n => exact r n (W.o.inj h)
  | i | t => right; intro n; cases n <;> simp [zeros]

theorem mismatch (g : cat x y = cat a (asc (i e) k y))
    (d : width x = width a+k+1) : y=e := by
  have b := congrArg width g
  rw [width_cat,width_cat] at b
  rcases pick y with r | r
  · obtain ⟨n,rfl⟩ := r
    cases n with
    | zero => rfl
    | succ n =>
      cases k with
      | zero => rw [asc] at b; exfalso; omega
      | succ k =>
        have t := congrArg endsI g
        rw [right _ (by simp [zeros]),endsZero] at t
        have h := carryEnd n k
        have e' : asc (i e) (k+1) (zeros (n+1) e) ≠ e := by
          intro h'; rw [h'] at h; contradiction
        rw [right _ e',h] at t; contradiction
  · have := upper k y r
    exfalso; omega

theorem min_eq (p : Direct (cat x y)) (q : H x (nextW a)) : y=e := by
  obtain ⟨k,d,f⟩ := extend q (by simp)
  have g : cat (i x) y = cat a (asc (i e) k y) := Result.nextW.inj (p.unique (f _ _))
  rw [score] at d
  exact mismatch g (by rw [width]; omega)

theorem proper (p : Direct (cat x y)) (d : y≠e) : H x hit := by
  obtain ⟨v,q⟩ := solve x
  cases v with
  | hit => exact q
  | nextW _ => exact (d (min_eq p q)).elim
  | exit _ =>
    obtain ⟨_,_,f⟩ := extend q (by simp)
    cases p.unique (f _ _)

def beforeT : W → Nat
 | e | t _ => 0
 | o x => beforeT x
 | i x => beforeT x+1

def known (a : Nat) : W := zeros a (i (o (i (o (t e)))))

theorem splitZeros (x : W) :
    (∃ n, x=zeros n e) ∨ (∃ n u, x=zeros n (t u)) ∨ (∃ n u, x=zeros n (i u)) := by
  induction x with
  | e => exact .inl ⟨0,rfl⟩
  | t => exact .inr (.inl ⟨0,_,rfl⟩)
  | i => exact .inr (.inr ⟨0,_,rfl⟩)
  | o _ ih =>
    rcases ih with ⟨n,rfl⟩|⟨n,u,rfl⟩|⟨n,u,rfl⟩
    · exact .inl ⟨n+1,rfl⟩
    · exact .inr (.inl ⟨n+1,u,rfl⟩)
    · exact .inr (.inr ⟨n+1,u,rfl⟩)

theorem beforeZeros (a : Nat) (x) : beforeT (zeros a x) = beforeT x := by
  induction a <;> simp only [zeros,beforeT, *]

theorem hitZeros (a : Nat) (g : PCall x hit) : PCall (zeros a x) hit := by
  induction a with
  | zero => exact g
  | succ a ih => exact .zeroEnd ih

theorem few (d : beforeT x ≤ 3) : Direct x ↔ ∃ a, x = known a := by
  constructor
  · intro p
    rcases splitZeros x with ⟨a,rfl⟩|⟨a,u,rfl⟩|⟨a,u,rfl⟩
    · cases p.unique (hitZeros _ .endWord)
    · cases p.unique (Block.none _ _ _)
    · rcases splitZeros u with ⟨b,rfl⟩|⟨b,v,rfl⟩|⟨b,v,rfl⟩
      · cases p.unique (hitZeros _ (.oneEnd (hitZeros _ .endWord)))
      · cases p.unique (Block.single _ _ _ _)
      · rcases splitZeros v with ⟨c,rfl⟩|⟨c,w,rfl⟩|⟨c,w,rfl⟩
        · cases p.unique (hitZeros _ (.oneEnd (hitZeros _ (.oneEnd (hitZeros _ .endWord)))))
        · obtain ⟨rfl,rfl,rfl⟩ := (atTwo _ _ _ _).mp p
          exact ⟨a,rfl⟩
        · rcases splitZeros w with ⟨m,rfl⟩|⟨m,z,rfl⟩|⟨m,z,rfl⟩
          · cases p.unique (hitZeros _ (.oneEnd (hitZeros _
              (.oneEnd (hitZeros _ (.oneEnd (hitZeros _ .endWord)))))))
          · exact (avoidThree _ _ _ _ _ p).elim
          · simp only [beforeZeros,beforeT] at d; exfalso; omega
  · rintro ⟨a,rfl⟩
    exact child _ _ _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Short
