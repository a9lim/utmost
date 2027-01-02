import Decidability.M4N2.Gliders.Scan.T19Tests

/-!
# Moving a long gap through the T19 scan

A finite parameter records the distance between the two ends of the gap.
The word after both marked gaps is arbitrary.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.LongGap

open Utmost

variable {a : Out} {k n : Nat} {t v w x : Word}

theorem nil_ne_gap (k n : Nat) (t : Word) : put O k [] ≠ gap n t := by
  induction k generalizing n with
  | zero => cases n <;> simp [gap, put]
  | succ k ih =>
    cases n with
    | zero => simp [gap, put, O, I]
    | succ n => intro e; exact ih n (List.cons.inj e).2

theorem inv (h : Run (chunk k t) a) :
    (k = 0 ∧ t = chunk 2 [] ∧ a = .done) ∨
    (Run t .done ∧ a = .done) ∨
    (∃ x, Run t (.d x) ∧ a = turn .t19 k x) ∨
    (∃ x b, Run t (.a x) ∧ Run x b ∧ a = cross .t19 k b) := by
  generalize e : chunk k t = w at h
  cases h with
  | wall =>
    obtain ⟨eq, rfl⟩ := zeros_eq (x := t) (y := chunk 2 []) (i := k) (j := 0)
      (List.cons.inj e).2
    exact .inl ⟨eq, rfl, rfl⟩
  | last j => exact (nil_ne_gap j k t (List.cons.inj e.symm).2).elim
  | done j d =>
    obtain ⟨rfl,rfl⟩ := zeros_eq (List.cons.inj e).2
    exact .inr (.inl ⟨d,rfl⟩)
  | back j d =>
    obtain ⟨rfl,rfl⟩ := zeros_eq (List.cons.inj e).2
    exact .inr (.inr (.inl ⟨_,d,rfl⟩))
  | again j u d =>
    obtain ⟨rfl,rfl⟩ := zeros_eq (List.cons.inj e).2
    exact .inr (.inr (.inr ⟨_,_,u,d,rfl⟩))
  | zero => simp [chunk, I, O] at e
  | blank | long => contradiction

theorem child (s : Solved (chunk k t)) : Solved t := by
  obtain ⟨_, a⟩ := s
  rcases inv a with ⟨_, rfl, _⟩ | ⟨d, _⟩ | ⟨x, d, _⟩ | ⟨x, b, d, _⟩
  · exact ⟨_, .back 2 .blank⟩
  · exact ⟨_, d⟩
  · exact ⟨_, d⟩
  · exact ⟨_, d⟩

theorem shorten (e : Run (chunk (k+1+2) t) a) :
    (Run (chunk (k+1) t) .done ∧ a = .done) ∨
    (∃ x, Run (chunk (k+1) t) (.a x) ∧ a = .a (chunk 0 x)) := by
  rcases inv e with ⟨eq, _⟩ | ⟨d, rfl⟩ | ⟨x, d, rfl⟩ | ⟨x, b, d, u, rfl⟩
  · contradiction
  · exact .inl ⟨.done _ d, rfl⟩
  · exact .inr ⟨_, .back (k+1) d, rfl⟩
  · cases b with
    | done => exact .inl ⟨.again (k+1) d u, rfl⟩
    | a | d => exact .inr ⟨_, .again (k+1) d u, rfl⟩

abbrev probe (k : Nat) (t : Word) := chunk 0 (chunk k t)

theorem shrink (e : Solved (probe (k+1+2) t)) : Solved (probe (k+1) t) := by
  obtain ⟨a, h⟩ := e
  rcases inv h with ⟨_, eq, _⟩ | ⟨d, _⟩ | ⟨x, d, _⟩ | ⟨x, b, d, u, _⟩
  · have eq' := (zeros_eq (List.cons.inj eq).2).1
    exfalso
    omega
  · rcases shorten d with ⟨z, _⟩ | ⟨_, _, h⟩
    · exact ⟨_, .done 0 z⟩
    · contradiction
  · rcases shorten d with ⟨_, h⟩ | ⟨_, _, h⟩ <;> contradiction
  · rcases shorten d with ⟨_, h⟩ | ⟨y, z, h⟩
    · contradiction
    · cases h
      obtain ⟨_, q⟩ := child ⟨b, u⟩
      exact ⟨_, .again 0 z q⟩

theorem shrinkPairs (n k : Nat) (s : Solved (probe (k+1+2*n) t)) :
    Solved (probe (k+1) t) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at s
    apply ih
    rw [show k+1+2*n = k+2*n+1 by omega] at s ⊢
    exact shrink s

/-- Per parity, a cofinal set of successful probes suffices. -/
theorem cofinal (k : Nat) (t : Word) :
    (∀ n, ∃ m, n ≤ m ∧ Solved (probe (k+1+2*m) t)) ↔
      ∀ n, Solved (probe (k+1+2*n) t) := by
  refine ⟨fun h n => ?_, fun h n => ⟨n, Nat.le_refl _, h n⟩⟩
  obtain ⟨m, le, s⟩ := h n
  rw [show k+1+2*m = k+2*n+1+2*(m-n) by omega] at s
  rw [show k+1+2*n = k+2*n+1 by omega]
  exact shrinkPairs _ _ s

theorem extend (a : Run (chunk (k+1) t) (.a x)) :
    Run (chunk (k+1+2) t) (.a (chunk 0 x)) := by
  rcases inv a with ⟨eq, _⟩ | ⟨_, eq⟩ | ⟨y, d, eq⟩ | ⟨y, b, d, u, eq⟩
  · contradiction
  · contradiction
  · cases eq; exact .back (k+1+2) d
  · cases b with
    | done => contradiction
    | a | d => cases eq; exact .again (k+1+2) d u

theorem extendDone (a : Run (chunk (k+1) t) .done) :
    Run (chunk (k+1+2) t) .done := by
  rcases inv a with ⟨eq, _⟩ | ⟨d, _⟩ | ⟨_, d, eq⟩ | ⟨_, b, d, u, eq⟩
  · contradiction
  · exact .done _ d
  · contradiction
  · cases b with
    | done => exact .again (k+1+2) d u
    | a | d => contradiction

theorem stopForever (a : Run (probe (k+1) t) .done) :
    Run (probe (k+1+2) t) .done := by
  rcases inv a with ⟨_, eq, _⟩ | ⟨d, _⟩ | ⟨_, _, eq⟩ | ⟨_, b, d, u, eq⟩
  · obtain ⟨l, rfl⟩ := zeros_eq (List.cons.inj eq).2
    rw [l]
    exact empty 0 1
  · exact .done 0 (extendDone d)
  · contradiction
  · cases b with
    | done => exact .again 0 (extend d) (.done 0 u)
    | a | d => contradiction

theorem noD (e : Run (chunk (k+1) t) (.d x)) : False := by
  rcases inv e with ⟨eq, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, b, _, _, eq⟩
  · contradiction
  · contradiction
  · contradiction
  · cases b <;> contradiction

/-- Adding two zeros either lengthens the first zero block in the answer
or asks for one more H on the word after its first two ones. -/
theorem next (a : H (probe (k+1) t) w) :
    (∃ z, w = I :: I :: I :: O :: z ∧
       H (probe (k+1+2) t) (I :: I :: I :: O :: O :: O :: z)) ∨
    (∃ z, w = I :: I :: I :: I :: z ∧
       (∀ u, H (chunk 0 z) u → H (probe (k+1+2) t) (chunk 0 u)) ∧
       (Run (chunk 0 z) .done → Run (probe (k+1+2) t) .done)) := by
  cases a with
  | d a =>
    rcases inv a with ⟨_, _, eq⟩ | ⟨_, eq⟩ | ⟨_, d, _⟩ | ⟨_, b, _, _, eq⟩
    · contradiction
    · contradiction
    · exact (noD d).elim
    · cases b <;> contradiction
  | a a =>
    rcases inv a with ⟨_, _, eq⟩ | ⟨_, eq⟩ | ⟨_, d, _⟩ | ⟨x, b, d, u, eq⟩
    · contradiction
    · contradiction
    · exact (noD d).elim
    · obtain ⟨i, m, v, rfl, _⟩ := (info d).1
      cases b with
      | done => contradiction
      | d y =>
        cases eq
        obtain ⟨_, _, rfl⟩ := d_box u
        exact .inl ⟨_, rfl, .a (pair_a (extend d) (.d (.back 0 u)))⟩
      | a y =>
        cases eq
        obtain ⟨_, _, _, rfl, _⟩ := (info u).1
        exact .inr ⟨_, rfl,
          fun _ c => .a (pair_a (extend d) (.a (pair_a u c))),
          fun c => .again 0 (extend d) (.again 0 u c)⟩

theorem wallBase (h : Run (chunk 2 []) a) : a = .a (wall .t19) := by
  rcases inv h with ⟨eq, _⟩ | ⟨d, _⟩ | ⟨_, d, rfl⟩ | ⟨_, _, d, _⟩
  · contradiction
  · cases d
  · cases d; rfl
  · cases d

theorem wallOnly (h : Run (wall .t19) a) : a = .done := by
  generalize e : wall .t19 = w at h
  induction h with
  | blank => contradiction
  | zero => simp [wall,I,O] at e
  | @again k t x b d g _ ih =>
    obtain ⟨rfl, rfl⟩ := zeros_eq (i := k) (j := 0) (x := t) (y := chunk 2 [])
      (List.cons.inj e.symm).2
    have q := wallBase d
    cases q
    have h := ih rfl
    cases h
    rfl
  | @back k t x d _ =>
    obtain ⟨rfl, rfl⟩ := zeros_eq (i := k) (j := 0) (x := t) (y := chunk 2 [])
      (List.cons.inj e.symm).2
    exact (noD d).elim
  | last | wall | long | done => rfl

theorem unique {b : Out} (h : Run t a) (g : Run t b) : a = b := by
  induction h generalizing b with
  | blank => cases g; rfl
  | zero => cases g; rfl
  | last n =>
    generalize e : I :: put O n [] = w at g
    cases g with
    | blank => contradiction
    | zero => simp [I,O] at e
    | last | wall | long | done => rfl
    | back | again => exact (nil_ne_gap _ _ _ (List.cons.inj e).2).elim
  | wall => exact (wallOnly g).symm
  | long eq => contradiction
  | done k d ih =>
    rcases inv g with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_, u, _⟩ | ⟨_,_,u,_⟩
    · rfl
    · rfl
    · cases ih u
    · cases ih u
  | back k d ih =>
    rcases inv g with ⟨_,rfl,_⟩ | ⟨u,_⟩ | ⟨_,u,rfl⟩ | ⟨_,_,u,_⟩
    · exact (noD d).elim
    · cases ih u
    · cases ih u; rfl
    · cases ih u
  | again k d t ih it =>
    rcases inv g with ⟨rfl,rfl,rfl⟩ | ⟨u,_⟩ | ⟨_,u,_⟩ | ⟨_,_,u,p,rfl⟩
    · exact wallOnly (.again 0 d t)
    · cases ih u
    · cases ih u
    · cases ih u; cases it p; rfl

theorem secondSolved (a : Run v (.a x)) : Solved (chunk k v) ↔ Solved x := by
  constructor
  · rintro ⟨_, e⟩
    rcases inv e with ⟨rfl,rfl,_⟩ | ⟨u,_⟩ | ⟨_,u,_⟩ | ⟨_,_,u,p,_⟩
    · cases wallBase a; exact ⟨_, .wall⟩
    · cases unique a u
    · cases unique a u
    · cases unique a u; exact ⟨_, p⟩
  · rintro ⟨_, e⟩
    exact ⟨_, .again k a e⟩

theorem fromPairs (n : Nat) (s : Solved (put I (2*n) t)) : Solved t := by
  induction n with
  | zero => exact s
  | succ n ih =>
    rw [Nat.mul_succ] at s
    exact ih (child (k := 0) s)

theorem depth_iff (a : Run v (.a x)) (n : Nat) :
    Solved (put I (2*n) v) ↔ Depth n x := by
  refine ⟨?_, fun d => d.consume a⟩
  induction n generalizing v x with
  | zero => intro; trivial
  | succ n ih =>
    intro h
    rw [Nat.mul_succ, put_add] at h
    obtain ⟨u, t⟩ := (secondSolved (k := 0) a).mp (fromPairs n h)
    cases u with
    | done => exact .inl t
    | a y => exact depth_succ (.a t) (ih (pair_a a (.a t)) h)
    | d y => exact depth_succ (.d t) (ih (pair_a a (.d t)) h)

theorem extendPairs (a : Run (chunk (k+1) t) (.a x)) (n : Nat) :
    Run (chunk (k+1+2*n) t) (.a (put I (2*n) x)) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [show k+1+2*n = k+2*n+1 by omega] at ih ⊢
    exact extend ih

theorem large_iff (a : H (probe (k+1) t) (I :: I :: I :: I :: w)) (n : Nat) :
    Solved (probe (k+1+2*n) t) ↔ Depth n (chunk 0 w) := by
  cases a with
  | d a =>
    rcases inv a with ⟨_, _, eq⟩ | ⟨_, eq⟩ | ⟨_, d, _⟩ | ⟨_, b, _, _, eq⟩
    · contradiction
    · contradiction
    · exact (noD d).elim
    · cases b <;> contradiction
  | a a =>
    rcases inv a with ⟨_, _, eq⟩ | ⟨_, eq⟩ | ⟨_, d, _⟩ | ⟨x, b, d, u, eq⟩
    · contradiction
    · contradiction
    · exact (noD d).elim
    · cases b with
      | done => contradiction
      | d y =>
        obtain ⟨_, _, _, rfl, _⟩ := (info d).1
        obtain ⟨_, _, rfl⟩ := d_box u
        simp [cross, put, pair, even, gap, O, I] at eq
      | a y =>
        cases eq
        exact (secondSolved (k := 0) (extendPairs d n)).trans (depth_iff u n)

variable {i r : Nat} {u z : Word}

theorem stretch (a : Run (chunk 1 v) (.a x)) (k : Nat) :
    Run (chunk (k+1) v) (.a (put I k x)) := by
  rcases inv a with ⟨eq, _⟩ | ⟨_, eq⟩ | ⟨y, d, eq⟩ | ⟨y, b, d, u, eq⟩
  · contradiction
  · contradiction
  · cases eq; exact .back (k+1) d
  · cases b with
    | done => contradiction
    | a | d => cases eq; rw [put, put_end]; exact .again (k+1) d u

theorem stretchDone (a : Run (chunk 1 v) .done) (k : Nat) :
    Run (chunk (k+1) v) .done := by
  rcases inv a with ⟨eq, _⟩ | ⟨d, _⟩ | ⟨_, d, eq⟩ | ⟨_, b, d, u, eq⟩
  · contradiction
  · exact .done _ d
  · contradiction
  · cases b with
    | done => exact .again (k+1) d u
    | a | d => contradiction

theorem stretchBox (a : Run (chunk 1 v) (.a (box i r t))) (k : Nat) :
    Run (chunk (k+1) v) (.a (box (k+i) r t)) := by
  rw [box, Nat.add_assoc, put_add]
  exact stretch a k

/-- After 111 0^(k+1) 1 v, one parity gives an explicit answer. -/
theorem direct (a : Run (chunk 1 v) (.a (box i r t))) (e : k+i = 2*n) :
    H (chunk 0 (chunk (k+1) v)) (core 0 n (odd r t)) := by
  have b := stretchBox a k
  rw [e] at b
  exact .a (pair_a b (step_even n r t))

/-- The other parity runs n crossings from a single seed u independent of k. -/
theorem iterated (a : Run (chunk 1 v) (.a (box i r t))) (e : k+i = 2*n+1)
    (b : Run (core 0 r t) (.a u)) (w : Walk n u z) :
    H (chunk 0 (chunk (k+1) v)) (I :: I :: z) := by
  have c := stretchBox a k
  rw [e] at c
  exact .a (pair_a c (.a (core_run b w)))

theorem stopSeed (a : Run (chunk 1 v) (.a (box i r t))) (e : k+i = 2*n+1)
    (b : Run (core 0 r t) .done) :
    Run (chunk 0 (chunk (k+1) v)) .done := by
  have c := stretchBox a k
  rw [e] at c
  exact .again 0 c (show Run (core n r t) .done by rw [core_eq]; exact pairs_done b n)

theorem stopLater (a : Run (chunk 1 v) (.a (box i r t))) (e : k+i = 2*n+1)
    (b : Run (core 0 r t) (.a u)) {l : Nat} (lt : l < n)
    (w : Walk l u z) (d : Run z .done) :
    Run (chunk 0 (chunk (k+1) v)) .done := by
  have c := stretchBox a k
  rw [e] at c
  have f : Run (core (l+1) r t) .done := by
    rw [core_eq, Nat.mul_succ, Nat.add_comm, put_add]
    exact .again 0 (pairs_a b w) d
  have p := pairs_done f (n-(l+1))
  rw [core_eq, ← put_add, show 2*(n-(l+1))+2*(l+1) = 2*n by omega, ← core_eq] at p
  exact .again 0 c p

/-- 1^(2n+3) 0000 1 000 1 0^(2r+1) 1 0 t -/
abbrev ray (n r : Nat) (t : Word) : Word :=
  core n 1 (odd 1 (odd r (O :: t)))

/-- The A payload keeps the entire prefix and inserts one bit before t. -/
theorem one (r : Nat) (t : Word) :
    Run (ray 0 r t) (.a (ray 0 r (I :: t))) :=
  second (r := 0) (v := t) (.zero t) 1 r

theorem two (r : Nat) (t : Word) :
    H (ray 1 r t) (ray 1 r (I :: I :: t)) :=
  .a (pair_a (one r t) (.a (one r (I :: t))))

theorem repeatTwo (m r : Nat) (t : Word) :
    Walk m (ray 1 r t) (ray 1 r (put I (2*m) t)) := by
  induction m generalizing t with
  | zero => exact .nil _
  | succ m ih =>
    rw [Nat.mul_succ, put_add]
    exact .cons (two _ _) (ih _)

/-- The even gap 0^(2m+2) becomes 1^(2m) just before the suffix t.
The input is 111 0^(2m+2) 1 0000 1 000 1^(2r+1) 00 t. -/
theorem evenTransfer (m r : Nat) (t : Word) :
    H (core 0 m (even 1 (odd 1 (put I (2*r) (O :: O :: t)))))
      (ray 2 r (put I (2*m) t)) := by
  have a : Run (core 0 0 (odd 1 (odd 1 (put I (2*r) (O :: O :: t)))))
      (.a (ray 1 r t)) :=
    first (r := r) (v := O :: t) (pairs_d (.zero _) r) 1 1
  exact .a (peel (.a (core_run a (repeatTwo m r t))))

/-- With one fewer zero the initial gap instead grows by one.
This branch works for an arbitrary suffix after the four zeros and one. -/
theorem oddTransfer (m : Nat) (t : Word) :
    H (chunk 0 (chunk (2*m+1) (even 1 t))) (core 0 m (odd 0 (odd 1 t))) :=
  .a (pair_a (init (r := 0) (v := odd 1 t) (.zero _) m) (step_even m 0 _))

theorem bareEven (m : Nat) : Run (core 0 m []) .done := empty 0 m

theorem bareOdd (m : Nat) :
    H (chunk 0 (chunk (2*m+1) [])) (core 0 m (odd 0 [])) :=
  .a (pair_a (init (r := 0) (v := []) .blank m) (step_even m 0 _))

theorem repeatAlternating (m : Nat) (t : Word) :
    Walk m (box 0 0 t) (box 0 0 (chain m t)) := by
  induction m generalizing t with
  | zero => exact .nil _
  | succ m ih => exact .cons (step_even 0 0 t) (ih _)

/-- H(111 0^(2m+4) 101010t) = 1111001 (01)^m 00010101t. -/
theorem alternating (m : Nat) (t : Word) :
    H (core 0 (m+1) (odd 0 (odd 0 (O :: t))))
      (chunk 0 (box 0 0 (chain m (odd 1 (odd 0 (odd 0 t)))))) := by
  have a : Run (core 0 0 (gap 0 (odd 0 (O :: t)))) (.a (box 0 1 (odd 0 (odd 0 t)))) :=
    middle (r := 0) (v := t) (.zero t) 0 0
  exact .a (peel (.a (core_run a (.cons (step_even 0 1 _) (repeatAlternating m _)))))

/-- A seed already known to admit every finite number of crossings. -/
def Safe (x : Word) : Prop := ∀ n, Depth n x

theorem safeDone (d : Run x .done) : Safe x := by
  intro n
  cases n with
  | zero => trivial
  | succ => exact .inl d

theorem safeEven (i m t) : Safe (box (2*i) m t) :=
  fun n => depth_even n i m t

theorem safeRay (r t) : Safe (ray 1 r t) := by
  intro n
  induction n generalizing t with
  | zero => trivial
  | succ _ ih => exact depth_succ (two _ _) (ih _)

theorem safeWalk (p : Walk n x v) (q : Safe v) : Safe x := by
  induction p with
  | nil => exact q
  | cons h _ ih =>
    intro i
    cases i with
    | zero => trivial
    | succ => exact depth_succ h (ih q _)

theorem safeProbes (a : H (probe (k+1) t) (I :: I :: I :: I :: w))
    (p : Walk n (chunk 0 w) v) (q : Safe v) (m : Nat) :
    Solved (probe (k+1+2*m) t) :=
  (large_iff a m).mpr (safeWalk p q m)

end Decidability.M4N2.Gliders.Scan.T19.LongGap
