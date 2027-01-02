import Decidability.M4N2.Gliders.T19M7.Control.T19Space

/-!
# Deciding T19 from successful returns alone

The oracle only tests for an ordinary answer, with both a certified stop
and an infinite scan represented by false. No scan totality assumption.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Live

open Utmost

abbrev M := table .t19
def Success (w : Word) : Prop := ∃ y, J w (some y)
def Returns (w : Word) : Prop := ∃ y, H w y

variable {x y w v u l : Word} {k n : Nat} {c : Config 4 2}

theorem retA (h : Run w (.a x)) : Returns w := ⟨_,.a h⟩
theorem retD (h : Run w (.d x)) : Returns w := ⟨_,.d h⟩

theorem pair (h : Returns (chunk 0 v)) : Success v := by
  obtain ⟨_,a⟩ := h
  have t : ∀ {o}, Run (chunk 0 v) o → o ≠ .done → Success v := by
    intro o g e
    obtain ⟨r,h⟩ := complete g
    cases r with
    | none => exact (e (LongGap.unique g (sound h))).elim
    | some => exact ⟨_,h⟩
  cases a with
  | a g => exact t g (by intro h; contradiction)
  | d g => exact t g (by intro h; contradiction)

theorem chunk_returns (k : Nat) (x : Word) :
    Returns (chunk k x) ↔ Success x := by
  constructor
  · rintro ⟨_,h⟩
    apply pair
    have swap : ∀ {a}, Run (chunk k x) a → a ≠ .done → Returns (chunk 0 x) := by
      intro a t e
      rcases LongGap.inv t with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,d,_⟩ | ⟨_,z,b,d,rfl⟩
      · contradiction
      · contradiction
      · exact retD (.back 0 d)
      · cases z with
        | done => exact (e rfl).elim
        | a => exact retA (.again 0 b d)
        | d => exact retA (.again 0 b d)
    cases h with
    | d u | a u => exact swap u (by intro h; contradiction)
  · rintro ⟨y,h⟩
    have a : H _ _ := sound h
    cases k with
    | zero => exact ⟨_,a⟩
    | succ k => exact retA (start a k)

theorem smaller {m : Nat} (a : (run M n c).isHalted = true)
    (t : run M (m+1) c = S w l) :
    ∃ k < n, (run M k (S w l)).isHalted = true := by
  by_cases d : m+1 ≤ n
  · refine ⟨n-(m+1),by omega,?_⟩
    rw [← t,← run_add,Nat.add_sub_of_le d]
    exact a
  · rw [show m+1 = n+(m+1-n) by omega,run_add] at t
    cases e : run M n c with
    | halted u =>
      rw [e,run_halted] at t
      contradiction
    | running => rw [e] at a; contradiction

theorem enter (k : Nat) (x l : Word) :
    ∃ m, run M (m+1) (S (chunk k x) l) = S x (I :: put O k (O :: l)) := by
  obtain ⟨j,t⟩ := glide_over .t19 k (I :: x) (O :: l)
  refine ⟨j+1,?_⟩
  change run M (j+2) (B (I :: put O k (I :: x)) (O :: l)) = _
  rw [run_add,t]
  cases x <;> rfl

theorem halts_iff {d : Config 4 2} (h : Reaches M c d) :
    Halts M c ↔ Halts M d := by
  refine ⟨?_,h.halts_of⟩
  obtain ⟨k,rfl⟩ := h
  exact halts_of_halts_run _ k _

/-- A halting run must finish each scan it enters, with a proper return. -/
theorem necessary_at (n : Nat) (w l : Word) (h : (run M n (S w l)).isHalted = true) :
    Returns w := by
  induction n using Nat.strongRecOn generalizing w l with
  | _ n ih =>
    cases w with
    | nil => exact retD .blank
    | cons i w =>
      rcases bit i with rfl | rfl
      · exact retD (.zero _)
      rcases Scan.split w with ⟨k,rfl⟩ | ⟨k,u,rfl⟩
      · exact (glide _ _ ((halts_iff (glide_over .t19 k [] (O :: l))).mp ⟨n,h⟩)).elim
      obtain ⟨m,e⟩ := enter k u l
      obtain ⟨a,lt,ha⟩ := smaller h e
      obtain ⟨_,q⟩ := ih a lt _ _ ha
      cases q with
      | d g =>
        cases k with
        | zero => exact retD (.back 0 g)
        | succ k => exact retA (.back (k+1) g)
      | @a x g =>
        obtain ⟨b,r⟩ := g.sound (I :: put O k (O :: l))
        have p : run M (b+1) (S u (I :: put O k (O :: l))) = S x (put O k (O :: l)) := by
          rw [run_add,r]
          cases x <;> rfl
        obtain ⟨j,s,t⟩ := smaller ha p
        obtain ⟨_,v⟩ := ih j (Nat.lt_trans s lt) _ _ t
        exact retA (T19.again k g v)

theorem necessary (h : Halts M (S w l)) : Returns w := by
  obtain ⟨n,q⟩ := h
  exact necessary_at n _ _ q

theorem d_halts (x l : Word) : Halts M (D x (I :: I :: l)) := ⟨2,rfl⟩

theorem even_halts (h : Run w (.d x)) (n : Nat) :
    Halts M (A (put I (2*n) w) [I,I,I]) :=
  (oneA .t19 _ _).halts_of (Reaches.halts_of ((pairs_d h n).sound [I,I]) (d_halts _ _))

theorem around (y : Word) :
    Halts M (A y [I,I,I]) ∨ Halts M (A y [O,I,I,I]) := by
  have t : ∀ {w x : Word}, Run w (.d x) → ∀ i,
      Halts M (A (put I i w) [I,I,I]) ∨ Halts M (A (put I i w) [O,I,I,I]) := by
    intro w x h i
    by_cases v : i%2 = 0
    · exact .inl (by rw [show i = 2*(i/2) by omega]; exact even_halts h _)
    · apply Or.inr
      apply (zeroA .t19 _ _).halts_of
      change Halts M (A (put I (i+1) w) _)
      rw [show i+1 = 2*(i/2+1) by omega]
      exact even_halts h _
  rcases leading y with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
  · exact t .blank _
  · exact t (.zero _) _

theorem ret_iff_halts (w : Word) :
    Returns w ↔ Halts M (S w [I,I,I]) ∨ Halts M (S w [O,I,I,I]) := by
  refine ⟨?_,Or.rec necessary necessary⟩
  rintro ⟨_,q⟩
  cases q with
  | d g => exact .inl (Reaches.halts_of (g.sound _) (d_halts _ _))
  | @a x g =>
    rcases around x with p | p
    · exact .inl (Reaches.halts_of (g.sound _) p)
    · exact .inr (Reaches.halts_of (g.sound _) p)

def Checks (f : Word → Bool) := ∀ w, f w = true ↔ Success w

abbrev T19Machine := TM.ofCode 4 2 3854597411

theorem machine_eq : T19Machine = M := by
  change TM.ofCode 4 2 (code .t19) = _
  rw [← code_eq,TM.ofCode_code]

theorem two (w : Word) :
    Success w ↔ HaltsFrom T19Machine 0 ⟨[I,I,I],I,chunk 0 w⟩ ∨
      HaltsFrom T19Machine 0 ⟨[O,I,I,I],I,chunk 0 w⟩ := by
  rw [machine_eq,← chunk_returns 0,ret_iff_halts,← halts_iff (oneA .t19 _ _),
    ← halts_iff (oneA .t19 _ _)]
  rfl

def fromMachine (d : Fin 4 → Tape 2 → Bool) (w : Word) :=
  d 0 ⟨[I,I,I],I,chunk 0 w⟩ || d 0 ⟨[O,I,I,I],I,chunk 0 w⟩

theorem checks_of_decided {d} (h : MachineDecidedBy T19Machine d) : Checks (fromMachine d) := by
  intro w
  rw [fromMachine,Bool.or_eq_true,h,h,two]

def afterGap (f : Word → Bool) : Word → Bool
  | [] => false
  | a :: w => if a = O then afterGap f w else f w

def returns? (f : Word → Bool) : Word → Bool
  | [] => true
  | i :: w => if i = O then true else afterGap f w

theorem afterGap_zeros (f : Word → Bool) (k : Nat) (w : Word) :
    afterGap f (put O k w) = afterGap f w := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [put,afterGap,if_true,ih]

theorem returns_iff {f} (h : Checks f) (w : Word) : returns? f w = true ↔ Returns w := by
  cases w with
  | nil => exact ⟨fun _ => retD .blank, fun _ => rfl⟩
  | cons i w =>
    rcases bit i with rfl | rfl
    · exact ⟨fun _ => retD (.zero _),fun _ => rfl⟩
    change afterGap f w = true ↔ _
    rcases Scan.split w with ⟨k,rfl⟩ | ⟨k,u,rfl⟩
    · rw [afterGap_zeros]
      constructor
      · intro e; contradiction
      · rintro ⟨_,q⟩
        cases q with
        | a g | d g => have := LongGap.unique g (.last k); contradiction
    · rw [afterGap_zeros,chunk_returns k u]
      exact h _

def detect (f : Word → Bool) (q : Fin 4) (t : Tape 2) : Bool :=
  N .t19 q t || (decide (q = 1) && match t.left with
    | [] => false
    | i :: _ => decide (i = O) && !(returns? f (t.head :: t.right)))

variable {f : Word → Bool} (h : Checks f)
include h in
theorem detect_sound (q t) (e : detect f q t = true) : ¬ HaltsFrom M q t := by
  obtain ⟨l,i,r⟩ := t
  rw [detect,Bool.or_eq_true] at e
  rcases e with e | e
  · exact Scan.sound _ q _ e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨rfl,a⟩ := e
  cases l with
  | nil => contradiction
  | cons j l =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at a
    obtain ⟨rfl,g⟩ := a
    intro halts
    have d := (returns_iff h (i :: r)).mpr (necessary (l := l) halts)
    rw [g] at d
    contradiction

abbrev Ends (f : Word → Bool) := Rank.Reaches M (stopAt (detect f))

structure Left (f : Word → Bool) (l : Word) : Prop where
  a : ∀ x, Ends f (A x l)
  c : ∀ x, Ends f (C x l)
  d : ∀ x, Ends f (D x l)

include h in
theorem ofScan (ih : Left f l) (w : Word) : Ends f (S w l) := by
  cases a : returns? f w with
  | true =>
    obtain ⟨_,q⟩ := (returns_iff h w).mp a
    cases q with
    | a g => exact Rank.reaches_of_reaches (g.sound l) (ih.a _)
    | d g => exact Rank.reaches_of_reaches (g.sound l) (ih.d _)
  | false =>
    cases w with
    | nil => contradiction
    | cons i w =>
      refine ⟨0,?_⟩
      change detect f 1 ⟨O :: l,i,w⟩ = true
      simp only [detect,a,decide_true,Bool.not_false,Bool.and_true,Bool.or_true]

theorem left_nil (f : Word → Bool) : Left f [] := by
  have a : ∀ x, Ends f (A x []) := fun _ => ⟨0,rfl⟩
  have d : ∀ x, Ends f (D x []) := fun x =>
    Rank.reaches_of_reaches (zeroD .t19 x []) (a _)
  exact ⟨a,fun x => Rank.reaches_of_reaches ⟨1,rfl⟩ (d x),d⟩

include h

theorem left (l : Word) : Left f l := by
  induction l with
  | nil => exact left_nil f
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun x => Rank.reaches_of_reaches (zeroA _ _ _) (ih.a _),
        fun x => Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih.d x),
        fun x => Rank.reaches_of_reaches (zeroD _ _ _) (ih.a _)⟩
    · exact ⟨fun x => Rank.reaches_of_reaches (oneA .t19 x l) (ofScan h ih x),
        fun _ => ⟨1,rfl⟩,
        fun x => Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih.c (O :: O :: x))⟩

theorem stateB (w l : Word) : Ends f (B w l) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ ((left h l).c [I])
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ ((left h l).c (I :: w))
    rcases Scan.split w with ⟨k,rfl⟩ | ⟨k,u,rfl⟩
    · exact Rank.reaches_of_reaches (glide_over .t19 k [] l) ⟨0,rfl⟩
    · exact Rank.reaches_of_reaches (chunk_step .t19 k u l) (ofScan h (left h _) u)

theorem stateA (t : Tape 2) : Ends f (.running 0 t) :=
  (left h (t.head :: t.left)).a t.right

theorem stateD (t : Tape 2) : Ends f (.running 3 t) := by
  obtain ⟨l,i,r⟩ := t
  rcases bit i with rfl | rfl
  · exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (stateA h (Tape.atR (O :: l) r))
  · exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ ((left h l).c (O :: r))

theorem settles (c : Config 4 2) : Ends f c := by
  cases c with
  | halted => exact ⟨0,rfl⟩
  | running q t =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact stateA h t
    · exact stateB h (t.head :: t.right) t.left
    · exact (left h (t.head :: t.left)).c t.right
    · exact stateD h t

def decider : Fin 4 → Tape 2 → Bool := decideByStop M (detect f) (settles h)

theorem decided : MachineDecidedBy T19Machine (decider h) := by
  rw [machine_eq]
  exact machineDecidedBy_of_stop (detect_sound h) (settles h)

omit h

def Bounds (b : Word → Nat) : Prop :=
  ∀ w y, J w (some y) → y.length ≤ w.length+2+b w

def byLimit (b : Word → Nat) (w : Word) := (Space.probe w (b w)).isSome

theorem checks_of_bound {b} (g : Bounds b) : Checks (byLimit b) := by
  intro w
  rw [byLimit,Option.isSome_iff_exists,Space.limit]
  constructor
  · rintro ⟨y,d,_⟩; exact ⟨_,d⟩
  · rintro ⟨y,d⟩; exact ⟨_,d,g _ _ d⟩

theorem decided_of_bound {b} (g : Bounds b) :
    MachineDecidedBy T19Machine (decider (checks_of_bound g)) := decided _

/-- The extra blanks are also recoverable constructively from a return test. -/
def Next (w : Word) (j i : Nat) := j = i+1 ∧ Space.probe w i = none

theorem accessible (a : Success w) : Acc (Next w) 0 := by
  obtain ⟨k,y,t⟩ := (Space.finite_prefix _).mp a
  have g : ∀ (n i : Nat), k = i+n → Acc (Next w) i := by
    intro n
    induction n with
    | zero =>
      intro i e
      refine ⟨i,fun _ h => ?_⟩
      rw [e,Nat.add_zero,h.2] at t
      contradiction
    | succ n ih =>
      intro i e
      exact ⟨i,fun j h => ih j (by rw [h.1]; omega)⟩
  exact g k 0 (Nat.zero_add k).symm

def seek (w : Word) (i : Nat) (a : Acc (Next w) i) :
    {j : Nat // (∃ z, Space.probe w j = some z) ∧
      ∀ k, i ≤ k → k < j → Space.probe w k = none} :=
  @Acc.rec _ (Next w)
    (fun i _ => {j : Nat // (∃ z, Space.probe w j = some z) ∧
      ∀ k, i ≤ k → k < j → Space.probe w k = none})
    (fun i _ rec => match e : Space.probe w i with
      | some z => ⟨i,⟨z,e⟩,fun _ l u => (Nat.not_lt_of_ge l u).elim⟩
      | none =>
        let y := rec (i+1) ⟨rfl,e⟩
        ⟨y.val,y.property.1,fun k l u => by
          rcases Nat.eq_or_lt_of_le l with rfl | d
          · exact e
          · exact y.property.2 k d u⟩) i a

include h
def bound (w : Word) : Nat :=
  if g : f w = true then (seek w 0 (accessible ((h w).mp g))).val else 0

theorem exact_bound (g : J w (some y)) : y.length = w.length+2+bound h w := by
  have t := (h w).mpr ⟨_,g⟩
  rw [bound,dif_pos t]
  let m := seek w 0 (accessible ((h w).mp t))
  obtain ⟨i,e,p,a,_⟩ := Space.minimum g
  have r : i = m.val := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt; intro x
      obtain ⟨z,q⟩ := m.property.1
      rw [a _ x] at q
      contradiction
    · apply Nat.le_of_not_gt; intro x
      rw [m.property.2 _ (Nat.zero_le _) x] at p
      contradiction
  rw [r] at e; exact e

theorem bound_ok : Bounds (bound h) := fun _ _ g => Nat.le_of_eq (exact_bound h g)

omit h
theorem bound_of_decided {d} (p : MachineDecidedBy T19Machine d) :
    Bounds (bound (checks_of_decided p)) := bound_ok _

end Decidability.M4N2.Gliders.Scan.T19.Power.Live
