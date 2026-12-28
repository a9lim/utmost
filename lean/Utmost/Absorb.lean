import Utmost.Position
import Utmost.Pigeonhole
import Utmost.Family
import Utmost.Symmetry

/-!
# Machines the blank tape never gives back

This file decides halting for the machines whose head, once it steps off the
part of the tape it was given, never comes back: it halts out there or runs
on for ever. It is stated for any number of states and symbols.

**The condition** (`Soaks M`, boolean test `soaksB`), for the right side.
Follow a state over blank cells (`soak`): it halts, or moves right into the
next state, and so on. The state is *soaked up* when this never moves left,
which `m` steps show, since by then a state has come round again. The
condition is that every state some move to the right leads to is soaked up.
The family asks it of the machine and of its mirror image.

**The argument.** Take the cells the tape was given on: the head and the two
lists, `h` cells. While the head is on them the run is one of
`m · h · n ^ h` configurations, and a run that halts is never in the same
one twice (`inside_lt`). The first step off them, say to the right, is a move
right onto a blank cell with blank cells beyond, into a state that is soaked
up; the run then follows that state over the blanks, and if it halts it does
so within `m` steps (`halts_soon`). So a run that halts takes fewer than
`m · h · n ^ h + m` steps (`time_lt`), and the decider runs the machine that
long. A step off to the left is the same for the mirror image.
-/

namespace Utmost

namespace Absorb

open PConf

variable {m n : Nat}

/-! ## Contents of a stretch of tape as a number -/

/-- The `k` cells from `a` on, as a number in base `n`. -/
def enc (f : Int → Fin n) (a : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => (f a).val + n * enc f (a + 1) k

theorem enc_lt (f : Int → Fin n) : ∀ (k : Nat) (a : Int), enc f a k < n ^ k
  | 0, _ => Nat.lt_succ_self 0
  | k + 1, a => by
    show (f a).val + n * enc f (a + 1) k < n ^ (k + 1)
    have h1 := (f a).isLt
    have h2 : enc f (a + 1) k + 1 ≤ n ^ k := enc_lt f k (a + 1)
    have h3 : n * (enc f (a + 1) k + 1) ≤ n * n ^ k := Nat.mul_le_mul_left n h2
    rw [Nat.mul_succ] at h3
    rw [Nat.pow_succ']
    omega

theorem enc_inj {f g : Int → Fin n} : ∀ (k : Nat) (a : Int), enc f a k = enc g a k →
    ∀ i : Nat, i < k → f (a + i) = g (a + i)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, a, h, i, hi => by
    have h' : (f a).val + n * enc f (a + 1) k = (g a).val + n * enc g (a + 1) k := h
    have hf := (f a).isLt
    have hg := (g a).isLt
    have hn : 0 < n := by omega
    have e1 : (f a).val = (g a).val := by
      have := congrArg (· % n) h'
      simp only [Nat.add_mul_mod_self_left] at this
      rw [Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hg] at this
      exact this
    have e2 : enc f (a + 1) k = enc g (a + 1) k := by
      have := congrArg (· / n) h'
      simp only [Nat.add_mul_div_left _ _ hn] at this
      rw [Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hg] at this
      omega
    cases i with
    | zero =>
      have e : a + ((0 : Nat) : Int) = a := by omega
      rw [e]
      exact Fin.ext e1
    | succ i =>
      have e : a + ((i + 1 : Nat) : Int) = a + 1 + (i : Int) := by omega
      rw [e]
      exact enc_inj k (a + 1) e2 i (by omega)

/-- A configuration with the head on one of the `h` cells from `lo` on, as a
    number: the cells, the place of the head among them, the state. -/
def code (lo : Int) (h : Nat) (c : PConf m n) : Nat :=
  (enc c.f lo h * h + (c.p - lo).toNat) * m + c.q.val

theorem code_lt (lo : Int) (h : Nat) (c : PConf m n) (h1 : lo ≤ c.p) (h2 : c.p < lo + h) :
    code lo h c < m * h * n ^ h := by
  have a1 : enc c.f lo h + 1 ≤ n ^ h := enc_lt c.f h lo
  have a2 : (c.p - lo).toNat < h := by omega
  have a3 := c.q.isLt
  have b1 : (enc c.f lo h + 1) * h ≤ n ^ h * h := Nat.mul_le_mul_right h a1
  rw [Nat.succ_mul] at b1
  have b2 : (enc c.f lo h * h + (c.p - lo).toNat + 1) * m ≤ n ^ h * h * m :=
    Nat.mul_le_mul_right m (by omega)
  rw [Nat.succ_mul] at b2
  have b3 : n ^ h * h * m = m * h * n ^ h := by
    rw [Nat.mul_comm (n ^ h * h) m, Nat.mul_comm (n ^ h) h, Nat.mul_assoc]
  unfold code
  omega

theorem code_inj (lo : Int) (h : Nat) (c c' : PConf m n) (h1 : lo ≤ c.p) (h2 : c.p < lo + h)
    (h1' : lo ≤ c'.p) (h2' : c'.p < lo + h) (e : code lo h c = code lo h c') :
    c.q = c'.q ∧ c.p = c'.p ∧ ∀ i : Nat, i < h → c.f (lo + i) = c'.f (lo + i) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) c.q.isLt
  have hh : 0 < h := by omega
  have e' : c.q.val + m * (enc c.f lo h * h + (c.p - lo).toNat) =
      c'.q.val + m * (enc c'.f lo h * h + (c'.p - lo).toNat) := by
    unfold code at e
    rw [Nat.mul_comm m, Nat.mul_comm m, Nat.add_comm, Nat.add_comm c'.q.val]
    exact e
  have eq : c.q.val = c'.q.val := by
    have := congrArg (· % m) e'
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt c.q.isLt, Nat.mod_eq_of_lt c'.q.isLt] at this
    exact this
  have er : enc c.f lo h * h + (c.p - lo).toNat = enc c'.f lo h * h + (c'.p - lo).toNat := by
    have := congrArg (· / m) e'
    simp only [Nat.add_mul_div_left _ _ hm] at this
    rw [Nat.div_eq_of_lt c.q.isLt, Nat.div_eq_of_lt c'.q.isLt] at this
    omega
  have er' : (c.p - lo).toNat + h * enc c.f lo h = (c'.p - lo).toNat + h * enc c'.f lo h := by
    rw [Nat.mul_comm h, Nat.mul_comm h, Nat.add_comm, Nat.add_comm (c'.p - lo).toNat]
    exact er
  have a2 : (c.p - lo).toNat < h := by omega
  have a2' : (c'.p - lo).toNat < h := by omega
  have ep : (c.p - lo).toNat = (c'.p - lo).toNat := by
    have := congrArg (· % h) er'
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt a2'] at this
    exact this
  have ee : enc c.f lo h = enc c'.f lo h := by
    have := congrArg (· / h) er'
    simp only [Nat.add_mul_div_left _ _ hh] at this
    rw [Nat.div_eq_of_lt a2, Nat.div_eq_of_lt a2'] at this
    omega
  exact ⟨Fin.ext eq, by omega, enc_inj h lo ee⟩

/-! ## While the head is on the cells given -/

/-- While the head stays on the `h` cells from `lo` on, the other cells keep
    what they held. -/
theorem outside_same (M : TM m n) (c : PConf m n) (lo : Int) (h : Nat) :
    ∀ K, (∀ t, t < K → lo ≤ (iter M t c).p ∧ (iter M t c).p < lo + h) →
      ∀ x, (x < lo ∨ lo + h ≤ x) → (iter M K c).f x = c.f x
  | 0, _, _, _ => rfl
  | K + 1, hin, x, hx => by
    have h1 := hin K (Nat.lt_succ_self K)
    have e : (iter M (K + 1) c).f x = (iter M K c).f x :=
      next_f_of_ne M (iter M K c) (by omega)
    rw [e]
    exact outside_same M c lo h K (fun t ht => hin t (Nat.lt_succ_of_lt ht)) x hx

/-- A run that halts leaves the `h` cells from `lo` on, or halts, within
    `m · h · n ^ h` steps. -/
theorem inside_lt {M : TM m n} {c : PConf m n} {T : Nat} (hT : HaltsAt M c T) (lo : Int) (h : Nat)
    {K : Nat} (hK : K ≤ T)
    (hin : ∀ t, t ≤ K → lo ≤ (iter M t c).p ∧ (iter M t c).p < lo + h) :
    K < m * h * n ^ h := by
  refine Decidable.byContradiction fun hcon => ?_
  have hN : m * h * n ^ h ≤ K := by omega
  obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat (m * h * n ^ h)
    (fun t => code lo h (iter M t c))
    (fun t ht => code_lt lo h _ (hin t (by omega)).1 (hin t (by omega)).2)
  have hi := hin i (by omega)
  have hjn := hin j (by omega)
  obtain ⟨eq, ep, ef⟩ := code_inj lo h _ _ hi.1 hi.2 hjn.1 hjn.2 he
  refine hT.no_repeat hij (by omega) (PConf.ext' eq ep fun x => ?_)
  by_cases hx : x < lo ∨ lo + h ≤ x
  · rw [outside_same M c lo h i (fun t ht => hin t (by omega)) x hx,
      outside_same M c lo h j (fun t ht => hin t (by omega)) x hx]
  · have e : x = lo + ((x - lo).toNat : Nat) := by omega
    rw [e]
    exact ef _ (by omega)

/-! ## Over the blank cells -/

variable [NeZero n]

/-- Follow state `q` over blank cells for `k` steps: `false` if it moves
    left. -/
def soak (M : TM m n) : Nat → Fin m → Bool
  | 0, _ => true
  | k + 1, q =>
    match M.trans q (blank n) with
    | .halt => true
    | .step _ .R q' => soak M k q'
    | .step _ .L _ => false

/-- Every state that a move to the right leads to is soaked up by the blank
    cells to the right. -/
def Soaks (M : TM m n) : Prop :=
  ∀ q s w p, M.trans q s = .step w .R p → soak M m p = true

/-- Boolean test for `Soaks`. -/
def soaksB (M : TM m n) : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun s =>
    match M.trans q s with
    | .step _ .R p => soak M m p
    | _ => true

theorem soaks_of_check (M : TM m n) (h : soaksB M = true) : Soaks M := by
  intro q s w p hM
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h q (List.mem_finRange q)) s
    (List.mem_finRange s)
  simp only [hM] at h1
  exact h1

/-- The states a machine goes through over blank cells, from `p`. -/
def path (M : TM m n) (p : Fin m) : Nat → Fin m
  | 0 => p
  | k + 1 =>
    match M.trans (path M p k) (blank n) with
    | .halt => path M p k
    | .step _ _ q' => q'

theorem path_add (M : TM m n) (p : Fin m) (a : Nat) :
    ∀ b, path M p (a + b) = path M (path M p a) b
  | 0 => rfl
  | b + 1 => by
    show (match M.trans (path M p (a + b)) (blank n) with
      | .halt => path M p (a + b)
      | .step _ _ q' => q') = (match M.trans (path M (path M p a) b) (blank n) with
      | .halt => path M (path M p a) b
      | .step _ _ q' => q')
    rw [path_add M p a b]

theorem path_succ_of_step {M : TM m n} {p : Fin m} {k : Nat} {w : Fin n} {d : Dir} {q' : Fin m}
    (h : M.trans (path M p k) (blank n) = .step w d q') : path M p (k + 1) = q' := by
  show (match M.trans (path M p k) (blank n) with
    | .halt => path M p k
    | .step _ _ q' => q') = q'
  rw [h]

theorem path_of_halt {M : TM m n} {p : Fin m} (h : M.trans p (blank n) = .halt) :
    ∀ k, path M p k = p
  | 0 => rfl
  | k + 1 => by
    show (match M.trans (path M p k) (blank n) with
      | .halt => path M p k
      | .step _ _ q' => q') = p
    rw [path_of_halt h k, h]

/-- A state that is soaked up for `f` steps halts or moves right at each of
    the first `f` states of its path. -/
theorem soak_path (M : TM m n) : ∀ (f : Nat) (p : Fin m), soak M f p = true → ∀ k, k < f →
    M.trans (path M p k) (blank n) = .halt ∨
      ∃ w q', M.trans (path M p k) (blank n) = .step w .R q'
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | f + 1, p, hs, k, hk => by
    cases hM : M.trans p (blank n) with
    | halt =>
      rw [path_of_halt hM k]
      exact Or.inl hM
    | step w d q' =>
      cases d with
      | L =>
        have : soak M (f + 1) p = false := by
          show (match M.trans p (blank n) with
            | .halt => true
            | .step _ .R q' => soak M f q'
            | .step _ .L _ => false) = false
          rw [hM]
        rw [this] at hs
        exact Bool.noConfusion hs
      | R =>
        have hs' : soak M f q' = true := by
          have : soak M (f + 1) p = soak M f q' := by
            show (match M.trans p (blank n) with
              | .halt => true
              | .step _ .R q' => soak M f q'
              | .step _ .L _ => false) = soak M f q'
            rw [hM]
          rw [this] at hs
          exact hs
        cases k with
        | zero => exact Or.inr ⟨w, q', hM⟩
        | succ k =>
          have e1 : path M p 1 = q' := path_succ_of_step (k := 0) hM
          have e : path M p (k + 1) = path M q' k := by
            rw [Nat.add_comm, path_add M p 1 k, e1]
          rw [e]
          exact soak_path M f q' hs' k (by omega)

/-- Every state of a path is one of its first `m`. -/
theorem path_early (M : TM m n) (p : Fin m) : ∀ k, ∃ k', k' < m ∧ path M p k = path M p k' := by
  obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat m (fun k => (path M p k).val)
    (fun k _ => (path M p k).isLt)
  have he' : path M p i = path M p j := Fin.ext he
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases hk : k < m
    · exact ⟨k, hk, rfl⟩
    · have e : path M p k = path M p (i + (k - j)) := by
        have e1 : k = j + (k - j) := by omega
        rw [e1, path_add M p j, ← he', ← path_add M p i]
        have e2 : j + (k - j) - j = k - j := by omega
        rw [e2]
      obtain ⟨k', hk', e'⟩ := ih (i + (k - j)) (by omega)
      exact ⟨k', hk', e.trans e'⟩

/-- A run that starts in a soaked-up state on a blank cell, with blank cells
    all the way to the right, halts within `m` steps if it halts. -/
theorem halts_soon {M : TM m n} {c : PConf m n} (hs : soak M m c.q = true)
    (hb : ∀ x, c.p ≤ x → c.f x = blank n) {T : Nat} (hT : HaltsAt M c T) : T < m := by
  have S : ∀ k, k ≤ T → (iter M k c).q = path M c.q k ∧ (iter M k c).p = c.p + k ∧
      ∀ x, c.p + k ≤ x → (iter M k c).f x = blank n := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, by show c.p = c.p + ((0 : Nat) : Int); omega, fun x hx => hb x (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hq, hp, hf⟩ := ih (by omega)
      have hnh := hT.before k (by omega)
      have hread : (iter M k c).f (iter M k c).p = blank n := hf _ (by omega)
      have hnh' : M.trans (path M c.q k) (blank n) ≠ .halt := by
        intro hh
        apply hnh
        show M.trans (iter M k c).q ((iter M k c).f (iter M k c).p) = .halt
        rw [hq, hread]
        exact hh
      obtain ⟨k', hk', e'⟩ := path_early M c.q k
      have hstep : ∃ w q', M.trans (path M c.q k) (blank n) = .step w .R q' := by
        rcases soak_path M m c.q hs k' hk' with h1 | h1
        · rw [← e'] at h1
          exact absurd h1 hnh'
        · rw [← e'] at h1
          exact h1
      obtain ⟨w, q', hM⟩ := hstep
      have hM' : M.trans (iter M k c).q ((iter M k c).f (iter M k c).p) = .step w .R q' := by
        rw [hq, hread]
        exact hM
      refine ⟨?_, ?_, ?_⟩
      · rw [path_succ_of_step hM]
        exact next_q_of_step hM'
      · have h1 : (iter M (k + 1) c).p = (iter M k c).p + Dir.R.delta := next_p_of_step hM'
        have h2 : Dir.R.delta = 1 := rfl
        rw [h1, h2, hp]
        omega
      · intro x hx
        have e : (iter M (k + 1) c).f x = (iter M k c).f x :=
          next_f_of_ne M (iter M k c) (by omega)
        rw [e]
        exact hf x (by omega)
  refine Decidable.byContradiction fun hcon => ?_
  obtain ⟨k', hk', e'⟩ := path_early M c.q T
  obtain ⟨hq, hp, hf⟩ := S T (Nat.le_refl T)
  obtain ⟨hq', hp', hf'⟩ := S k' (by omega)
  have hh : M.trans (iter M T c).q ((iter M T c).f (iter M T c).p) = .halt := hT.halt
  rw [hq, hf _ (by omega), e'] at hh
  refine hT.before k' (by omega) ?_
  show M.trans (iter M k' c).q ((iter M k' c).f (iter M k' c).p) = .halt
  rw [hq', hf' _ (by omega)]
  exact hh

/-- A run that halts and makes a move to the right onto a blank cell with
    blank cells beyond it halts within `m` steps of that move. -/
theorem after_exit {M : TM m n} (H : Soaks M) {c : PConf m n} {T : Nat} (hT : HaltsAt M c T)
    {e : Nat} (he : e + 1 ≤ T) (hmove : (iter M (e + 1) c).p = (iter M e c).p + 1)
    (hb : ∀ x, (iter M (e + 1) c).p ≤ x → (iter M (e + 1) c).f x = blank n) :
    T < e + 1 + m := by
  cases hM : M.trans (iter M e c).q ((iter M e c).f (iter M e c).p) with
  | halt => exact absurd hM (hT.before e (by omega))
  | step w d q' =>
    have hp : (iter M (e + 1) c).p = (iter M e c).p + d.delta := next_p_of_step hM
    cases d with
    | L =>
      have h2 : Dir.L.delta = -1 := rfl
      rw [h2] at hp
      omega
    | R =>
      have hq : (iter M (e + 1) c).q = q' := next_q_of_step hM
      have hs : soak M m (iter M (e + 1) c).q = true := by
        rw [hq]
        exact H _ _ _ _ hM
      have := halts_soon hs hb (hT.shift he)
      omega

/-! ## The time a halting run takes -/

/-- The cells a tape is given on: the head and the two lists. -/
def width (t : Tape n) : Nat :=
  t.left.length + 1 + t.right.length

/-- A machine both of whose sides soak up the head halts, if it halts, in
    fewer than `m · h · n ^ h + m` steps on a tape given on `h` cells. -/
theorem time_lt {M : TM m n} (hR : Soaks M) (hL : Soaks M.reflect) (q : Fin m) (t : Tape n)
    {T : Nat} (hT : HaltsAt M (PConf.ofTape q 0 t) T) :
    T < m * width t * n ^ width t + m := by
  have hin0 : -(t.left.length : Int) ≤ (PConf.ofTape q 0 t).p ∧
      (PConf.ofTape q 0 t).p < -(t.left.length : Int) + (width t : Nat) := by
    show -(t.left.length : Int) ≤ 0 ∧ (0 : Int) < -(t.left.length : Int) + (width t : Nat)
    unfold width
    constructor <;> omega
  by_cases hall : ∀ s, s ≤ T → -(t.left.length : Int) ≤ (iter M s (PConf.ofTape q 0 t)).p ∧
      (iter M s (PConf.ofTape q 0 t)).p < -(t.left.length : Int) + (width t : Nat)
  · have := inside_lt hT _ (width t) (Nat.le_refl T) hall
    omega
  · have hex : ∃ s, s ≤ T ∧ ¬ (-(t.left.length : Int) ≤ (iter M s (PConf.ofTape q 0 t)).p ∧
        (iter M s (PConf.ofTape q 0 t)).p < -(t.left.length : Int) + (width t : Nat)) :=
      Decidable.byContradiction fun hno => hall fun s hs =>
        Decidable.byContradiction fun hbad => hno ⟨s, hs, hbad⟩
    obtain ⟨e1, ⟨he1, hout⟩, hfirst⟩ := exists_first hex
    clear hex
    cases e1 with
    | zero => exact absurd hin0 hout
    | succ e =>
      replace hout := Decidable.not_and_iff_not_or_not.mp hout
      have hbefore : ∀ s, s ≤ e → -(t.left.length : Int) ≤ (iter M s (PConf.ofTape q 0 t)).p ∧
          (iter M s (PConf.ofTape q 0 t)).p < -(t.left.length : Int) + (width t : Nat) :=
        fun s hs => Decidable.byContradiction fun hbad => hfirst s (by omega) ⟨by omega, hbad⟩
      have hN := inside_lt hT _ (width t) (show e ≤ T by omega) hbefore
      have hpe := hbefore e (Nat.le_refl e)
      have hstep : (iter M (e + 1) (PConf.ofTape q 0 t)).p = (iter M e (PConf.ofTape q 0 t)).p ∨
          (iter M (e + 1) (PConf.ofTape q 0 t)).p = (iter M e (PConf.ofTape q 0 t)).p - 1 ∨
          (iter M (e + 1) (PConf.ofTape q 0 t)).p = (iter M e (PConf.ofTape q 0 t)).p + 1 :=
        next_p M (iter M e (PConf.ofTape q 0 t))
      have hsame := outside_same M (PConf.ofTape q 0 t) (-(t.left.length : Int)) (width t) (e + 1)
        (fun s hs => hbefore s (by omega))
      have hw : (width t : Nat) = t.left.length + 1 + t.right.length := rfl
      by_cases hright : -(t.left.length : Int) + (width t : Nat) ≤
          (iter M (e + 1) (PConf.ofTape q 0 t)).p
      · -- Off to the right.
        have := after_exit hR hT he1 (by omega) (fun x hx => by
          rw [hsame x (Or.inr (by omega))]
          exact t.cell_right 0 x (by omega))
        omega
      · -- Off to the left: the mirror image goes off to the right.
        have hl : (iter M (e + 1) (PConf.ofTape q 0 t)).p < -(t.left.length : Int) := by omega
        have hrefl : ∀ s, (iter M.reflect s (PConf.ofTape q 0 t).reflect).p =
            -(iter M s (PConf.ofTape q 0 t)).p := fun s => by rw [iter_reflect]; rfl
        have := after_exit hL hT.reflect he1 (by rw [hrefl, hrefl]; omega) (fun x hx => by
          rw [hrefl] at hx
          rw [iter_reflect]
          show (iter M (e + 1) (PConf.ofTape q 0 t)).f (-x) = blank n
          rw [hsame (-x) (Or.inl (by omega))]
          exact t.cell_left 0 (-x) (by omega))
        omega

/-! ## The decider and the family -/

/-- Run the machine for as long as a halting run can last. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  (run M (m * width t * n ^ width t + m) (.running q t)).isHalted

/-- Halting is decidable for every machine both of whose sides soak up the
    head. -/
theorem machineDecidedBy (M : TM m n) (h : (soaksB M && soaksB M.reflect) = true) :
    MachineDecidedBy M (decide M) := by
  rw [Bool.and_eq_true] at h
  intro q t
  constructor
  · intro hd
    exact ⟨_, hd⟩
  · rintro ⟨k, hk⟩
    obtain ⟨T, hT1, hT2⟩ := exists_first (PConf.halting_of_run M k q t 0 hk)
    have hT : HaltsAt M (PConf.ofTape q 0 t) T := ⟨hT1, hT2⟩
    have hlt := time_lt (soaks_of_check M h.1) (soaks_of_check M.reflect h.2) q t hT
    exact isHalted_run_mono M (by omega) (PConf.run_of_halting M T q t 0 hT1)

/-- The machines both of whose sides soak up the head. -/
def family : Family m n where
  test M := soaksB M && soaksB M.reflect
  decide := decide
  sound := machineDecidedBy

end Absorb

end Utmost
