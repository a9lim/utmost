import Utmost.Symmetry
import Utmost.Pigeonhole
import Utmost.Family
import Utmost.Frontier
import Utmost.Position

/-!
# Machines that write one symbol

If every instruction writes the same symbol `a`, the cells the head has
visited form one solid block of `a`, the *ink*, with the head inside it or on
the cell at one of its ends. This file decides halting for these machines,
for any number of states and symbols.

**Inside the ink.** There the head reads only `a`, so what it does depends on
the state and on how many cells of ink are on each side, `i` on the left and
`k` on the right. `walk M a f q i k` follows it for `f` steps: it halts, or
steps off the ink at one end (`.exitL`, `.exitR`), or is still inside
(`.more`). If it ends at all it ends within `m · (i + k + 1)` steps
(`walk_fuel`), so `res`, the walk with that fuel, is what happens.

**The traversal lemma** (`res_add`, `res_sim`). For `m ≤ k + 1`,
`res q i (k + m!) = res q i k`, and the same on the left. A walk that leaves
on the right is cut at its first arrivals one cell further right (`Chain`):
states `s 0 = q, s 1, …` with the head going from `s h`, on the last cell of
ink, to `s (h + 1)` on the cell after it. Such a passage, once it succeeds,
succeeds with more room on the left (`endsR_left`), so the next state is a
function of the last. Two of `s 0, …, s m` are equal, `d` apart, and from the
first of them on the sequence has period `d` (`chain_periodic`) and can be
made `d` longer (`chain_pump`). `d` divides `m!`. A walk that ends in another
way, or not at all, does the same with more room on the right (`walk_room`).

**Exits.** An `Exit` is a configuration with the head on a cell that holds
`h`, `i` cells of ink on its left and `k` on its right, and beyond the ink
what is left, `U` and `V`, of the two halves the tape started with. The
start is one, with no ink, and after it the head is on such a cell exactly
when it has stepped off the ink, where `i = 0` or `k = 0`. `hop` computes
the next one: the instruction on `h` halts, or moves on to a cell not yet
visited, or moves into the ink, where `res` says whether the head halts,
stays for ever, or comes out and at which end (`hop_halt`, `hop_loop`,
`hop_next`). Every exit has one more cell of ink than the one before
(`hop_shape`).

**The bound.** Call two exits similar (`ESim`) if they agree in state,
symbol, `U` and `V`, and each of `i`, `k` is equal in both or at least `m`
in both and congruent modulo `m!`. Similar exits have similar successors
(`hop_sim`). The exits number `m`, `m + m!`, `m + 2 · m!`, … have ink
congruent modulo `m!`, so among `N + 1` of them, `N = 2 m n (|L| + 1)(|R| + 1)`,
two are similar, the `a`-th and the `b`-th exit, `a < b`. If the last exit of
a halting run were the `e`-th with `e ≥ b`, the exit `e - b` after the `a`-th
would be similar to it and halt as well; but it comes before the last
(`go_bound`). So the last exit of a halting run has a number below
`m + N · m!`, and the decider follows that many.

**The hand argument** (`decidability/targets/4x2-structure.md`, 3.3) says
that the state and side on leaving and the length modulo a suitable `K`
determine the next such pair. Two things are needed for that to be true and
are added here: the ink must be at least `m` cells long (a walk can cross a
short block and yet halt or turn back inside a longer one of the same length
modulo `K`), and the symbol under the head and what is left of the input on
each side are part of the state until the input is used up. `K` is `m!`.

- `OneInk.Ink M a` is the hypothesis, `firstWrite` finds `a` and `inkB`
  checks it.
- `OneInk.decideInk` is the decider and `machineDecidedBy_ink` its
  correctness; `OneInk.family` is the family. The test is that of
  `examples/structure.rs`: there is an instruction that moves, the first one
  writes a non-blank symbol, and all of them write that symbol. The theorem
  does not need the symbol to be non-blank.
-/

namespace Utmost

namespace OneInk

variable {m n : Nat}

/-! ## The walk inside the ink -/

/-- How a walk inside the ink ends. -/
inductive W (m : Nat) where
  /-- On a halting instruction. -/
  | halt
  /-- By a move off the left end, into state `q`. -/
  | exitL (q : Fin m)
  /-- By a move off the right end, into state `q`. -/
  | exitR (q : Fin m)
  /-- Not within the steps it was given. -/
  | more

/-- Follow state `q` on a cell of ink with `i` cells of ink on its left and
    `k` on its right, for up to `f` steps. -/
def walk (M : TM m n) (a : Fin n) : Nat → Fin m → Nat → Nat → W m
  | 0, _, _, _ => .more
  | f + 1, q, i, k =>
    match M.trans q a with
    | .halt => .halt
    | .step _ .R q' =>
      match k with
      | 0 => .exitR q'
      | k' + 1 => walk M a f q' (i + 1) k'
    | .step _ .L q' =>
      match i with
      | 0 => .exitL q'
      | i' + 1 => walk M a f q' i' (k + 1)

theorem walk_halt {M : TM m n} {a : Fin n} {q : Fin m} (h : M.trans q a = .halt)
    (f i k : Nat) : walk M a (f + 1) q i k = .halt := by
  simp only [walk, h]

theorem walk_R0 {M : TM m n} {a w : Fin n} {q q' : Fin m} (h : M.trans q a = .step w .R q')
    (f i : Nat) : walk M a (f + 1) q i 0 = .exitR q' := by
  simp only [walk, h]

theorem walk_R {M : TM m n} {a w : Fin n} {q q' : Fin m} (h : M.trans q a = .step w .R q')
    (f i k : Nat) : walk M a (f + 1) q i (k + 1) = walk M a f q' (i + 1) k := by
  simp only [walk, h]

theorem walk_L0 {M : TM m n} {a w : Fin n} {q q' : Fin m} (h : M.trans q a = .step w .L q')
    (f k : Nat) : walk M a (f + 1) q 0 k = .exitL q' := by
  simp only [walk, h]

theorem walk_L {M : TM m n} {a w : Fin n} {q q' : Fin m} (h : M.trans q a = .step w .L q')
    (f i k : Nat) : walk M a (f + 1) q (i + 1) k = walk M a f q' i (k + 1) := by
  simp only [walk, h]

/-- A walk that has ended does not change with more steps. -/
theorem walk_mono (M : TM m n) (a : Fin n) :
    ∀ (f : Nat) (q : Fin m) (i k : Nat), walk M a f q i k ≠ .more →
      walk M a (f + 1) q i k = walk M a f q i k
  | 0, _, _, _, h => absurd rfl h
  | f + 1, q, i, k, h => by
    cases hM : M.trans q a with
    | halt => rw [walk_halt hM, walk_halt hM]
    | step w d q' =>
      cases d with
      | R =>
        cases k with
        | zero => rw [walk_R0 hM, walk_R0 hM]
        | succ k =>
          rw [walk_R hM] at h
          rw [walk_R hM, walk_R hM]
          exact walk_mono M a f q' (i + 1) k h
      | L =>
        cases i with
        | zero => rw [walk_L0 hM, walk_L0 hM]
        | succ i =>
          rw [walk_L hM] at h
          rw [walk_L hM, walk_L hM]
          exact walk_mono M a f q' i (k + 1) h

theorem walk_mono_add (M : TM m n) (a : Fin n) {f : Nat} {q : Fin m} {i k : Nat}
    (h : walk M a f q i k ≠ .more) : ∀ f', walk M a (f + f') q i k = walk M a f q i k
  | 0 => rfl
  | f' + 1 => by
    have ih := walk_mono_add M a h f'
    have h' : walk M a (f + f') q i k ≠ .more := by rw [ih]; exact h
    show walk M a (f + f' + 1) q i k = _
    rw [walk_mono M a _ q i k h', ih]

/-- Two walks from the same place that have both ended ended the same way. -/
theorem walk_agree (M : TM m n) (a : Fin n) {f1 f2 : Nat} {q : Fin m} {i k : Nat}
    (h1 : walk M a f1 q i k ≠ .more) (h2 : walk M a f2 q i k ≠ .more) :
    walk M a f1 q i k = walk M a f2 q i k := by
  rw [← walk_mono_add M a h1 f2, ← walk_mono_add M a h2 f1, Nat.add_comm]

/-- A walk that does not leave on the right does the same with more ink on
    the right. -/
theorem walk_room (M : TM m n) (a : Fin n) :
    ∀ (f : Nat) (q : Fin m) (i k0 : Nat) (r : W m), walk M a f q i k0 = r →
      (∀ q1, r ≠ .exitR q1) → ∀ k, walk M a f q i (k0 + k) = r
  | 0, _, _, _, _, h, _, _ => h
  | f + 1, q, i, k0, r, h, hr, k => by
    cases hM : M.trans q a with
    | halt =>
      rw [walk_halt hM] at h
      rw [walk_halt hM]
      exact h
    | step w d q' =>
      cases d with
      | R =>
        cases k0 with
        | zero =>
          rw [walk_R0 hM] at h
          exact absurd h.symm (hr q')
        | succ k0 =>
          rw [walk_R hM] at h
          rw [show k0 + 1 + k = (k0 + k) + 1 by omega, walk_R hM]
          exact walk_room M a f q' (i + 1) k0 r h hr k
      | L =>
        cases i with
        | zero =>
          rw [walk_L0 hM] at h
          rw [walk_L0 hM]
          exact h
        | succ i =>
          rw [walk_L hM] at h
          rw [walk_L hM, show k0 + k + 1 = k0 + 1 + k by omega]
          exact walk_room M a f q' i (k0 + 1) r h hr k

/-- A walk that does not leave on the left does the same with more ink on
    the left. -/
theorem walk_room_left (M : TM m n) (a : Fin n) :
    ∀ (f : Nat) (q : Fin m) (i0 k : Nat) (r : W m), walk M a f q i0 k = r →
      (∀ q1, r ≠ .exitL q1) → ∀ i, walk M a f q (i0 + i) k = r
  | 0, _, _, _, _, h, _, _ => h
  | f + 1, q, i0, k, r, h, hr, i => by
    cases hM : M.trans q a with
    | halt =>
      rw [walk_halt hM] at h
      rw [walk_halt hM]
      exact h
    | step w d q' =>
      cases d with
      | L =>
        cases i0 with
        | zero =>
          rw [walk_L0 hM] at h
          exact absurd h.symm (hr q')
        | succ i0 =>
          rw [walk_L hM] at h
          rw [show i0 + 1 + i = (i0 + i) + 1 by omega, walk_L hM]
          exact walk_room_left M a f q' i0 (k + 1) r h hr i
      | R =>
        cases k with
        | zero =>
          rw [walk_R0 hM] at h
          rw [walk_R0 hM]
          exact h
        | succ k =>
          rw [walk_R hM] at h
          rw [walk_R hM, show i0 + i + 1 = i0 + 1 + i by omega]
          exact walk_room_left M a f q' (i0 + 1) k r h hr i

/-- A walk that leaves on the right, given more ink on the right, goes on
    from the cell it left for. -/
theorem walk_through (M : TM m n) (a : Fin n) :
    ∀ (f : Nat) (q : Fin m) (i k0 : Nat) (q1 : Fin m), walk M a f q i k0 = .exitR q1 →
      ∀ k, ∃ t, ∀ f', walk M a (t + f') q i (k0 + k + 1) = walk M a f' q1 (i + k0 + 1) k
  | 0, _, _, _, _, h, _ => nomatch h
  | f + 1, q, i, k0, q1, h, k => by
    cases hM : M.trans q a with
    | halt =>
      rw [walk_halt hM] at h
      exact nomatch h
    | step w d q' =>
      cases d with
      | R =>
        cases k0 with
        | zero =>
          rw [walk_R0 hM] at h
          injection h with e
          subst e
          refine ⟨1, fun f' => ?_⟩
          rw [show 1 + f' = f' + 1 by omega, show 0 + k + 1 = k + 1 by omega, walk_R hM]
        | succ k0 =>
          rw [walk_R hM] at h
          obtain ⟨t, ht⟩ := walk_through M a f q' (i + 1) k0 q1 h k
          refine ⟨t + 1, fun f' => ?_⟩
          rw [show t + 1 + f' = (t + f') + 1 by omega,
            show k0 + 1 + k + 1 = (k0 + k + 1) + 1 by omega, walk_R hM, ht f',
            show i + 1 + k0 + 1 = i + (k0 + 1) + 1 by omega]
      | L =>
        cases i with
        | zero =>
          rw [walk_L0 hM] at h
          exact nomatch h
        | succ i =>
          rw [walk_L hM] at h
          obtain ⟨t, ht⟩ := walk_through M a f q' i (k0 + 1) q1 h k
          refine ⟨t + 1, fun f' => ?_⟩
          rw [show t + 1 + f' = (t + f') + 1 by omega, walk_L hM,
            show k0 + k + 1 + 1 = k0 + 1 + k + 1 by omega, ht f',
            show i + (k0 + 1) + 1 = i + 1 + k0 + 1 by omega]

/-! ## The mirror image -/

/-- The same end, seen in the mirror. -/
def W.swap : W m → W m
  | .halt => .halt
  | .exitL q => .exitR q
  | .exitR q => .exitL q
  | .more => .more

theorem W.swap_swap (r : W m) : r.swap.swap = r := by
  cases r <;> rfl

/-- The walk of the mirror image is the mirror image of the walk. -/
theorem walk_reflect (M : TM m n) (a : Fin n) :
    ∀ (f : Nat) (q : Fin m) (i k : Nat), walk M.reflect a f q k i = (walk M a f q i k).swap
  | 0, _, _, _ => rfl
  | f + 1, q, i, k => by
    cases hM : M.trans q a with
    | halt =>
      have hR : M.reflect.trans q a = .halt := by simp only [TM.reflect, hM]
      rw [walk_halt hR, walk_halt hM]
      rfl
    | step w d q' =>
      cases d with
      | R =>
        have hR : M.reflect.trans q a = .step w .L q' := by simp only [TM.reflect, hM, Dir.flip]
        cases k with
        | zero =>
          rw [walk_L0 hR, walk_R0 hM]
          rfl
        | succ k =>
          rw [walk_L hR, walk_R hM]
          exact walk_reflect M a f q' (i + 1) k
      | L =>
        have hR : M.reflect.trans q a = .step w .R q' := by simp only [TM.reflect, hM, Dir.flip]
        cases i with
        | zero =>
          rw [walk_R0 hR, walk_L0 hM]
          rfl
        | succ i =>
          rw [walk_R hR, walk_L hM]
          exact walk_reflect M a f q' i (k + 1)

/-! ## How long a walk can last -/

/-- An orbit whose states have different codes below `N` ends within `N`
    steps if it ends at all. -/
theorem iter_bound_code {α : Type} (g : α → Option α) (S : α → Prop) (code : α → Nat) (N : Nat)
    (hS : ∀ s s', S s → g s = some s' → S s') (hlt : ∀ s, S s → code s < N)
    (hinj : ∀ s s', S s → S s' → code s = code s' → s = s') (s : α) (h0 : S s)
    (hend : ∃ k, Orbit.iter g k s = none) : Orbit.iter g N s = none := by
  have hinv : ∀ (t : Nat) (s x : α), S s → Orbit.iter g t s = some x → S x := by
    intro t
    induction t with
    | zero =>
      intro s x hs h
      injection h with e
      exact e ▸ hs
    | succ t ih =>
      intro s x hs h
      cases hg : g s with
      | none => simp only [Orbit.iter, hg] at h; exact nomatch h
      | some s' =>
        simp only [Orbit.iter, hg] at h
        exact ih s' x (hS s s' hs hg) h
  cases hN : Orbit.iter g N s with
  | none => rfl
  | some xN =>
    exfalso
    have hsome : ∀ t, t ≤ N → ∃ x, Orbit.iter g t s = some x := by
      intro t ht
      cases hi : Orbit.iter g t s with
      | none =>
        have := Orbit.iter_none_add g hi (N - t)
        rw [show t + (N - t) = N by omega, hN] at this
        exact nomatch this
      | some x => exact ⟨x, rfl⟩
    obtain ⟨t1, t2, h12, h2N, he⟩ := exists_repeat_nat N
      (fun t => match Orbit.iter g t s with | some x => code x | none => 0)
      (fun t ht => by
        obtain ⟨x, hx⟩ := hsome t ht
        simp only [hx]
        exact hlt x (hinv t s x h0 hx))
    obtain ⟨x1, hx1⟩ := hsome t1 (by omega)
    obtain ⟨x2, hx2⟩ := hsome t2 h2N
    simp only [hx1, hx2] at he
    have e12 : x1 = x2 := hinj x1 x2 (hinv t1 s x1 h0 hx1) (hinv t2 s x2 h0 hx2) he
    have hcyc : Orbit.iter g (t2 - t1) x1 = some x1 := by
      have := Orbit.iter_add g t1 (t2 - t1) s
      rw [show t1 + (t2 - t1) = t2 by omega, hx2, hx1, ← e12] at this
      exact this.symm
    obtain ⟨k, hk⟩ := hend
    have h1 := Orbit.iter_none_add g hk t1
    have h2 := Orbit.iter_add g t1 k s
    rw [Nat.add_comm t1 k, h1, hx1] at h2
    exact Orbit.iter_ne_none_of_cycle g (show 0 < t2 - t1 by omega) hcyc k h2.symm

/-- One step of the walk as a partial map on (state, ink on the left, ink on
    the right). -/
def wstep (M : TM m n) (a : Fin n) (x : Fin m × Nat × Nat) : Option (Fin m × Nat × Nat) :=
  match M.trans x.1 a with
  | .halt => none
  | .step _ .R q' =>
    match x.2.2 with
    | 0 => none
    | k + 1 => some (q', x.2.1 + 1, k)
  | .step _ .L q' =>
    match x.2.1 with
    | 0 => none
    | i + 1 => some (q', i, x.2.2 + 1)

theorem iter_succ_some {α : Type} {g : α → Option α} {s s' : α} (h : g s = some s') (k : Nat) :
    Orbit.iter g (k + 1) s = Orbit.iter g k s' := by
  simp only [Orbit.iter, h]

theorem iter_succ_none {α : Type} {g : α → Option α} {s : α} (h : g s = none) (k : Nat) :
    Orbit.iter g (k + 1) s = none := by
  simp only [Orbit.iter, h]

/-- The walk is still inside exactly when its orbit has not ended. -/
theorem walk_more_iff (M : TM m n) (a : Fin n) :
    ∀ (f : Nat) (q : Fin m) (i k : Nat),
      walk M a f q i k = .more ↔ Orbit.iter (wstep M a) f (q, i, k) ≠ none
  | 0, _, _, _ => ⟨fun _ => Option.some_ne_none _, fun _ => rfl⟩
  | f + 1, q, i, k => by
    cases hM : M.trans q a with
    | halt =>
      have hw : wstep M a (q, i, k) = none := by simp only [wstep, hM]
      rw [walk_halt hM, iter_succ_none hw]
      exact ⟨fun h => (nomatch h), fun h => absurd rfl h⟩
    | step w d q' =>
      cases d with
      | R =>
        cases k with
        | zero =>
          have hw : wstep M a (q, i, 0) = none := by simp only [wstep, hM]
          rw [walk_R0 hM, iter_succ_none hw]
          exact ⟨fun h => (nomatch h), fun h => absurd rfl h⟩
        | succ k =>
          have hw : wstep M a (q, i, k + 1) = some (q', i + 1, k) := by simp only [wstep, hM]
          rw [walk_R hM, iter_succ_some hw]
          exact walk_more_iff M a f q' (i + 1) k
      | L =>
        cases i with
        | zero =>
          have hw : wstep M a (q, 0, k) = none := by simp only [wstep, hM]
          rw [walk_L0 hM, iter_succ_none hw]
          exact ⟨fun h => (nomatch h), fun h => absurd rfl h⟩
        | succ i =>
          have hw : wstep M a (q, i + 1, k) = some (q', i, k + 1) := by simp only [wstep, hM]
          rw [walk_L hM, iter_succ_some hw]
          exact walk_more_iff M a f q' i (k + 1)

theorem wstep_total (M : TM m n) (a : Fin n) (x x' : Fin m × Nat × Nat)
    (h : wstep M a x = some x') : x'.2.1 + x'.2.2 = x.2.1 + x.2.2 := by
  obtain ⟨q, i, k⟩ := x
  cases hM : M.trans q a with
  | halt => simp only [wstep, hM] at h; exact nomatch h
  | step w d q' =>
    cases d with
    | R =>
      cases k with
      | zero => simp only [wstep, hM] at h; exact nomatch h
      | succ k =>
        simp only [wstep, hM] at h
        injection h with e
        subst e
        show i + 1 + k = i + (k + 1)
        omega
    | L =>
      cases i with
      | zero => simp only [wstep, hM] at h; exact nomatch h
      | succ i =>
        simp only [wstep, hM] at h
        injection h with e
        subst e
        show i + (k + 1) = i + 1 + k
        omega

/-- A walk that ends at all ends within `m · (i + k + 1)` steps: a state and
    a place that come back come back for ever. -/
theorem walk_fuel (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat)
    (h : ∃ f, walk M a f q i k ≠ .more) : walk M a (m * (i + k + 1)) q i k ≠ .more := by
  intro hmore
  refine (walk_more_iff M a _ q i k).1 hmore ?_
  refine iter_bound_code (wstep M a) (fun x => x.2.1 + x.2.2 = i + k)
    (fun x => x.1.val + m * x.2.1) (m * (i + k + 1)) ?_ ?_ ?_ (q, i, k) rfl ?_
  · intro s s' hs hg
    exact (wstep_total M a s s' hg).trans hs
  · intro s hs
    have h1 : m * (s.2.1 + 1) ≤ m * (i + k + 1) := Nat.mul_le_mul_left m (by omega)
    have h2 := s.1.isLt
    rw [Nat.mul_succ] at h1
    show s.1.val + m * s.2.1 < m * (i + k + 1)
    omega
  · intro s s' hs hs' e
    have e' : s.1.val + m * s.2.1 = s'.1.val + m * s'.2.1 := e
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) s.1.isLt
    have eq : s.1.val = s'.1.val := by
      have := congrArg (· % m) e'
      simp only [Nat.add_mul_mod_self_left] at this
      rw [Nat.mod_eq_of_lt s.1.isLt, Nat.mod_eq_of_lt s'.1.isLt] at this
      exact this
    have ei : s.2.1 = s'.2.1 := by
      have := congrArg (· / m) e'
      simp only [Nat.add_mul_div_left _ _ hm] at this
      rw [Nat.div_eq_of_lt s.1.isLt, Nat.div_eq_of_lt s'.1.isLt] at this
      omega
    have ek : s.2.2 = s'.2.2 := by
      have a1 : s.2.1 + s.2.2 = i + k := hs
      have a2 : s'.2.1 + s'.2.2 = i + k := hs'
      omega
    obtain ⟨sq, si, sk⟩ := s
    obtain ⟨sq', si', sk'⟩ := s'
    simp only at eq ei ek
    rw [Fin.ext eq, ei, ek]
  · obtain ⟨f, hf⟩ := h
    refine ⟨f, ?_⟩
    cases hi : Orbit.iter (wstep M a) f (q, i, k) with
    | none => rfl
    | some x =>
      exact absurd ((walk_more_iff M a f q i k).2 (by rw [hi]; exact Option.some_ne_none x)) hf

/-- What the walk comes to. -/
def res (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat) : W m :=
  walk M a (m * (i + k + 1)) q i k

theorem res_of_walk {M : TM m n} {a : Fin n} {q : Fin m} {i k f : Nat} {r : W m}
    (h : walk M a f q i k = r) (hr : r ≠ .more) : res M a q i k = r := by
  have h1 : walk M a f q i k ≠ .more := by rw [h]; exact hr
  have h2 := walk_fuel M a q i k ⟨f, h1⟩
  exact (walk_agree M a h2 h1).trans h

theorem walk_of_res_more {M : TM m n} {a : Fin n} {q : Fin m} {i k : Nat}
    (h : res M a q i k = .more) (f : Nat) : walk M a f q i k = .more := by
  cases hw : walk M a f q i k with
  | more => rfl
  | halt => exact absurd h (walk_fuel M a q i k ⟨f, by rw [hw]; exact fun e => nomatch e⟩)
  | exitL r => exact absurd h (walk_fuel M a q i k ⟨f, by rw [hw]; exact fun e => nomatch e⟩)
  | exitR r => exact absurd h (walk_fuel M a q i k ⟨f, by rw [hw]; exact fun e => nomatch e⟩)

theorem res_reflect (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat) :
    res M.reflect a q k i = (res M a q i k).swap := by
  unfold res
  rw [Nat.add_comm k i]
  exact walk_reflect M a _ q i k

/-! ## The traversal lemma -/

theorem walk_through0 {M : TM m n} {a : Fin n} {f : Nat} {q q1 : Fin m} {i : Nat}
    (h : walk M a f q i 0 = .exitR q1) (k : Nat) :
    ∃ t, ∀ f', walk M a (t + f') q i (k + 1) = walk M a f' q1 (i + 1) k := by
  obtain ⟨t, ht⟩ := walk_through M a f q i 0 q1 h k
  refine ⟨t, fun f' => ?_⟩
  have e := ht f'
  rw [Nat.zero_add] at e
  exact e

/-- A walk that leaves on the right first comes to the cell after `k0` more,
    and goes on from there. -/
theorem walk_split (M : TM m n) (a : Fin n) :
    ∀ (f : Nat) (q : Fin m) (i k0 k : Nat) (q1 : Fin m),
      walk M a f q i (k0 + k + 1) = .exitR q1 →
      ∃ q2, (∃ f0, walk M a f0 q i k0 = .exitR q2) ∧
        ∃ f1, walk M a f1 q2 (i + k0 + 1) k = .exitR q1
  | 0, _, _, _, _, _, h => nomatch h
  | f + 1, q, i, k0, k, q1, h => by
    cases hM : M.trans q a with
    | halt =>
      rw [walk_halt hM] at h
      exact nomatch h
    | step w d q' =>
      cases d with
      | R =>
        rw [walk_R hM] at h
        cases k0 with
        | zero =>
          rw [Nat.zero_add] at h
          exact ⟨q', ⟨1, walk_R0 hM 0 i⟩, f, h⟩
        | succ k0 =>
          rw [show k0 + 1 + k = k0 + k + 1 by omega] at h
          obtain ⟨q2, ⟨f0, hf0⟩, f1, hf1⟩ := walk_split M a f q' (i + 1) k0 k q1 h
          refine ⟨q2, ⟨f0 + 1, ?_⟩, f1, ?_⟩
          · rw [walk_R hM]
            exact hf0
          · rw [show i + (k0 + 1) + 1 = i + 1 + k0 + 1 by omega]
            exact hf1
      | L =>
        cases i with
        | zero =>
          rw [walk_L0 hM] at h
          exact nomatch h
        | succ i =>
          rw [walk_L hM, show k0 + k + 1 + 1 = (k0 + 1) + k + 1 by omega] at h
          obtain ⟨q2, ⟨f0, hf0⟩, f1, hf1⟩ := walk_split M a f q' i (k0 + 1) k q1 h
          refine ⟨q2, ⟨f0 + 1, ?_⟩, f1, ?_⟩
          · rw [walk_L hM]
            exact hf0
          · rw [show i + 1 + k0 + 1 = i + (k0 + 1) + 1 by omega]
            exact hf1

/-- State `q` on the last cell of ink, with `i` cells of ink behind it, comes
    to the cell after it in state `q'`. -/
def EndsR (M : TM m n) (a : Fin n) (q : Fin m) (i : Nat) (q' : Fin m) : Prop :=
  ∃ f, walk M a f q i 0 = .exitR q'

/-- A passage that succeeds, succeeds with more ink behind it. -/
theorem endsR_left {M : TM m n} {a : Fin n} {q q' : Fin m} {i : Nat} (h : EndsR M a q i q')
    (j : Nat) : EndsR M a q (i + j) q' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, walk_room_left M a f q i 0 _ hf (fun _ e => nomatch e) j⟩

theorem endsR_det {M : TM m n} {a : Fin n} {q q1 q2 : Fin m} {i : Nat} (h1 : EndsR M a q i q1)
    (h2 : EndsR M a q i q2) : q1 = q2 := by
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f2, hf2⟩ := h2
  have e := walk_agree M a (f1 := f1) (f2 := f2) (q := q) (i := i) (k := 0)
    (by rw [hf1]; exact fun e => nomatch e) (by rw [hf2]; exact fun e => nomatch e)
  rw [hf1, hf2] at e
  injection e

theorem walk_split0 {M : TM m n} {a : Fin n} {f : Nat} {q q1 : Fin m} {i k : Nat}
    (h : walk M a f q i (k + 1) = .exitR q1) :
    ∃ q2, EndsR M a q i q2 ∧ ∃ f1, walk M a f1 q2 (i + 1) k = .exitR q1 := by
  rw [show k + 1 = 0 + k + 1 by omega] at h
  exact walk_split M a f q i 0 k q1 h

/-- The states `s 0, …, s (k + 1)` in which the head first comes to each cell
    to the right of where it started. -/
def Chain (M : TM m n) (a : Fin n) (i k : Nat) (s : Nat → Fin m) : Prop :=
  ∀ h, h ≤ k → EndsR M a (s h) (i + h) (s (h + 1))

theorem chain_walk (M : TM m n) (a : Fin n) :
    ∀ (k i : Nat) (s : Nat → Fin m), Chain M a i k s →
      ∃ f, walk M a f (s 0) i k = .exitR (s (k + 1))
  | 0, _, _, h => h 0 (Nat.le_refl 0)
  | k + 1, i, s, h => by
    obtain ⟨f0, hf0⟩ := h 0 (Nat.zero_le _)
    have hf0' : walk M a f0 (s 0) i 0 = .exitR (s 1) := hf0
    obtain ⟨t, ht⟩ := walk_through0 hf0' k
    obtain ⟨f1, hf1⟩ := chain_walk M a k (i + 1) (fun j => s (j + 1)) (fun j hj => by
      have := h (j + 1) (by omega)
      rw [show i + (j + 1) = i + 1 + j by omega] at this
      exact this)
    exact ⟨t + f1, (ht f1).trans hf1⟩

theorem walk_chain (M : TM m n) (a : Fin n) :
    ∀ (k i : Nat) (q q1 : Fin m) (f : Nat), walk M a f q i k = .exitR q1 →
      ∃ s : Nat → Fin m, s 0 = q ∧ Chain M a i k s ∧ s (k + 1) = q1
  | 0, i, q, q1, f, h => by
    refine ⟨fun j => match j with | 0 => q | _ + 1 => q1, rfl, ?_, rfl⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨f, h⟩
  | k + 1, i, q, q1, f, h => by
    obtain ⟨q2, h2, f1, hf1⟩ := walk_split0 h
    obtain ⟨s, hs0, hs, hs1⟩ := walk_chain M a k (i + 1) q2 q1 f1 hf1
    refine ⟨fun j => match j with | 0 => q | j + 1 => s j, rfl, ?_, hs1⟩
    intro j hj
    cases j with
    | zero =>
      show EndsR M a q (i + 0) (s 0)
      rw [hs0]
      exact h2
    | succ j =>
      have := hs j (by omega)
      show EndsR M a (s j) (i + (j + 1)) (s (j + 1))
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact this

/-- Two equal states in the chain make it periodic from the first of them. -/
theorem chain_periodic {M : TM m n} {a : Fin n} {i k : Nat} {s : Nat → Fin m}
    (hs : Chain M a i k s) {x y : Nat} (hxy : x < y) (he : s x = s y) :
    ∀ j, x + j + (y - x) ≤ k + 1 → s (x + j + (y - x)) = s (x + j)
  | 0, _ => by
    rw [show x + 0 + (y - x) = y by omega]
    exact he.symm
  | j + 1, hj => by
    have ih := chain_periodic hs hxy he j (by omega)
    have p1 := hs (x + j) (by omega)
    have p2 := hs (x + j + (y - x)) (by omega)
    rw [ih] at p2
    have p1' := endsR_left p1 (y - x)
    rw [show i + (x + j) + (y - x) = i + (x + j + (y - x)) by omega] at p1'
    have e := endsR_det p2 p1'
    rw [show x + (j + 1) + (y - x) = x + j + (y - x) + 1 by omega]
    exact e

/-- A chain with two equal states can be made longer by the distance between
    them, and ends in the same state. -/
theorem chain_pump {M : TM m n} {a : Fin n} {i k : Nat} {s : Nat → Fin m}
    (hs : Chain M a i k s) {x y : Nat} (hxy : x < y) (hy : y ≤ k + 1) (he : s x = s y) :
    ∃ s' : Nat → Fin m, Chain M a i (k + (y - x)) s' ∧ (∀ j, j ≤ k + 1 → s' j = s j) ∧
      s' (k + (y - x) + 1) = s (k + 1) := by
  have hP : ∀ j, k + 1 ≤ j → j ≤ k + (y - x) + 1 →
      (if j ≤ k + 1 then s j else s (j - (y - x))) = s (j - (y - x)) := by
    intro j h1 h2
    by_cases hj : j ≤ k + 1
    · have hjk : j = k + 1 := by omega
      subst hjk
      rw [if_pos hj]
      have e := chain_periodic hs hxy he (k + 1 - (y - x) - x) (by omega)
      rw [show x + (k + 1 - (y - x) - x) + (y - x) = k + 1 by omega,
        show x + (k + 1 - (y - x) - x) = k + 1 - (y - x) by omega] at e
      exact e
    · rw [if_neg hj]
  refine ⟨fun j => if j ≤ k + 1 then s j else s (j - (y - x)), ?_, ?_, ?_⟩
  · intro j hj
    show EndsR M a (if j ≤ k + 1 then s j else s (j - (y - x))) (i + j)
      (if j + 1 ≤ k + 1 then s (j + 1) else s (j + 1 - (y - x)))
    by_cases hjk : j ≤ k
    · rw [if_pos (by omega), if_pos (by omega)]
      exact hs j hjk
    · rw [hP j (by omega) (by omega), hP (j + 1) (by omega) (by omega)]
      have p := endsR_left (hs (j - (y - x)) (by omega)) (y - x)
      rw [show i + (j - (y - x)) + (y - x) = i + j by omega,
        show j - (y - x) + 1 = j + 1 - (y - x) by omega] at p
      exact p
  · intro j hj
    show (if j ≤ k + 1 then s j else s (j - (y - x))) = s j
    rw [if_pos hj]
  · have e := hP (k + (y - x) + 1) (by omega) (Nat.le_refl _)
    exact e.trans (by rw [show k + (y - x) + 1 - (y - x) = k + 1 by omega])

theorem chain_pump_mul {M : TM m n} {a : Fin n} {i k : Nat} {s : Nat → Fin m}
    (hs : Chain M a i k s) {x y : Nat} (hxy : x < y) (hy : y ≤ k + 1) (he : s x = s y) :
    ∀ c, ∃ s' : Nat → Fin m, Chain M a i (k + c * (y - x)) s' ∧
      (∀ j, j ≤ k + 1 → s' j = s j) ∧ s' (k + c * (y - x) + 1) = s (k + 1)
  | 0 => ⟨s, by rw [Nat.zero_mul]; exact hs, fun _ _ => rfl, by rw [Nat.zero_mul]⟩
  | c + 1 => by
    obtain ⟨s1, h1, h2, h3⟩ := chain_pump_mul hs hxy hy he c
    have he1 : s1 x = s1 y := by
      rw [h2 x (by omega), h2 y hy]
      exact he
    have e : k + (c + 1) * (y - x) = k + c * (y - x) + (y - x) := by
      rw [Nat.succ_mul]
      omega
    obtain ⟨s2, g1, g2, g3⟩ := chain_pump h1 hxy (by omega) he1
    refine ⟨s2, ?_, ?_, ?_⟩
    · rw [e]
      exact g1
    · intro j hj
      rw [g2 j (by omega)]
      exact h2 j hj
    · rw [e, g3]
      exact h3

/-- The factorial, as a number every `d` from `1` to `m` divides. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_mul : ∀ (n d : Nat), 0 < d → d ≤ n → ∃ c, fact n = c * d
  | 0, d, h1, h2 => absurd h2 (by omega)
  | n + 1, d, h1, h2 => by
    by_cases h : d = n + 1
    · exact ⟨fact n, by rw [h]; exact Nat.mul_comm _ _⟩
    · obtain ⟨c, hc⟩ := fact_mul n d h1 (by omega)
      exact ⟨(n + 1) * c, by show (n + 1) * fact n = _; rw [hc, Nat.mul_assoc]⟩

/-- **The traversal lemma**, the case that matters: a walk that leaves on the
    right of at least `m - 1` cells of ink leaves in the same state when
    there are `m!` more. -/
theorem res_exitR_add (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat) (hk : m ≤ k + 1)
    {q1 : Fin m} (h : res M a q i k = .exitR q1) : res M a q i (k + fact m) = .exitR q1 := by
  obtain ⟨s, hs0, hs, hs1⟩ := walk_chain M a k i q q1 _ h
  obtain ⟨x, y, hxy, hy, he⟩ := exists_repeat s
  obtain ⟨c, hc⟩ := fact_mul m (y - x) (by omega) (by omega)
  obtain ⟨s', h1, h2, h3⟩ := chain_pump_mul hs hxy (by omega) he c
  obtain ⟨f, hf⟩ := chain_walk M a _ i s' h1
  rw [h2 0 (by omega), hs0, h3, hs1, ← hc] at hf
  exact res_of_walk hf (fun e => nomatch e)

/-- **The traversal lemma.** With at least `m - 1` cells of ink on the right,
    `m!` more change nothing. -/
theorem res_add (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat) (hk : m ≤ k + 1) :
    res M a q i (k + fact m) = res M a q i k := by
  cases hr : res M a q i k with
  | exitR q1 => exact res_exitR_add M a q i k hk hr
  | halt =>
    exact res_of_walk (walk_room M a _ q i k .halt hr (fun _ e => nomatch e) (fact m))
      (fun e => nomatch e)
  | exitL q1 =>
    exact res_of_walk (walk_room M a _ q i k (.exitL q1) hr (fun _ e => nomatch e) (fact m))
      (fun e => nomatch e)
  | more =>
    exact walk_room M a _ q i k .more (walk_of_res_more hr _) (fun _ e => nomatch e) (fact m)

theorem res_add_mul (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat) (hk : m ≤ k + 1) :
    ∀ c, res M a q i (k + c * fact m) = res M a q i k
  | 0 => by rw [Nat.zero_mul]; rfl
  | c + 1 => by
    rw [show k + (c + 1) * fact m = k + c * fact m + fact m by rw [Nat.succ_mul]; omega,
      res_add M a q i _ (by omega)]
    exact res_add_mul M a q i k hk c

theorem res_add_mul_left (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat) (hi : m ≤ i + 1)
    (c : Nat) : res M a q (i + c * fact m) k = res M a q i k := by
  have e1 := res_reflect M a q (i + c * fact m) k
  have e2 := res_reflect M a q i k
  rw [res_add_mul M.reflect a q k i hi c, e2] at e1
  have e3 := congrArg W.swap e1
  rw [W.swap_swap, W.swap_swap] at e3
  exact e3.symm

/-- The two lengths differ by multiples of `m!`. -/
def Cong (m x y : Nat) : Prop :=
  ∃ c c', x + c * fact m = y + c' * fact m

/-- Equal, or both at least `m - 1` and congruent. -/
def WSim (m x y : Nat) : Prop :=
  x = y ∨ (m ≤ x + 1 ∧ m ≤ y + 1 ∧ Cong m x y)

/-- The walk does not tell apart lengths of ink that are long and congruent. -/
theorem res_sim (M : TM m n) (a : Fin n) (q : Fin m) {i i' k k' : Nat} (hi : WSim m i i')
    (hk : WSim m k k') : res M a q i k = res M a q i' k' := by
  have h1 : res M a q i k = res M a q i k' := by
    cases hk with
    | inl e => rw [e]
    | inr h =>
      obtain ⟨c, c', e⟩ := h.2.2
      rw [← res_add_mul M a q i k h.1 c, e, res_add_mul M a q i k' h.2.1 c']
  have h2 : res M a q i k' = res M a q i' k' := by
    cases hi with
    | inl e => rw [e]
    | inr h =>
      obtain ⟨c, c', e⟩ := h.2.2
      rw [← res_add_mul_left M a q i k' h.1 c, e, res_add_mul_left M a q i' k' h.2.1 c']
  exact h1.trans h2

/-! ## Exits -/

/-- Every instruction of `M` that moves writes `a`. -/
def Ink (M : TM m n) (a : Fin n) : Prop :=
  ∀ q s w d q', M.trans q s = .step w d q' → w = a

/-- A configuration with the head on a cell that holds `h`, between `i` cells
    of ink on its left and `k` on its right, with `U` and `V` beyond the ink. -/
structure Exit (m n : Nat) where
  q : Fin m
  h : Fin n
  i : Nat
  k : Nat
  U : List (Fin n)
  V : List (Fin n)

/-- What comes after an exit. -/
inductive Res (m n : Nat) where
  /-- The machine halts before it leaves the ink again. -/
  | halt
  /-- The head stays inside the ink for ever. -/
  | loop
  /-- The next exit. -/
  | next (F : Exit m n)

variable [NeZero n]

/-- The head in state `q` on a cell of ink, `i` cells of ink on its left and
    `k` on its right, then `U` and `V`. -/
def cfg (a : Fin n) (q : Fin m) (i k : Nat) (U V : List (Fin n)) : Config m n :=
  .running q ⟨List.replicate i a ++ U, a, List.replicate k a ++ V⟩

/-- The configuration an exit stands for. -/
def Exit.cfg (a : Fin n) (E : Exit m n) : Config m n :=
  .running E.q ⟨List.replicate E.i a ++ E.U, E.h, List.replicate E.k a ++ E.V⟩

theorem step_halt {M : TM m n} {q : Fin m} {s : Fin n} (hM : M.trans q s = .halt)
    (l r : List (Fin n)) : step M (.running q ⟨l, s, r⟩) = .halted ⟨l, s, r⟩ :=
  step_running_halt (t := ⟨l, s, r⟩) hM

theorem step_R {M : TM m n} {q q' : Fin m} {s w : Fin n} (hM : M.trans q s = .step w .R q')
    (l r : List (Fin n)) :
    step M (.running q ⟨l, s, r⟩) = .running q' ⟨w :: l, r.headD (blank n), r.tail⟩ := by
  rw [step_running_step (t := ⟨l, s, r⟩) hM]
  exact congrArg (Config.running q') (Tape.moveRight_mk l w r)

theorem step_L {M : TM m n} {q q' : Fin m} {s w : Fin n} (hM : M.trans q s = .step w .L q')
    (l r : List (Fin n)) :
    step M (.running q ⟨l, s, r⟩) = .running q' ⟨l.tail, l.headD (blank n), w :: r⟩ := by
  rw [step_running_step (t := ⟨l, s, r⟩) hM]
  exact congrArg (Config.running q') (Tape.moveLeft_mk l w r)

theorem run_succ' (M : TM m n) (t : Nat) (c : Config m n) :
    run M (t + 1) c = run M t (step M c) :=
  rfl

/-- The walk is what the machine does inside the ink. -/
theorem walk_spec {M : TM m n} {a : Fin n} (hI : Ink M a) (U V : List (Fin n)) :
    ∀ (f : Nat) (q : Fin m) (i k : Nat),
      (walk M a f q i k = .halt → ∃ t, (run M t (cfg a q i k U V)).isHalted = true) ∧
      (∀ q', walk M a f q i k = .exitL q' → ∃ t, run M t (cfg a q i k U V) =
        .running q' ⟨U.tail, U.headD (blank n), List.replicate (i + k + 1) a ++ V⟩) ∧
      (∀ q', walk M a f q i k = .exitR q' → ∃ t, run M t (cfg a q i k U V) =
        .running q' ⟨List.replicate (i + k + 1) a ++ U, V.headD (blank n), V.tail⟩) ∧
      (walk M a f q i k = .more → ∃ q' i' k', run M f (cfg a q i k U V) = cfg a q' i' k' U V)
  | 0, q, i, k => ⟨fun e => (nomatch e), fun _ e => (nomatch e), fun _ e => (nomatch e),
      fun _ => ⟨q, i, k, rfl⟩⟩
  | f + 1, q, i, k => by
    cases hM : M.trans q a with
    | halt =>
      rw [walk_halt hM]
      refine ⟨fun _ => ⟨1, ?_⟩, fun _ e => (nomatch e), fun _ e => (nomatch e), fun e => nomatch e⟩
      show (step M (cfg a q i k U V)).isHalted = true
      rw [cfg, step_halt hM]
      rfl
    | step w d q' =>
      have hw : w = a := hI q a w d q' hM
      rw [hw] at hM
      cases d with
      | R =>
        cases k with
        | zero =>
          rw [walk_R0 hM]
          refine ⟨fun e => (nomatch e), fun _ e => (nomatch e), fun q1 e => ?_, fun e => nomatch e⟩
          injection e with e
          subst e
          refine ⟨1, ?_⟩
          show step M (cfg a q i 0 U V) = _
          exact step_R hM _ _
        | succ k =>
          rw [walk_R hM]
          have hs : step M (cfg a q i (k + 1) U V) = cfg a q' (i + 1) k U V := step_R hM _ _
          obtain ⟨h1, h2, h3, h4⟩ := walk_spec hI U V f q' (i + 1) k
          refine ⟨fun e => ?_, fun q1 e => ?_, fun q1 e => ?_, fun e => ?_⟩
          · obtain ⟨t, ht⟩ := h1 e
            exact ⟨t + 1, by rw [run_succ', hs]; exact ht⟩
          · obtain ⟨t, ht⟩ := h2 q1 e
            refine ⟨t + 1, ?_⟩
            rw [run_succ', hs, ht, show i + 1 + k + 1 = i + (k + 1) + 1 by omega]
          · obtain ⟨t, ht⟩ := h3 q1 e
            refine ⟨t + 1, ?_⟩
            rw [run_succ', hs, ht, show i + 1 + k + 1 = i + (k + 1) + 1 by omega]
          · obtain ⟨q2, i2, k2, ht⟩ := h4 e
            exact ⟨q2, i2, k2, by rw [run_succ', hs]; exact ht⟩
      | L =>
        cases i with
        | zero =>
          rw [walk_L0 hM]
          refine ⟨fun e => (nomatch e), fun q1 e => ?_, fun _ e => (nomatch e), fun e => nomatch e⟩
          injection e with e
          subst e
          refine ⟨1, ?_⟩
          rw [Nat.zero_add]
          show step M (cfg a q 0 k U V) = _
          exact step_L hM _ _
        | succ i =>
          rw [walk_L hM]
          have hs : step M (cfg a q (i + 1) k U V) = cfg a q' i (k + 1) U V := step_L hM _ _
          obtain ⟨h1, h2, h3, h4⟩ := walk_spec hI U V f q' i (k + 1)
          refine ⟨fun e => ?_, fun q1 e => ?_, fun q1 e => ?_, fun e => ?_⟩
          · obtain ⟨t, ht⟩ := h1 e
            exact ⟨t + 1, by rw [run_succ', hs]; exact ht⟩
          · obtain ⟨t, ht⟩ := h2 q1 e
            refine ⟨t + 1, ?_⟩
            rw [run_succ', hs, ht, show i + (k + 1) + 1 = i + 1 + k + 1 by omega]
          · obtain ⟨t, ht⟩ := h3 q1 e
            refine ⟨t + 1, ?_⟩
            rw [run_succ', hs, ht, show i + (k + 1) + 1 = i + 1 + k + 1 by omega]
          · obtain ⟨q2, i2, k2, ht⟩ := h4 e
            exact ⟨q2, i2, k2, by rw [run_succ', hs]; exact ht⟩

/-- What comes of entering the ink in state `q` with `i` cells of it on the
    left and `k` on the right. -/
def enter (M : TM m n) (a : Fin n) (q : Fin m) (i k : Nat) (U V : List (Fin n)) : Res m n :=
  match res M a q i k with
  | .halt => .halt
  | .more => .loop
  | .exitL q' => .next ⟨q', U.headD (blank n), 0, i + k + 1, U.tail, V⟩
  | .exitR q' => .next ⟨q', V.headD (blank n), i + k + 1, 0, U, V.tail⟩

/-- From one exit to the next: the instruction on the cell under the head
    halts, or moves on to a cell beyond the ink, or moves into the ink. -/
def hop (M : TM m n) (a : Fin n) (E : Exit m n) : Res m n :=
  match M.trans E.q E.h with
  | .halt => .halt
  | .step _ .R q' =>
    match E.k with
    | 0 => .next ⟨q', E.V.headD (blank n), E.i + 1, 0, E.U, E.V.tail⟩
    | k + 1 => enter M a q' (E.i + 1) k E.U E.V
  | .step _ .L q' =>
    match E.i with
    | 0 => .next ⟨q', E.U.headD (blank n), 0, E.k + 1, E.U.tail, E.V⟩
    | i + 1 => enter M a q' i (E.k + 1) E.U E.V

theorem enter_halt {M : TM m n} {a : Fin n} (hI : Ink M a) {q : Fin m} {i k : Nat}
    {U V : List (Fin n)} (h : enter M a q i k U V = .halt) :
    ∃ t, (run M t (cfg a q i k U V)).isHalted = true := by
  unfold enter at h
  cases hr : res M a q i k with
  | halt => exact (walk_spec hI U V _ q i k).1 hr
  | exitL q' => rw [hr] at h; exact nomatch h
  | exitR q' => rw [hr] at h; exact nomatch h
  | more => rw [hr] at h; exact nomatch h

theorem enter_loop {M : TM m n} {a : Fin n} (hI : Ink M a) {q : Fin m} {i k : Nat}
    {U V : List (Fin n)} (h : enter M a q i k U V = .loop) (t : Nat) :
    (run M t (cfg a q i k U V)).isHalted = false := by
  unfold enter at h
  cases hr : res M a q i k with
  | more =>
    obtain ⟨q', i', k', e⟩ := (walk_spec hI U V t q i k).2.2.2 (walk_of_res_more hr t)
    rw [e]
    rfl
  | exitL q' => rw [hr] at h; exact nomatch h
  | exitR q' => rw [hr] at h; exact nomatch h
  | halt => rw [hr] at h; exact nomatch h

theorem enter_next {M : TM m n} {a : Fin n} (hI : Ink M a) {q : Fin m} {i k : Nat}
    {U V : List (Fin n)} {F : Exit m n} (h : enter M a q i k U V = .next F) :
    ∃ t, run M t (cfg a q i k U V) = F.cfg a := by
  unfold enter at h
  cases hr : res M a q i k with
  | exitL q' =>
    rw [hr] at h
    have h' : Res.next ⟨q', U.headD (blank n), 0, i + k + 1, U.tail, V⟩ = Res.next F := h
    injection h' with h'
    subst h'
    exact (walk_spec hI U V _ q i k).2.1 q' hr
  | exitR q' =>
    rw [hr] at h
    have h' : Res.next ⟨q', V.headD (blank n), i + k + 1, 0, U, V.tail⟩ = Res.next F := h
    injection h' with h'
    subst h'
    exact (walk_spec hI U V _ q i k).2.2.1 q' hr
  | more => rw [hr] at h; exact nomatch h
  | halt => rw [hr] at h; exact nomatch h

/-- The first step from an exit. -/
theorem hop_cases {M : TM m n} {a : Fin n} (hI : Ink M a) (E : Exit m n) :
    (hop M a E = .halt ∧ (step M (E.cfg a)).isHalted = true) ∨
    (∃ F, hop M a E = .next F ∧ step M (E.cfg a) = F.cfg a) ∨
    (∃ q' i k, hop M a E = enter M a q' i k E.U E.V ∧
      step M (E.cfg a) = cfg a q' i k E.U E.V) := by
  obtain ⟨q, h, i, k, U, V⟩ := E
  cases hM : M.trans q h with
  | halt =>
    refine .inl ⟨?_, ?_⟩
    · simp only [hop, hM]
    · show (step M (.running q ⟨_, h, _⟩)).isHalted = true
      rw [step_halt hM]
      rfl
  | step w d q' =>
    have hw : w = a := hI q h w d q' hM
    rw [hw] at hM
    cases d with
    | R =>
      cases k with
      | zero =>
        refine .inr (.inl ⟨⟨q', V.headD (blank n), i + 1, 0, U, V.tail⟩, ?_, ?_⟩)
        · simp only [hop, hM]
        · exact step_R hM _ _
      | succ k =>
        refine .inr (.inr ⟨q', i + 1, k, ?_, ?_⟩)
        · simp only [hop, hM]
        · exact step_R hM _ _
    | L =>
      cases i with
      | zero =>
        refine .inr (.inl ⟨⟨q', U.headD (blank n), 0, k + 1, U.tail, V⟩, ?_, ?_⟩)
        · simp only [hop, hM]
        · exact step_L hM _ _
      | succ i =>
        refine .inr (.inr ⟨q', i, k + 1, ?_, ?_⟩)
        · simp only [hop, hM]
        · exact step_L hM _ _

theorem hop_halt {M : TM m n} {a : Fin n} (hI : Ink M a) {E : Exit m n}
    (h : hop M a E = .halt) : ∃ t, (run M t (E.cfg a)).isHalted = true := by
  cases hop_cases hI E with
  | inl h1 => exact ⟨1, h1.2⟩
  | inr h1 =>
    cases h1 with
    | inl h2 =>
      obtain ⟨F, hF, _⟩ := h2
      rw [hF] at h
      exact nomatch h
    | inr h2 =>
      obtain ⟨q', i, k, he, hs⟩ := h2
      rw [he] at h
      obtain ⟨t, ht⟩ := enter_halt hI h
      exact ⟨t + 1, by rw [run_succ', hs]; exact ht⟩

theorem hop_loop {M : TM m n} {a : Fin n} (hI : Ink M a) {E : Exit m n}
    (h : hop M a E = .loop) : ∀ t, (run M t (E.cfg a)).isHalted = false := by
  cases hop_cases hI E with
  | inl h1 =>
    rw [h1.1] at h
    exact nomatch h
  | inr h1 =>
    cases h1 with
    | inl h2 =>
      obtain ⟨F, hF, _⟩ := h2
      rw [hF] at h
      exact nomatch h
    | inr h2 =>
      obtain ⟨q', i, k, he, hs⟩ := h2
      rw [he] at h
      intro t
      cases t with
      | zero => rfl
      | succ t =>
        rw [run_succ', hs]
        exact enter_loop hI h t

theorem hop_next {M : TM m n} {a : Fin n} (hI : Ink M a) {E F : Exit m n}
    (h : hop M a E = .next F) : ∃ t, run M (t + 1) (E.cfg a) = F.cfg a := by
  cases hop_cases hI E with
  | inl h1 =>
    rw [h1.1] at h
    exact nomatch h
  | inr h1 =>
    cases h1 with
    | inl h2 =>
      obtain ⟨F', hF, hs⟩ := h2
      rw [hF] at h
      injection h with h
      subst h
      exact ⟨0, hs⟩
    | inr h2 =>
      obtain ⟨q', i, k, he, hs⟩ := h2
      rw [he] at h
      obtain ⟨t, ht⟩ := enter_next hI h
      exact ⟨t, by rw [run_succ', hs]; exact ht⟩

/-! ## Following the exits -/

/-- Whether the machine halts within `g` exits. -/
def go (M : TM m n) (a : Fin n) : Nat → Exit m n → Bool
  | 0, _ => false
  | g + 1, E =>
    match hop M a E with
    | .halt => true
    | .loop => false
    | .next F => go M a g F

theorem go_sound {M : TM m n} {a : Fin n} (hI : Ink M a) :
    ∀ (g : Nat) (E : Exit m n), go M a g E = true → Halts M (E.cfg a)
  | 0, _, h => nomatch h
  | g + 1, E, h => by
    cases hm : hop M a E with
    | halt => exact hop_halt hI hm
    | loop =>
      simp only [go, hm] at h
      exact nomatch h
    | next F =>
      simp only [go, hm] at h
      obtain ⟨k, hk⟩ := go_sound hI g F h
      obtain ⟨t, ht⟩ := hop_next hI hm
      exact ⟨t + 1 + k, by rw [run_add, ht]; exact hk⟩

theorem go_complete {M : TM m n} {a : Fin n} (hI : Ink M a) :
    ∀ (T : Nat) (E : Exit m n), (run M T (E.cfg a)).isHalted = true → ∃ g, go M a g E = true := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro E hT
    cases hm : hop M a E with
    | halt => exact ⟨1, by simp only [go, hm]⟩
    | loop =>
      rw [hop_loop hI hm T] at hT
      exact nomatch hT
    | next F =>
      obtain ⟨t, ht⟩ := hop_next hI hm
      have hlt : t + 1 < T := by
        apply Decidable.byContradiction
        intro hge
        have := isHalted_run_mono M (show T ≤ t + 1 by omega) hT
        rw [ht] at this
        exact nomatch this
      have e : run M T (E.cfg a) = run M (T - (t + 1)) (F.cfg a) := by
        rw [show T = (t + 1) + (T - (t + 1)) by omega, run_add, ht,
          show t + 1 + (T - (t + 1)) - (t + 1) = T - (t + 1) by omega]
      rw [e] at hT
      obtain ⟨g, hg⟩ := ih (T - (t + 1)) (by omega) F hT
      exact ⟨g + 1, by simp only [go, hm]; exact hg⟩

theorem go_succ_halt {M : TM m n} {a : Fin n} {E : Exit m n} (h : hop M a E = .halt) (g : Nat) :
    go M a (g + 1) E = true := by
  simp only [go, h]

theorem go_succ_loop {M : TM m n} {a : Fin n} {E : Exit m n} (h : hop M a E = .loop) (g : Nat) :
    go M a (g + 1) E = false := by
  simp only [go, h]

theorem go_succ_next {M : TM m n} {a : Fin n} {E F : Exit m n} (h : hop M a E = .next F)
    (g : Nat) : go M a (g + 1) E = go M a g F := by
  simp only [go, h]

theorem go_mono (M : TM m n) (a : Fin n) :
    ∀ (g : Nat) (E : Exit m n), go M a g E = true → go M a (g + 1) E = true
  | 0, _, h => nomatch h
  | g + 1, E, h => by
    cases hm : hop M a E with
    | halt => exact go_succ_halt hm _
    | loop =>
      rw [go_succ_loop hm] at h
      exact nomatch h
    | next F =>
      rw [go_succ_next hm] at h
      rw [go_succ_next hm]
      exact go_mono M a g F h

theorem go_mono_le (M : TM m n) (a : Fin n) {g : Nat} {E : Exit m n} (h : go M a g E = true) :
    ∀ g', g ≤ g' → go M a g' E = true := by
  intro g' hg
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  clear hg
  induction d with
  | zero => exact h
  | succ d ih => exact go_mono M a _ E ih

/-- The next exit, if there is one. -/
def nextE (M : TM m n) (a : Fin n) (E : Exit m n) : Option (Exit m n) :=
  match hop M a E with
  | .next F => some F
  | _ => none

theorem nextE_next {M : TM m n} {a : Fin n} {E F : Exit m n} (h : hop M a E = .next F) :
    nextE M a E = some F := by
  simp only [nextE, h]

theorem nextE_halt {M : TM m n} {a : Fin n} {E : Exit m n} (h : hop M a E = .halt) :
    nextE M a E = none := by
  simp only [nextE, h]

theorem nextE_loop {M : TM m n} {a : Fin n} {E : Exit m n} (h : hop M a E = .loop) :
    nextE M a E = none := by
  simp only [nextE, h]

theorem go_shift (M : TM m n) (a : Fin n) :
    ∀ (t : Nat) (E F : Exit m n), Orbit.iter (nextE M a) t E = some F →
      ∀ g, go M a (t + g) E = go M a g F
  | 0, E, F, h, g => by
    injection h with h
    rw [h, Nat.zero_add]
  | t + 1, E, F, h, g => by
    cases hm : hop M a E with
    | halt =>
      rw [iter_succ_none (nextE_halt hm)] at h
      exact nomatch h
    | loop =>
      rw [iter_succ_none (nextE_loop hm)] at h
      exact nomatch h
    | next E1 =>
      rw [iter_succ_some (nextE_next hm)] at h
      rw [show t + 1 + g = (t + g) + 1 by omega, go_succ_next hm]
      exact go_shift M a t E1 F h g

/-- A run that halts within `g` exits has a last exit. -/
theorem go_true_iter (M : TM m n) (a : Fin n) :
    ∀ (g : Nat) (E : Exit m n), go M a g E = true →
      ∃ t F, t < g ∧ Orbit.iter (nextE M a) t E = some F ∧ hop M a F = .halt
  | 0, _, h => nomatch h
  | g + 1, E, h => by
    cases hm : hop M a E with
    | halt => exact ⟨0, E, by omega, rfl, hm⟩
    | loop =>
      rw [go_succ_loop hm] at h
      exact nomatch h
    | next E1 =>
      rw [go_succ_next hm] at h
      obtain ⟨t, F, ht, hF, hh⟩ := go_true_iter M a g E1 h
      exact ⟨t + 1, F, by omega, by rw [iter_succ_some (nextE_next hm)]; exact hF, hh⟩

/-! ## Similar exits -/

/-- Equal, or both at least `m` and congruent modulo `m!`. -/
def Sim (m x y : Nat) : Prop :=
  x = y ∨ (m ≤ x ∧ m ≤ y ∧ Cong m x y)

theorem Sim.wsim {m x y : Nat} (h : Sim m x y) : WSim m x y := by
  cases h with
  | inl e => exact .inl e
  | inr h => exact .inr ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩

theorem Sim.succ {m x y : Nat} (h : Sim m x y) : Sim m (x + 1) (y + 1) := by
  cases h with
  | inl e => exact .inl (by rw [e])
  | inr h =>
    obtain ⟨h1, h2, c, c', e⟩ := h
    exact .inr ⟨by omega, by omega, c, c', by omega⟩

theorem Sim.pred {m x y : Nat} (h : Sim m (x + 1) (y + 1)) : WSim m x y := by
  cases h with
  | inl e => exact .inl (by omega)
  | inr h =>
    obtain ⟨h1, h2, c, c', e⟩ := h
    exact .inr ⟨h1, h2, c, c', by omega⟩

theorem Sim.add1 {m x y x' y' : Nat} (hx : Sim m x x') (hy : Sim m y y') :
    Sim m (x + y + 1) (x' + y' + 1) := by
  cases hx with
  | inl ex =>
    cases hy with
    | inl ey => exact .inl (by rw [ex, ey])
    | inr hy =>
      obtain ⟨h1, h2, c, c', e⟩ := hy
      exact .inr ⟨by omega, by omega, c, c', by omega⟩
  | inr hx =>
    obtain ⟨h1, h2, c, c', e⟩ := hx
    cases hy with
    | inl ey => exact .inr ⟨by omega, by omega, c, c', by omega⟩
    | inr hy =>
      obtain ⟨h3, h4, d, d', e2⟩ := hy
      exact .inr ⟨by omega, by omega, c + d, c' + d', by rw [Nat.add_mul, Nat.add_mul]; omega⟩

/-- Exits that agree except in the lengths of ink, which are similar. -/
structure ESim (E E' : Exit m n) : Prop where
  q : E.q = E'.q
  h : E.h = E'.h
  U : E.U = E'.U
  V : E.V = E'.V
  i : Sim m E.i E'.i
  k : Sim m E.k E'.k

/-- Results that agree, up to similar exits. -/
def RSim : Res m n → Res m n → Prop
  | .halt, .halt => True
  | .loop, .loop => True
  | .next F, .next F' => ESim F F'
  | _, _ => False

theorem enter_sim (M : TM m n) (a : Fin n) (q : Fin m) {i i' k k' : Nat} (U V : List (Fin n))
    (hi : WSim m i i') (hk : WSim m k k') (hs : Sim m (i + k + 1) (i' + k' + 1)) :
    RSim (enter M a q i k U V) (enter M a q i' k' U V) := by
  unfold enter
  rw [← res_sim M a q hi hk]
  cases res M a q i k with
  | halt => exact True.intro
  | more => exact True.intro
  | exitL q' =>
    show ESim _ _
    exact ⟨rfl, rfl, rfl, rfl, .inl rfl, hs⟩
  | exitR q' =>
    show ESim _ _
    exact ⟨rfl, rfl, rfl, rfl, hs, .inl rfl⟩

/-- **Similar exits have similar successors.** -/
theorem hop_sim (M : TM m n) (a : Fin n) {E E' : Exit m n} (hS : ESim E E') :
    RSim (hop M a E) (hop M a E') := by
  obtain ⟨q, h, i, k, U, V⟩ := E
  obtain ⟨q', h', i', k', U', V'⟩ := E'
  obtain ⟨eq, eh, eU, eV, hi, hk⟩ := hS
  dsimp only at eq eh eU eV hi hk
  subst eq eh eU eV
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  cases hM : M.trans q h with
  | halt =>
    simp only [hop, hM]
    exact True.intro
  | step w d q1 =>
    cases d with
    | R =>
      cases k with
      | zero =>
        cases k' with
        | zero =>
          simp only [hop, hM]
          show ESim _ _
          exact ⟨rfl, rfl, rfl, rfl, hi.succ, .inl rfl⟩
        | succ k' =>
          cases hk with
          | inl e => exact nomatch e
          | inr e => exfalso; have := e.1; omega
      | succ k =>
        cases k' with
        | zero =>
          cases hk with
          | inl e => exact nomatch e
          | inr e => exfalso; have := e.2.1; omega
        | succ k' =>
          simp only [hop, hM]
          refine enter_sim M a q1 U V hi.succ.wsim hk.pred ?_
          have e := Sim.add1 hi hk
          rw [show i + 1 + k + 1 = i + (k + 1) + 1 by omega,
            show i' + 1 + k' + 1 = i' + (k' + 1) + 1 by omega]
          exact e
    | L =>
      cases i with
      | zero =>
        cases i' with
        | zero =>
          simp only [hop, hM]
          show ESim _ _
          exact ⟨rfl, rfl, rfl, rfl, .inl rfl, hk.succ⟩
        | succ i' =>
          cases hi with
          | inl e => exact nomatch e
          | inr e => exfalso; have := e.1; omega
      | succ i =>
        cases i' with
        | zero =>
          cases hi with
          | inl e => exact nomatch e
          | inr e => exfalso; have := e.2.1; omega
        | succ i' =>
          simp only [hop, hM]
          refine enter_sim M a q1 U V hi.pred hk.succ.wsim ?_
          have e := Sim.add1 hi hk
          rw [show i + (k + 1) + 1 = i + 1 + k + 1 by omega,
            show i' + (k' + 1) + 1 = i' + 1 + k' + 1 by omega]
          exact e

theorem iter_sim (M : TM m n) (a : Fin n) :
    ∀ (t : Nat) (E E' F' : Exit m n), ESim E E' → Orbit.iter (nextE M a) t E' = some F' →
      ∃ F, Orbit.iter (nextE M a) t E = some F ∧ ESim F F'
  | 0, E, E', F', hS, h => by
    injection h with h
    subst h
    exact ⟨E, rfl, hS⟩
  | t + 1, E, E', F', hS, h => by
    have hR := hop_sim M a hS
    cases hm' : hop M a E' with
    | halt =>
      rw [iter_succ_none (nextE_halt hm')] at h
      exact nomatch h
    | loop =>
      rw [iter_succ_none (nextE_loop hm')] at h
      exact nomatch h
    | next E1' =>
      rw [iter_succ_some (nextE_next hm')] at h
      cases hm : hop M a E with
      | halt =>
        rw [hm, hm'] at hR
        exact False.elim hR
      | loop =>
        rw [hm, hm'] at hR
        exact False.elim hR
      | next E1 =>
        rw [hm, hm'] at hR
        obtain ⟨F, hF, hFS⟩ := iter_sim M a t E1 E1' F' hR h
        exact ⟨F, by rw [iter_succ_some (nextE_next hm)]; exact hF, hFS⟩

/-! ## The shape of an exit -/

theorem enter_shape {M : TM m n} {a : Fin n} {q : Fin m} {i k : Nat} {U V : List (Fin n)}
    {F : Exit m n} (h : enter M a q i k U V = .next F) :
    F.i + F.k = i + k + 1 ∧ (F.i = 0 ∨ F.k = 0) ∧ (F.U = U ∨ F.U = U.tail) ∧
      (F.V = V ∨ F.V = V.tail) := by
  unfold enter at h
  cases hr : res M a q i k with
  | exitL q' =>
    rw [hr] at h
    have h' : Res.next ⟨q', U.headD (blank n), 0, i + k + 1, U.tail, V⟩ = Res.next F := h
    injection h' with h'
    subst h'
    exact ⟨Nat.zero_add _, .inl rfl, .inr rfl, .inl rfl⟩
  | exitR q' =>
    rw [hr] at h
    have h' : Res.next ⟨q', V.headD (blank n), i + k + 1, 0, U, V.tail⟩ = Res.next F := h
    injection h' with h'
    subst h'
    exact ⟨rfl, .inr rfl, .inl rfl, .inr rfl⟩
  | more => rw [hr] at h; exact nomatch h
  | halt => rw [hr] at h; exact nomatch h

/-- The next exit has one more cell of ink, all of it on one side, and what
    is beyond the ink has lost at most its first cell. -/
theorem hop_shape {M : TM m n} {a : Fin n} {E F : Exit m n} (h : hop M a E = .next F) :
    F.i + F.k = E.i + E.k + 1 ∧ (F.i = 0 ∨ F.k = 0) ∧ (F.U = E.U ∨ F.U = E.U.tail) ∧
      (F.V = E.V ∨ F.V = E.V.tail) := by
  obtain ⟨q, s, i, k, U, V⟩ := E
  cases hM : M.trans q s with
  | halt =>
    have h2 : hop M a ⟨q, s, i, k, U, V⟩ = .halt := by simp only [hop, hM]
    rw [h2] at h
    exact nomatch h
  | step w d q' =>
    cases d with
    | R =>
      cases k with
      | zero =>
        have h2 : hop M a ⟨q, s, i, 0, U, V⟩ =
            .next ⟨q', V.headD (blank n), i + 1, 0, U, V.tail⟩ := by
          simp only [hop, hM]
        rw [h2] at h
        injection h with h
        subst h
        exact ⟨rfl, .inr rfl, .inl rfl, .inr rfl⟩
      | succ k =>
        have h2 : hop M a ⟨q, s, i, k + 1, U, V⟩ = enter M a q' (i + 1) k U V := by
          simp only [hop, hM]
        rw [h2] at h
        obtain ⟨e1, e2⟩ := enter_shape h
        exact ⟨by show F.i + F.k = i + (k + 1) + 1; omega, e2⟩
    | L =>
      cases i with
      | zero =>
        have h2 : hop M a ⟨q, s, 0, k, U, V⟩ =
            .next ⟨q', U.headD (blank n), 0, k + 1, U.tail, V⟩ := by
          simp only [hop, hM]
        rw [h2] at h
        injection h with h
        subst h
        exact ⟨by show 0 + (k + 1) = 0 + k + 1; omega, .inl rfl, .inr rfl, .inl rfl⟩
      | succ i =>
        have h2 : hop M a ⟨q, s, i + 1, k, U, V⟩ = enter M a q' i (k + 1) U V := by
          simp only [hop, hM]
        rw [h2] at h
        obtain ⟨e1, e2⟩ := enter_shape h
        exact ⟨by show F.i + F.k = i + 1 + k + 1; omega, e2⟩

/-- What holds of the exit number `t` of a run that starts on `L0` and `R0`. -/
structure Inv (L0 R0 : List (Fin n)) (t : Nat) (E : Exit m n) : Prop where
  ink : E.i + E.k = t
  side : E.i = 0 ∨ E.k = 0
  U : ∃ j, E.U = L0.drop j
  V : ∃ j, E.V = R0.drop j

theorem hop_inv {M : TM m n} {a : Fin n} {L0 R0 : List (Fin n)} {t : Nat} {E F : Exit m n}
    (hE : Inv L0 R0 t E) (h : hop M a E = .next F) : Inv L0 R0 (t + 1) F := by
  obtain ⟨h1, h2, h3, h4⟩ := hop_shape h
  refine ⟨by have := hE.ink; omega, h2, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hE.U
    cases h3 with
    | inl e => exact ⟨j, e.trans hj⟩
    | inr e => exact ⟨j + 1, by rw [e, hj, List.tail_drop]⟩
  · obtain ⟨j, hj⟩ := hE.V
    cases h4 with
    | inl e => exact ⟨j, e.trans hj⟩
    | inr e => exact ⟨j + 1, by rw [e, hj, List.tail_drop]⟩

theorem iter_inv {M : TM m n} {a : Fin n} {L0 R0 : List (Fin n)} :
    ∀ (t t0 : Nat) (E F : Exit m n), Inv L0 R0 t0 E → Orbit.iter (nextE M a) t E = some F →
      Inv L0 R0 (t0 + t) F
  | 0, t0, E, F, hE, h => by
    injection h with h
    subst h
    exact hE
  | t + 1, t0, E, F, hE, h => by
    cases hm : hop M a E with
    | halt =>
      rw [iter_succ_none (nextE_halt hm)] at h
      exact nomatch h
    | loop =>
      rw [iter_succ_none (nextE_loop hm)] at h
      exact nomatch h
    | next E1 =>
      rw [iter_succ_some (nextE_next hm)] at h
      have e := iter_inv t (t0 + 1) E1 F (hop_inv hE hm) h
      rw [show t0 + 1 + t = t0 + (t + 1) by omega] at e
      exact e

/-! ## Counting the exits -/

theorem pair_lt {A B x y : Nat} (hx : x < A) (hy : y < B) : x + A * y < A * B := by
  have h1 : A * (y + 1) ≤ A * B := Nat.mul_le_mul_left A hy
  rw [Nat.mul_succ] at h1
  omega

theorem pair_inj {A x y x' y' : Nat} (hx : x < A) (hx' : x' < A)
    (e : x + A * y = x' + A * y') : x = x' ∧ y = y' := by
  have ex : x = x' := by
    have := congrArg (· % A) e
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at this
    exact this
  subst ex
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hx) (by omega)⟩

theorem drop_canon {α : Type} (L : List α) (j : Nat) :
    L.drop j = L.drop (L.length - (L.drop j).length) := by
  rw [List.length_drop]
  by_cases h : j ≤ L.length
  · rw [show L.length - (L.length - j) = j by omega]
  · rw [show L.length - (L.length - j) = L.length by omega, List.drop_length,
      List.drop_eq_nil_of_le (by omega)]

/-- The class of an exit: the side the ink is on, the state, the symbol, and
    how much is left beyond the ink on each side. -/
def code (L : Nat) (E : Exit m n) : Nat :=
  (if E.k = 0 then 0 else 1) +
    2 * (E.q.val + m * (E.h.val + n * (E.U.length + (L + 1) * E.V.length)))

omit [NeZero n] in
theorem code_lt {L R : Nat} {E : Exit m n} (hU : E.U.length ≤ L) (hV : E.V.length ≤ R) :
    code L E < 2 * (m * (n * ((L + 1) * (R + 1)))) := by
  have h0 : (if E.k = 0 then 0 else 1) < 2 := by split <;> omega
  exact pair_lt h0 (pair_lt E.q.isLt (pair_lt E.h.isLt (pair_lt (by omega) (by omega))))

omit [NeZero n] in
theorem code_inj {L : Nat} {E E' : Exit m n} (hU : E.U.length ≤ L) (hU' : E'.U.length ≤ L)
    (e : code L E = code L E') :
    (E.k = 0 ↔ E'.k = 0) ∧ E.q = E'.q ∧ E.h = E'.h ∧ E.U.length = E'.U.length ∧
      E.V.length = E'.V.length := by
  have h0 : (if E.k = 0 then 0 else 1) < 2 := by split <;> omega
  have h0' : (if E'.k = 0 then 0 else 1) < 2 := by split <;> omega
  obtain ⟨e1, e⟩ := pair_inj h0 h0' e
  obtain ⟨e2, e⟩ := pair_inj E.q.isLt E'.q.isLt e
  obtain ⟨e3, e⟩ := pair_inj E.h.isLt E'.h.isLt e
  obtain ⟨e4, e5⟩ :=
    pair_inj (show E.U.length < L + 1 by omega) (show E'.U.length < L + 1 by omega) e
  refine ⟨?_, Fin.ext e2, Fin.ext e3, e4, e5⟩
  by_cases hk : E.k = 0
  · by_cases hk' : E'.k = 0
    · exact ⟨fun _ => hk', fun _ => hk⟩
    · rw [if_pos hk, if_neg hk'] at e1
      exact nomatch e1
  · by_cases hk' : E'.k = 0
    · rw [if_neg hk, if_pos hk'] at e1
      exact nomatch e1
    · exact ⟨fun h => absurd h hk, fun h => absurd h hk'⟩

/-- How many exits the decider follows. -/
def rounds (m n : Nat) (t : Tape n) : Nat :=
  m + 2 * (m * (n * ((t.left.length + 1) * (t.right.length + 1)))) * fact m

/-- **A run that halts, halts within `rounds` exits.** Among the exits number
    `m + c · m!` two are similar, and a halt after the later of them would be
    matched by an earlier halt. -/
theorem go_bound {M : TM m n} {a : Fin n} (q : Fin m) (t : Tape n)
    (h : ∃ g, go M a g ⟨q, t.head, 0, 0, t.left, t.right⟩ = true) :
    go M a (rounds m n t) ⟨q, t.head, 0, 0, t.left, t.right⟩ = true := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨e, Fe, _, hFe, hhalt⟩ := go_true_iter M a g _ hg
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hE0 : Inv t.left t.right 0 (⟨q, t.head, 0, 0, t.left, t.right⟩ : Exit m n) :=
    ⟨rfl, .inl rfl, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  by_cases hlt : e < rounds m n t
  · have h1 : go M a (e + 1) ⟨q, t.head, 0, 0, t.left, t.right⟩ = true := by
      rw [go_shift M a e _ Fe hFe 1]
      exact go_succ_halt hhalt 0
    exact go_mono_le M a h1 _ (by omega)
  · exfalso
    have hex : ∀ c, c ≤ 2 * (m * (n * ((t.left.length + 1) * (t.right.length + 1)))) →
        ∃ F, Orbit.iter (nextE M a) (m + c * fact m) ⟨q, t.head, 0, 0, t.left, t.right⟩ =
          some F := by
      intro c hc
      have hle : m + c * fact m ≤ e := by
        have := Nat.mul_le_mul_right (fact m) hc
        unfold rounds at hlt
        omega
      cases hi : Orbit.iter (nextE M a) (m + c * fact m) ⟨q, t.head, 0, 0, t.left, t.right⟩ with
      | some F => exact ⟨F, rfl⟩
      | none =>
        have h2 := Orbit.iter_none_add (nextE M a) hi (e - (m + c * fact m))
        rw [show m + c * fact m + (e - (m + c * fact m)) = e by omega, hFe] at h2
        exact nomatch h2
    have hlen : ∀ {t0 : Nat} {F : Exit m n}, Inv t.left t.right t0 F →
        F.U.length ≤ t.left.length ∧ F.V.length ≤ t.right.length := by
      intro t0 F hF
      obtain ⟨j, hj⟩ := hF.U
      obtain ⟨j', hj'⟩ := hF.V
      rw [hj, hj', List.length_drop, List.length_drop]
      exact ⟨by omega, by omega⟩
    obtain ⟨c1, c2, h12, h2N, hc⟩ :=
      exists_repeat_nat (2 * (m * (n * ((t.left.length + 1) * (t.right.length + 1)))))
        (fun c => match Orbit.iter (nextE M a) (m + c * fact m)
            ⟨q, t.head, 0, 0, t.left, t.right⟩ with
          | some F => code t.left.length F
          | none => 0)
        (fun c hc => by
          obtain ⟨F, hF⟩ := hex c hc
          simp only [hF]
          have hl := hlen (iter_inv _ 0 _ F hE0 hF)
          exact code_lt hl.1 hl.2)
    obtain ⟨Fa, hFa⟩ := hex c1 (by omega)
    obtain ⟨Fb, hFb⟩ := hex c2 h2N
    simp only [hFa, hFb] at hc
    have ia := iter_inv _ 0 _ Fa hE0 hFa
    have ib := iter_inv _ 0 _ Fb hE0 hFb
    obtain ⟨d, rfl⟩ : ∃ d, c2 = c1 + d := ⟨c2 - c1, by omega⟩
    have hK : (c1 + d) * fact m = c1 * fact m + d * fact m := Nat.add_mul _ _ _
    have hab : m + c1 * fact m < m + (c1 + d) * fact m := by
      have h3 : 1 * fact m ≤ d * fact m := Nat.mul_le_mul_right (fact m) (show 1 ≤ d by omega)
      have h4 := fact_pos m
      omega
    have hbe : m + (c1 + d) * fact m ≤ e := by
      have := Nat.mul_le_mul_right (fact m) h2N
      unfold rounds at hlt
      omega
    obtain ⟨es, eq, eh, eU, eV⟩ := code_inj (hlen ia).1 (hlen ib).1 hc
    have hS : ESim Fa Fb := by
      have hcong : Cong m (m + c1 * fact m) (m + (c1 + d) * fact m) :=
        ⟨d, 0, by rw [Nat.zero_mul]; omega⟩
      have hsim : Sim m (m + c1 * fact m) (m + (c1 + d) * fact m) :=
        .inr ⟨by omega, by omega, hcong⟩
      have a1 := ia.ink
      have a2 := ia.side
      have b1 := ib.ink
      have b2 := ib.side
      refine ⟨eq, eh, ?_, ?_, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := ia.U
        obtain ⟨j', hj'⟩ := ib.U
        rw [hj, hj'] at eU
        rw [hj, hj', drop_canon t.left j, drop_canon t.left j', eU]
      · obtain ⟨j, hj⟩ := ia.V
        obtain ⟨j', hj'⟩ := ib.V
        rw [hj, hj'] at eV
        rw [hj, hj', drop_canon t.right j, drop_canon t.right j', eV]
      · by_cases hk : Fa.k = 0
        · have hk' := es.1 hk
          rw [show Fa.i = m + c1 * fact m by omega, show Fb.i = m + (c1 + d) * fact m by omega]
          exact hsim
        · have hk' : Fb.k ≠ 0 := fun h => hk (es.2 h)
          exact .inl (by omega)
      · by_cases hk : Fa.k = 0
        · have hk' := es.1 hk
          exact .inl (by omega)
        · have hk' : Fb.k ≠ 0 := fun h => hk (es.2 h)
          rw [show Fa.k = m + c1 * fact m by omega, show Fb.k = m + (c1 + d) * fact m by omega]
          exact hsim
    have hrest : Orbit.iter (nextE M a) (e - (m + (c1 + d) * fact m)) Fb = some Fe := by
      have h2 := Orbit.iter_add (nextE M a) (m + (c1 + d) * fact m)
        (e - (m + (c1 + d) * fact m)) ⟨q, t.head, 0, 0, t.left, t.right⟩
      rw [show m + (c1 + d) * fact m + (e - (m + (c1 + d) * fact m)) = e by omega, hFe, hFb] at h2
      exact h2.symm
    obtain ⟨F, hF, hFS⟩ := iter_sim M a _ Fa Fb Fe hS hrest
    have hFh : hop M a F = .halt := by
      have h2 := hop_sim M a hFS
      rw [hhalt] at h2
      cases hm : hop M a F with
      | halt => rfl
      | loop =>
        rw [hm] at h2
        exact False.elim h2
      | next _ =>
        rw [hm] at h2
        exact False.elim h2
    have h1 : Orbit.iter (nextE M a) (m + c1 * fact m + (e - (m + (c1 + d) * fact m)))
        ⟨q, t.head, 0, 0, t.left, t.right⟩ = some F := by
      rw [Orbit.iter_add, hFa]
      exact hF
    have h2 := Orbit.iter_add (nextE M a) (m + c1 * fact m + (e - (m + (c1 + d) * fact m)))
      (d * fact m) ⟨q, t.head, 0, 0, t.left, t.right⟩
    rw [show m + c1 * fact m + (e - (m + (c1 + d) * fact m)) + d * fact m = e by omega, hFe, h1]
      at h2
    have h3 : Orbit.iter (nextE M a) (d * fact m) F = none := by
      rw [show d * fact m = (d * fact m - 1) + 1 by omega]
      exact iter_succ_none (nextE_halt hFh) _
    have h4 : some Fe = Orbit.iter (nextE M a) (d * fact m) F := h2
    rw [h3] at h4
    exact nomatch h4

/-! ## The decider -/

/-- Follow the exits from the given configuration, which is one with no ink. -/
def decideInk (M : TM m n) (a : Fin n) (q : Fin m) (t : Tape n) : Bool :=
  go M a (rounds m n t) ⟨q, t.head, 0, 0, t.left, t.right⟩

/-- **A machine that writes one symbol is decided.** -/
theorem machineDecidedBy_ink (M : TM m n) (a : Fin n) (hI : Ink M a) :
    MachineDecidedBy M (decideInk M a) := by
  intro q t
  have hc : Exit.cfg a (⟨q, t.head, 0, 0, t.left, t.right⟩ : Exit m n) = .running q t := rfl
  constructor
  · intro h
    have h2 := go_sound hI _ _ h
    rw [hc] at h2
    exact h2
  · intro h
    obtain ⟨T, hT⟩ := h
    exact go_bound q t (go_complete hI T _ (by rw [hc]; exact hT))

/-- The symbol written by the first instruction that moves, in the order of
    the table. -/
def firstWrite (M : TM m n) : Option (Fin n) :=
  (List.finRange m).findSome? fun q => (List.finRange n).findSome? fun s =>
    match M.trans q s with
    | .halt => none
    | .step w _ _ => some w

/-- Every instruction that moves writes `a`. -/
def inkB (M : TM m n) (a : Fin n) : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun s =>
    match M.trans q s with
    | .halt => true
    | .step w _ _ => w == a

omit [NeZero n] in
theorem ink_of_inkB {M : TM m n} {a : Fin n} (h : inkB M a = true) : Ink M a := by
  intro q s w d q' hM
  have h1 := List.all_eq_true.1 h q (List.mem_finRange q)
  have h2 := List.all_eq_true.1 h1 s (List.mem_finRange s)
  simp only [hM] at h2
  exact eq_of_beq h2

/-- The test of `examples/structure.rs`: some instruction moves, the first
    one writes a symbol other than the blank, and every one writes that
    symbol. -/
def test (M : TM m n) : Bool :=
  match firstWrite M with
  | none => false
  | some a => a.val != 0 && inkB M a

/-- The decider: follow the exits. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  match firstWrite M with
  | none => false
  | some a => decideInk M a q t

theorem machineDecidedBy (M : TM m n) (h : test M = true) : MachineDecidedBy M (decide M) := by
  unfold test at h
  unfold decide
  cases hf : firstWrite M with
  | none =>
    rw [hf] at h
    exact nomatch h
  | some a =>
    rw [hf] at h
    have h' : (a.val != 0 && inkB M a) = true := h
    rw [Bool.and_eq_true] at h'
    exact machineDecidedBy_ink M a (ink_of_inkB h'.2)

/-- The machines that write one symbol, other than the blank. -/
def family : Family m n where
  test := test
  decide := decide
  sound := machineDecidedBy

end OneInk

end Utmost
