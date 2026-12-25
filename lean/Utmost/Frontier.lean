import Utmost.Symmetry
import Utmost.Closed
import Utmost.Family

/-!
# Machines that never move left twice in a row

Call a machine *frontier-bound to the right* when no instruction that moves
left leads to a state that has an instruction moving left. After a step to the
left such a machine must halt or step right, so its head never gets more than
one cell behind the rightmost cell it has reached. Everything further left is
dead tape, and the machine is a finite automaton reading the right half of
its tape once, cell by cell.

This file proves that halting is decidable for every such machine, with any
number of states and symbols, from every state and every finite-support tape:

- `Frontier.NoTwoLeft M` is the hypothesis, `Frontier.noTwoLeftB` a boolean
  test for it;
- `Frontier.decide M` is the decider. It follows the head across the tape one
  frontier cell at a time (`go`), settles each cell by simulating the two
  cells in play for at most `m · n · n` rounds (`window`), and once the input
  is used up follows the pairs (state, cell behind the head) over the blank
  tape for at most `m · n` cells (`sea`);
- `Frontier.machineDecidedBy` is its correctness;
- `Frontier.decideEither` and `Frontier.machineDecidedBy_either` add the
  mirror image, machines that never move right twice in a row, by reflection.

Machines all of whose instructions move the same way are the special case
with no instruction moving left at all (`Frontier.noTwoLeft_of_noLeft`).

The two fuel bounds are the pigeonhole principle on a finite set of states,
proved here for the orbit of a partial map (`Orbit.iter_bound`).
-/

namespace Utmost

universe u

/-! ## Orbits of a partial map on a finite type -/

namespace Orbit

variable {α : Type u}

/-- `ys` with the first occurrence of `y` removed. -/
def remove [DecidableEq α] (y : α) : List α → List α
  | [] => []
  | x :: xs => if x = y then xs else x :: remove y xs

theorem length_remove [DecidableEq α] {y : α} :
    ∀ {xs : List α}, y ∈ xs → (remove y xs).length + 1 = xs.length := by
  intro xs
  induction xs with
  | nil => exact fun h => absurd h List.not_mem_nil
  | cons x xs ih =>
    intro h
    by_cases hxy : x = y
    · simp only [remove, if_pos hxy, List.length_cons]
    · simp only [remove, if_neg hxy, List.length_cons]
      rcases List.mem_cons.1 h with hyx | hyx
      · exact absurd hyx.symm hxy
      · rw [ih hyx]

theorem mem_remove [DecidableEq α] {y z : α} (hne : z ≠ y) :
    ∀ {xs : List α}, z ∈ xs → z ∈ remove y xs := by
  intro xs
  induction xs with
  | nil => exact fun h => absurd h List.not_mem_nil
  | cons x xs ih =>
    intro h
    by_cases hxy : x = y
    · simp only [remove, if_pos hxy]
      rcases List.mem_cons.1 h with hzx | hzx
      · exact absurd (hzx.trans hxy) hne
      · exact hzx
    · simp only [remove, if_neg hxy]
      rcases List.mem_cons.1 h with hzx | hzx
      · exact hzx ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hzx)

/-- A list without repetitions is no longer than a list containing all its
    elements. -/
theorem length_le_of_nodup [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => exact fun ys _ _ => Nat.zero_le _
  | cons x xs ih =>
    intro ys hn h
    obtain ⟨hx, hn'⟩ := List.nodup_cons.1 hn
    have h1 : xs.length ≤ (remove x ys).length := by
      refine ih (remove x ys) hn' ?_
      intro z hz
      refine mem_remove ?_ (h z (List.mem_cons_of_mem x hz))
      intro hzx
      exact hx (hzx ▸ hz)
    have h2 := length_remove (h x List.mem_cons_self)
    rw [List.length_cons]
    omega

/-- `iter g k s` is `s` after `k` applications of `g`, or `none` if `g` gave
    `none` on the way. -/
def iter (g : α → Option α) : Nat → α → Option α
  | 0, s => some s
  | k + 1, s =>
    match g s with
    | none => none
    | some s' => iter g k s'

theorem iter_add (g : α → Option α) (a b : Nat) (s : α) :
    iter g (a + b) s = (iter g a s).bind (iter g b) := by
  induction a generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iter]
    cases g s with
    | none => rfl
    | some s' => exact ih s'

/-- Once the orbit has ended it stays ended. -/
theorem iter_none_add (g : α → Option α) {k : Nat} {s : α} (h : iter g k s = none) (j : Nat) :
    iter g (k + j) s = none := by
  rw [iter_add, h]
  rfl

/-- An orbit that returns to its start never ends. -/
theorem iter_ne_none_of_cycle (g : α → Option α) {a : Nat} {s : α} (ha : 0 < a)
    (hc : iter g a s = some s) : ∀ k, iter g k s ≠ none := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    by_cases hlt : k < a
    · have h1 := iter_none_add g hk (a - k)
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt), hc] at h1
      exact Option.some_ne_none s h1
    · have hge : a ≤ k := Nat.le_of_not_lt hlt
      have h2 := iter_add g a (k - a) s
      rw [Nat.add_sub_cancel' hge, hc, hk] at h2
      exact ih (k - a) (by omega) h2.symm

/-- The pigeonhole principle for orbits. Let `S` list distinct states that all
    lead to `s`, with `s` not among them. If the orbit of `s` ends at all, it
    ends within as many steps as there are states outside `S`. -/
theorem iter_bound_aux [DecidableEq α] (g : α → Option α) (univ : List α)
    (huniv : ∀ a, a ∈ univ) :
    ∀ (d : Nat) (S : List α) (s : α), (s :: S).Nodup →
      (∀ t, t ∈ S → ∃ a, 0 < a ∧ iter g a t = some s) →
      (∃ k, iter g k s = none) → univ.length ≤ S.length + d → iter g d s = none := by
  intro d
  induction d with
  | zero =>
    intro S s hn _ _ hlen
    have h := length_le_of_nodup (s :: S) univ hn (fun x _ => huniv x)
    rw [List.length_cons] at h
    omega
  | succ d ih =>
    intro S s hn hreach hend hlen
    obtain ⟨k, hk⟩ := hend
    cases hg : g s with
    | none => simp only [iter, hg]
    | some s' =>
      have hstep : ∀ j, iter g (j + 1) s = iter g j s' := by
        intro j
        simp only [iter, hg]
      have hreach' : ∀ t, t ∈ s :: S → ∃ a, 0 < a ∧ iter g a t = some s' := by
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨1, Nat.one_pos, hstep 0⟩
        · obtain ⟨a, ha, hat⟩ := hreach t ht
          refine ⟨a + 1, Nat.succ_pos a, ?_⟩
          rw [iter_add, hat]
          exact hstep 0
      have hend' : ∃ k, iter g k s' = none := by
        cases k with
        | zero => exact absurd hk (Option.some_ne_none s)
        | succ k => exact ⟨k, (hstep k).symm.trans hk⟩
      have hnot : s' ∉ s :: S := by
        intro hmem
        obtain ⟨a, ha, hat⟩ := hreach' s' hmem
        obtain ⟨k', hk'⟩ := hend'
        exact iter_ne_none_of_cycle g ha hat k' hk'
      have hn' : (s' :: s :: S).Nodup := List.nodup_cons.2 ⟨hnot, hn⟩
      have hlen' : univ.length ≤ (s :: S).length + d := by
        rw [List.length_cons]
        omega
      rw [hstep d]
      exact ih (s :: S) s' hn' hreach' hend' hlen'

/-- An orbit in a type with finitely many elements, all listed in `univ`,
    ends within `univ.length` steps if it ends at all. -/
theorem iter_bound [DecidableEq α] (g : α → Option α) (univ : List α)
    (huniv : ∀ a, a ∈ univ) (s : α) (hend : ∃ k, iter g k s = none) :
    iter g univ.length s = none := by
  refine iter_bound_aux g univ huniv univ.length [] s ?_ ?_ hend ?_
  · exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
  · intro t ht
    exact absurd ht List.not_mem_nil
  · rw [List.length_nil, Nat.zero_add]
    exact Nat.le_refl _

end Orbit

/-! ## One step of a running configuration -/

theorem step_running_halt {m n : Nat} [NeZero n] {M : TM m n} {q : Fin m} {t : Tape n}
    (h : M.trans q t.head = .halt) : step M (.running q t) = .halted t := by
  simp only [step, h]

theorem step_running_step {m n : Nat} [NeZero n] {M : TM m n} {q q' : Fin m} {t : Tape n}
    {w : Fin n} {d : Dir} (h : M.trans q t.head = .step w d q') :
    step M (.running q t) = .running q' (Tape.move d { t with head := w }) := by
  simp only [step, h]

theorem Tape.moveLeft_mk {n : Nat} [NeZero n] (L : List (Fin n)) (w : Fin n)
    (r : List (Fin n)) :
    Tape.moveLeft ⟨L, w, r⟩ = ⟨L.tail, L.headD (Utmost.blank n), w :: r⟩ := by
  cases L <;> rfl

theorem Tape.moveRight_mk {n : Nat} [NeZero n] (L : List (Fin n)) (w : Fin n)
    (r : List (Fin n)) :
    Tape.moveRight ⟨L, w, r⟩ = ⟨w :: L, r.headD (Utmost.blank n), r.tail⟩ := by
  cases r <;> rfl

namespace Frontier

variable {m n : Nat}

/-- No instruction that moves left leads to a state that has an instruction
    moving left: the machine never moves left twice in a row. -/
def NoTwoLeft (M : TM m n) : Prop :=
  ∀ (q : Fin m) (s w : Fin n) (p : Fin m), M.trans q s = .step w .L p →
    ∀ (s' w' : Fin n) (p' : Fin m), M.trans p s' ≠ .step w' .L p'

/-- A machine with no instruction moving left is the trivial case. -/
theorem noTwoLeft_of_noLeft (M : TM m n)
    (h : ∀ (q : Fin m) (s w : Fin n) (p : Fin m), M.trans q s ≠ .step w .L p) :
    NoTwoLeft M :=
  fun q s w p hq => absurd hq (h q s w p)

/-- Whether state `q` has an instruction moving left. -/
def movesLeftB (M : TM m n) (q : Fin m) : Bool :=
  anyFin n (fun s =>
    match M.trans q s with
    | .step _ .L _ => true
    | _ => false)

/-- Boolean test for `NoTwoLeft`. -/
def noTwoLeftB (M : TM m n) : Bool :=
  !(anyFin m (fun q => anyFin n (fun s =>
    match M.trans q s with
    | .step _ .L p => movesLeftB M p
    | _ => false)))

theorem noTwoLeft_of_check (M : TM m n) (h : noTwoLeftB M = true) : NoTwoLeft M := by
  intro q s w p hq s' w' p' hp
  have h1 : anyFin m (fun q => anyFin n (fun s =>
      match M.trans q s with
      | .step _ .L p => movesLeftB M p
      | _ => false)) = false := by
    simpa [noTwoLeftB] using h
  have h2 := anyFin_eq_false_iff.1 (anyFin_eq_false_iff.1 h1 q) s
  simp only [hq] at h2
  have h3 := anyFin_eq_false_iff.1 h2 s'
  simp only [hp] at h3
  exact Bool.noConfusion h3

variable [NeZero n]

/-! ## The frontier cell

The head is on the rightmost cell it has reached, in state `q`, reading `h`,
with `l` on the cell behind it. One *round* ends with the head back on the
same cell, or one cell further right, or with a halt. -/

/-- The configuration with the head on `h`, `L` to its left and `r` to its
    right. -/
abbrev conf (q : Fin m) (L : List (Fin n)) (h : Fin n) (r : List (Fin n)) : Config m n :=
  .running q ⟨L, h, r⟩

/-- How a round ends. -/
inductive Round (m n : Nat) where
  /-- The machine halts. -/
  | halt
  /-- The head stepped left and came back: new state, new cell behind, new
      head cell. -/
  | back (q : Fin m) (l h : Fin n)
  /-- The head stepped right: new state and the cell now behind it. -/
  | adv (q : Fin m) (l : Fin n)

/-- One round from state `q` with `l` behind the head and `h` under it. The
    last case of the inner match does not arise under `NoTwoLeft`. -/
def round (M : TM m n) (q : Fin m) (l h : Fin n) : Round m n :=
  match M.trans q h with
  | .halt => .halt
  | .step w .R q' => .adv q' w
  | .step w .L p =>
    match M.trans p l with
    | .step w' .R q' => .back q' w' w
    | _ => .halt

theorem round_halt {M : TM m n} (H : NoTwoLeft M) {q : Fin m} {L : List (Fin n)} {h : Fin n}
    (r : List (Fin n)) (hr : round M q (L.headD (blank n)) h = .halt) :
    Halts M (conf q L h r) := by
  cases hq : M.trans q h with
  | halt =>
    refine ⟨1, ?_⟩
    show (step M (conf q L h r)).isHalted = true
    rw [step_running_halt hq]
    rfl
  | step w d p =>
    cases d with
    | R => simp only [round, hq, reduceCtorEq] at hr
    | L =>
      have h1 : step M (conf q L h r) = conf p L.tail (L.headD (blank n)) (w :: r) := by
        rw [step_running_step hq]
        exact congrArg (Config.running p) (Tape.moveLeft_mk L w r)
      cases hp : M.trans p (L.headD (blank n)) with
      | halt =>
        refine ⟨2, ?_⟩
        show (step M (step M (conf q L h r))).isHalted = true
        rw [h1, step_running_halt hp]
        rfl
      | step w' d' q' =>
        cases d' with
        | R => simp only [round, hq, hp, reduceCtorEq] at hr
        | L => exact absurd hp (H q h w p hq _ w' q')

theorem round_back {M : TM m n} {q q' : Fin m} {L : List (Fin n)} {h l' h' : Fin n}
    (r : List (Fin n)) (hr : round M q (L.headD (blank n)) h = .back q' l' h') :
    (run M 1 (conf q L h r)).isHalted = false ∧
      ∀ j, run M (j + 2) (conf q L h r) = run M j (conf q' (l' :: L.tail) h' r) := by
  cases hq : M.trans q h with
  | halt => simp only [round, hq, reduceCtorEq] at hr
  | step w d p =>
    cases d with
    | R => simp only [round, hq, reduceCtorEq] at hr
    | L =>
      have h1 : step M (conf q L h r) = conf p L.tail (L.headD (blank n)) (w :: r) := by
        rw [step_running_step hq]
        exact congrArg (Config.running p) (Tape.moveLeft_mk L w r)
      cases hp : M.trans p (L.headD (blank n)) with
      | halt => simp only [round, hq, hp, reduceCtorEq] at hr
      | step w' d' q'' =>
        cases d' with
        | L => simp only [round, hq, hp, reduceCtorEq] at hr
        | R =>
          simp only [round, hq, hp, Round.back.injEq] at hr
          obtain ⟨e1, e2, e3⟩ := hr
          subst e1 e2 e3
          have h2 : step M (conf p L.tail (L.headD (blank n)) (w :: r)) =
              conf q'' (w' :: L.tail) w r := by
            rw [step_running_step hp]
            rfl
          refine ⟨?_, ?_⟩
          · show (step M (conf q L h r)).isHalted = false
            rw [h1]
            rfl
          · intro j
            show run M j (step M (step M (conf q L h r))) = _
            rw [h1, h2]

theorem round_adv {M : TM m n} {q q' : Fin m} {L : List (Fin n)} {h l' : Fin n}
    (r : List (Fin n)) (hr : round M q (L.headD (blank n)) h = .adv q' l') :
    ∀ j, run M (j + 1) (conf q L h r) =
      run M j (conf q' (l' :: L) (r.headD (blank n)) r.tail) := by
  cases hq : M.trans q h with
  | halt => simp only [round, hq, reduceCtorEq] at hr
  | step w d p =>
    cases d with
    | R =>
      simp only [round, hq, Round.adv.injEq] at hr
      obtain ⟨e1, e2⟩ := hr
      subst e1 e2
      intro j
      show run M j (step M (conf q L h r)) = _
      rw [step_running_step hq]
      exact congrArg (fun t => run M j (Config.running p t)) (Tape.moveRight_mk L w r)
    | L =>
      cases hp : M.trans p (L.headD (blank n)) with
      | halt => simp only [round, hq, hp, reduceCtorEq] at hr
      | step w' d' q'' => cases d' <;> simp only [round, hq, hp, reduceCtorEq] at hr

/-! ## Settling one frontier cell -/

/-- What happens at a frontier cell. -/
inductive Out (m n : Nat) where
  /-- The machine halts. -/
  | halt
  /-- The machine never halts and never leaves the two cells. -/
  | loop
  /-- The head moves on to the next cell: new state and the cell behind. -/
  | adv (q : Fin m) (l : Fin n)

/-- Up to `k` rounds at one frontier cell. -/
def window (M : TM m n) : Nat → Fin m → Fin n → Fin n → Out m n
  | 0, _, _, _ => .loop
  | k + 1, q, l, h =>
    match round M q l h with
    | .halt => .halt
    | .adv q' l' => .adv q' l'
    | .back q' l' h' => window M k q' l' h'

/-- Every triple (state, cell behind the head, cell under the head). -/
def allW (m n : Nat) : List (Fin m × Fin n × Fin n) :=
  (List.finRange m).flatMap fun q =>
    (List.finRange n).flatMap fun l => (List.finRange n).map fun h => (q, l, h)

omit [NeZero n] in
theorem mem_allW (x : Fin m × Fin n × Fin n) : x ∈ allW m n := by
  obtain ⟨q, l, h⟩ := x
  refine List.mem_flatMap.2 ⟨q, List.mem_finRange q, ?_⟩
  refine List.mem_flatMap.2 ⟨l, List.mem_finRange l, ?_⟩
  exact List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩

/-- Rounds a frontier cell is given: one per triple. -/
def fuelW (m n : Nat) : Nat := (allW m n).length

/-- The round as a partial map on triples: defined when the head comes back. -/
def backW (M : TM m n) (x : Fin m × Fin n × Fin n) : Option (Fin m × Fin n × Fin n) :=
  match round M x.1 x.2.1 x.2.2 with
  | .back q' l' h' => some (q', l', h')
  | _ => none

omit [NeZero n] in
theorem window_loop_iff (M : TM m n) :
    ∀ (k : Nat) (q : Fin m) (l h : Fin n),
      window M k q l h = .loop ↔ Orbit.iter (backW M) k (q, l, h) ≠ none := by
  intro k
  induction k with
  | zero =>
    intro q l h
    exact ⟨fun _ => Option.some_ne_none _, fun _ => rfl⟩
  | succ k ih =>
    intro q l h
    cases hr : round M q l h with
    | halt =>
      simp only [window, Orbit.iter, backW, hr]
      exact ⟨fun hh => (nomatch hh), fun hh => absurd rfl hh⟩
    | adv q' l' =>
      simp only [window, Orbit.iter, backW, hr]
      exact ⟨fun hh => (nomatch hh), fun hh => absurd rfl hh⟩
    | back q' l' h' =>
      simp only [window, Orbit.iter, backW, hr]
      exact ih q' l' h'

theorem window_halt {M : TM m n} (H : NoTwoLeft M) (r : List (Fin n)) :
    ∀ (k : Nat) (q : Fin m) (L : List (Fin n)) (h : Fin n),
      window M k q (L.headD (blank n)) h = .halt → Halts M (conf q L h r) := by
  intro k
  induction k with
  | zero =>
    intro q L h hw
    exact nomatch hw
  | succ k ih =>
    intro q L h hw
    cases hr : round M q (L.headD (blank n)) h with
    | halt => exact round_halt H r hr
    | adv q' l' =>
      simp only [window, hr] at hw
      exact nomatch hw
    | back q' l' h' =>
      simp only [window, hr] at hw
      obtain ⟨j, hj⟩ := ih q' (l' :: L.tail) h' hw
      refine ⟨j + 2, ?_⟩
      rw [(round_back r hr).2 j]
      exact hj

/-- When the head moves on, the old configuration halts exactly when the new
    one does, and the new one does so sooner. -/
theorem window_adv {M : TM m n} (r : List (Fin n)) :
    ∀ (k : Nat) (q : Fin m) (L : List (Fin n)) (h : Fin n) (q' : Fin m) (l' : Fin n),
      window M k q (L.headD (blank n)) h = .adv q' l' →
      ∃ L' : List (Fin n), L'.headD (blank n) = l' ∧
        (Halts M (conf q' L' (r.headD (blank n)) r.tail) → Halts M (conf q L h r)) ∧
        (∀ j, (run M j (conf q L h r)).isHalted = true →
          ∃ j', j' < j ∧ (run M j' (conf q' L' (r.headD (blank n)) r.tail)).isHalted = true) := by
  intro k
  induction k with
  | zero =>
    intro q L h q' l' hw
    exact nomatch hw
  | succ k ih =>
    intro q L h q' l' hw
    cases hr : round M q (L.headD (blank n)) h with
    | halt =>
      simp only [window, hr] at hw
      exact nomatch hw
    | adv q1 l1 =>
      simp only [window, hr, Out.adv.injEq] at hw
      obtain ⟨e1, e2⟩ := hw
      subst e1 e2
      have hrun := round_adv r hr
      refine ⟨l1 :: L, rfl, ?_, ?_⟩
      · rintro ⟨j, hj⟩
        refine ⟨j + 1, ?_⟩
        rw [hrun j]
        exact hj
      · intro j hj
        cases j with
        | zero => exact absurd hj Bool.false_ne_true
        | succ j =>
          rw [hrun j] at hj
          exact ⟨j, Nat.lt_succ_self j, hj⟩
    | back q1 l1 h1 =>
      simp only [window, hr] at hw
      obtain ⟨hone, hrun⟩ := round_back r hr
      obtain ⟨L', hL', hto, hfrom⟩ := ih q1 (l1 :: L.tail) h1 q' l' hw
      refine ⟨L', hL', ?_, ?_⟩
      · intro hh
        obtain ⟨j, hj⟩ := hto hh
        refine ⟨j + 2, ?_⟩
        rw [hrun j]
        exact hj
      · intro j hj
        cases j with
        | zero => exact absurd hj Bool.false_ne_true
        | succ j =>
          cases j with
          | zero =>
            rw [hone] at hj
            exact absurd hj Bool.false_ne_true
          | succ j =>
            rw [hrun j] at hj
            obtain ⟨j', hlt, hj'⟩ := hfrom j hj
            exact ⟨j', by omega, hj'⟩

/-- A configuration that halts leaves its frontier cell after some number of
    rounds. -/
theorem window_ne_loop_of_halts {M : TM m n} (r : List (Fin n)) :
    ∀ (j : Nat) (q : Fin m) (L : List (Fin n)) (h : Fin n),
      (run M j (conf q L h r)).isHalted = true →
      ∃ k, window M k q (L.headD (blank n)) h ≠ .loop := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro q L h hj
    cases hr : round M q (L.headD (blank n)) h with
    | halt =>
      refine ⟨1, ?_⟩
      simp only [window, hr]
      exact fun hh => nomatch hh
    | adv q' l' =>
      refine ⟨1, ?_⟩
      simp only [window, hr]
      exact fun hh => nomatch hh
    | back q' l' h' =>
      obtain ⟨hone, hrun⟩ := round_back r hr
      cases j with
      | zero => exact absurd hj Bool.false_ne_true
      | succ j =>
        cases j with
        | zero =>
          rw [hone] at hj
          exact absurd hj Bool.false_ne_true
        | succ j =>
          rw [hrun j] at hj
          obtain ⟨k, hk⟩ := ih j (by omega) q' (l' :: L.tail) h' hj
          refine ⟨k + 1, ?_⟩
          simp only [window, hr]
          exact hk

/-- With one round per triple, running out of rounds means the two cells
    repeat forever. -/
theorem window_loop {M : TM m n} (r : List (Fin n)) (q : Fin m) (L : List (Fin n)) (h : Fin n)
    (hw : window M (fuelW m n) q (L.headD (blank n)) h = .loop) :
    ¬ Halts M (conf q L h r) := by
  rintro ⟨j, hj⟩
  obtain ⟨k, hk⟩ := window_ne_loop_of_halts r j q L h hj
  have hend : ∃ k, Orbit.iter (backW M) k (q, L.headD (blank n), h) = none := by
    refine ⟨k, ?_⟩
    cases hi : Orbit.iter (backW M) k (q, L.headD (blank n), h) with
    | none => rfl
    | some x =>
      refine absurd ((window_loop_iff M k q _ h).2 ?_) hk
      rw [hi]
      exact Option.some_ne_none x
  have hb := Orbit.iter_bound (backW M) (allW m n) mem_allW _ hend
  exact (window_loop_iff M (fuelW m n) q _ h).1 hw hb

/-! ## The blank tape beyond the input

Once the right half of the tape is used up every new cell is blank, so the
pair (state, cell behind the head) at each new cell determines the next. -/

/-- Follow the head over up to `k` blank cells. -/
def sea (M : TM m n) : Nat → Fin m → Fin n → Bool
  | 0, _, _ => false
  | k + 1, q, l =>
    match window M (fuelW m n) q l (blank n) with
    | .halt => true
    | .loop => false
    | .adv q' l' => sea M k q' l'

/-- Every pair (state, cell behind the head). -/
def allV (m n : Nat) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun q => (List.finRange n).map fun l => (q, l)

omit [NeZero n] in
theorem mem_allV (x : Fin m × Fin n) : x ∈ allV m n := by
  obtain ⟨q, l⟩ := x
  refine List.mem_flatMap.2 ⟨q, List.mem_finRange q, ?_⟩
  exact List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩

/-- Blank cells the head is followed over: one per pair. -/
def fuelV (m n : Nat) : Nat := (allV m n).length

/-- The step from one blank cell to the next as a partial map on pairs. -/
def advV (M : TM m n) (x : Fin m × Fin n) : Option (Fin m × Fin n) :=
  match window M (fuelW m n) x.1 x.2 (blank n) with
  | .adv q' l' => some (q', l')
  | _ => none

theorem sea_sound {M : TM m n} (H : NoTwoLeft M) :
    ∀ (k : Nat) (q : Fin m) (L : List (Fin n)),
      sea M k q (L.headD (blank n)) = true → Halts M (conf q L (blank n) []) := by
  intro k
  induction k with
  | zero =>
    intro q L hs
    exact absurd hs Bool.false_ne_true
  | succ k ih =>
    intro q L hs
    cases hw : window M (fuelW m n) q (L.headD (blank n)) (blank n) with
    | halt => exact window_halt H [] _ q L _ hw
    | loop =>
      simp only [sea, hw] at hs
      exact absurd hs Bool.false_ne_true
    | adv q' l' =>
      simp only [sea, hw] at hs
      obtain ⟨L', hL', hto, _⟩ := window_adv [] _ q L _ q' l' hw
      subst hL'
      exact hto (ih q' L' hs)

theorem sea_of_halts {M : TM m n} :
    ∀ (j : Nat) (q : Fin m) (L : List (Fin n)),
      (run M j (conf q L (blank n) [])).isHalted = true →
      ∃ k, sea M k q (L.headD (blank n)) = true := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro q L hj
    cases hw : window M (fuelW m n) q (L.headD (blank n)) (blank n) with
    | halt =>
      refine ⟨1, ?_⟩
      simp only [sea, hw]
    | loop => exact absurd ⟨j, hj⟩ (window_loop [] q L _ hw)
    | adv q' l' =>
      obtain ⟨L', hL', _, hfrom⟩ := window_adv [] _ q L _ q' l' hw
      subst hL'
      obtain ⟨j', hlt, hj'⟩ := hfrom j hj
      obtain ⟨k, hk⟩ := ih j' hlt q' L' hj'
      refine ⟨k + 1, ?_⟩
      simp only [sea, hw]
      exact hk

theorem sea_false_of_iter (M : TM m n) :
    ∀ (k : Nat) (q : Fin m) (l : Fin n),
      Orbit.iter (advV M) k (q, l) ≠ none → sea M k q l = false := by
  intro k
  induction k with
  | zero =>
    intro q l _
    rfl
  | succ k ih =>
    intro q l hi
    cases hw : window M (fuelW m n) q l (blank n) with
    | halt =>
      simp only [Orbit.iter, advV, hw] at hi
      exact absurd rfl hi
    | loop => simp only [sea, hw]
    | adv q' l' =>
      simp only [Orbit.iter, advV, hw] at hi
      simp only [sea, hw]
      exact ih q' l' hi

theorem sea_of_iter_none (M : TM m n) :
    ∀ (N : Nat) (q : Fin m) (l : Fin n),
      Orbit.iter (advV M) N (q, l) = none → (∃ k, sea M k q l = true) → sea M N q l = true := by
  intro N
  induction N with
  | zero =>
    intro q l hi _
    exact absurd hi (Option.some_ne_none _)
  | succ N ih =>
    intro q l hi hex
    obtain ⟨k, hk⟩ := hex
    cases hw : window M (fuelW m n) q l (blank n) with
    | halt => simp only [sea, hw]
    | loop =>
      cases k with
      | zero => exact absurd hk Bool.false_ne_true
      | succ k =>
        simp only [sea, hw] at hk
        exact absurd hk Bool.false_ne_true
    | adv q' l' =>
      simp only [Orbit.iter, advV, hw] at hi
      cases k with
      | zero => exact absurd hk Bool.false_ne_true
      | succ k =>
        simp only [sea, hw] at hk
        simp only [sea, hw]
        exact ih q' l' hi ⟨k, hk⟩

theorem sea_complete {M : TM m n} (q : Fin m) (L : List (Fin n))
    (hh : Halts M (conf q L (blank n) [])) :
    sea M (fuelV m n) q (L.headD (blank n)) = true := by
  obtain ⟨j, hj⟩ := hh
  obtain ⟨k, hk⟩ := sea_of_halts j q L hj
  have hend : ∃ k, Orbit.iter (advV M) k (q, L.headD (blank n)) = none := by
    refine ⟨k, ?_⟩
    cases hi : Orbit.iter (advV M) k (q, L.headD (blank n)) with
    | none => rfl
    | some x =>
      have hf := sea_false_of_iter M k q (L.headD (blank n))
        (by rw [hi]; exact Option.some_ne_none x)
      rw [hf] at hk
      exact absurd hk Bool.false_ne_true
  have hb := Orbit.iter_bound (advV M) (allV m n) mem_allV _ hend
  exact sea_of_iter_none M (fuelV m n) q _ hb ⟨k, hk⟩

/-! ## The decider -/

/-- Follow the head across the right half of the tape, one frontier cell at a
    time, and then over the blank tape. -/
def go (M : TM m n) : Fin m → Fin n → Fin n → List (Fin n) → Bool
  | q, l, h, [] =>
    match window M (fuelW m n) q l h with
    | .halt => true
    | .loop => false
    | .adv q' l' => sea M (fuelV m n) q' l'
  | q, l, h, x :: r =>
    match window M (fuelW m n) q l h with
    | .halt => true
    | .loop => false
    | .adv q' l' => go M q' l' x r

theorem go_spec {M : TM m n} (H : NoTwoLeft M) :
    ∀ (r : List (Fin n)) (q : Fin m) (L : List (Fin n)) (h : Fin n),
      go M q (L.headD (blank n)) h r = true ↔ Halts M (conf q L h r) := by
  intro r
  induction r with
  | nil =>
    intro q L h
    cases hw : window M (fuelW m n) q (L.headD (blank n)) h with
    | halt =>
      simp only [go, hw]
      exact ⟨fun _ => window_halt H [] _ q L h hw, fun _ => trivial⟩
    | loop =>
      simp only [go, hw]
      exact ⟨fun hh => absurd hh Bool.false_ne_true,
        fun hh => absurd hh (window_loop [] q L h hw)⟩
    | adv q' l' =>
      simp only [go, hw]
      obtain ⟨L', hL', hto, hfrom⟩ := window_adv [] _ q L h q' l' hw
      subst hL'
      constructor
      · intro hs
        exact hto (sea_sound H _ q' L' hs)
      · rintro ⟨j, hj⟩
        obtain ⟨j', _, hj'⟩ := hfrom j hj
        exact sea_complete q' L' ⟨j', hj'⟩
  | cons x r ih =>
    intro q L h
    cases hw : window M (fuelW m n) q (L.headD (blank n)) h with
    | halt =>
      simp only [go, hw]
      exact ⟨fun _ => window_halt H (x :: r) _ q L h hw, fun _ => trivial⟩
    | loop =>
      simp only [go, hw]
      exact ⟨fun hh => absurd hh Bool.false_ne_true,
        fun hh => absurd hh (window_loop (x :: r) q L h hw)⟩
    | adv q' l' =>
      simp only [go, hw]
      obtain ⟨L', hL', hto, hfrom⟩ := window_adv (x :: r) _ q L h q' l' hw
      subst hL'
      constructor
      · intro hs
        exact hto ((ih q' L' x).1 hs)
      · rintro ⟨j, hj⟩
        obtain ⟨j', _, hj'⟩ := hfrom j hj
        exact (ih q' L' x).2 ⟨j', hj'⟩

/-- The halting decider for a machine that never moves left twice in a row. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  go M q (t.left.headD (blank n)) t.head t.right

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine that never moves left twice in a row. -/
theorem machineDecidedBy (M : TM m n) (H : NoTwoLeft M) : MachineDecidedBy M (decide M) := by
  intro q t
  obtain ⟨L, h, r⟩ := t
  exact go_spec H r q L h

/-! ## Either direction -/

/-- The decider for a machine that never moves left twice in a row or never
    moves right twice in a row. -/
def decideEither (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if noTwoLeftB M then decide M q t else decide M.reflect q t.reflect

/-- Halting is decidable for every machine that passes `noTwoLeftB` or whose
    mirror image does. -/
theorem machineDecidedBy_either (M : TM m n)
    (h : (noTwoLeftB M || noTwoLeftB M.reflect) = true) :
    MachineDecidedBy M (decideEither M) := by
  intro q t
  unfold decideEither
  cases hL : noTwoLeftB M with
  | true => exact machineDecidedBy M (noTwoLeft_of_check M hL) q t
  | false =>
    rw [hL, Bool.false_or] at h
    have hd := machineDecidedBy M.reflect (noTwoLeft_of_check M.reflect h) q t.reflect
    exact hd.trans (haltsFrom_reflect M q t)

/-- The machines that never move left twice in a row or never move right twice
    in a row, as a family. -/
def family : Family m n where
  test M := noTwoLeftB M || noTwoLeftB M.reflect
  decide := decideEither
  sound := machineDecidedBy_either

end Frontier

end Utmost
