import Utmost.Exempt
import Utmost.Blanks
import Utmost.Cell

/-!
# `---1LB_1LB0LC_1LA0RD_1RC1RD`: decided by a rank with the D-visits exempt

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 255,871,623), H6's sibling
(`decidability/targets/4x2-h6s.md`). `A`: 0 halts, 1 → 1LB. `B`: 0 → 1LB, 1 → 0LC.
`C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RC, 1 → 1RD. It differs from H6 only in `B0`, and unlike H6 it
does not halt everywhere: `B` on a blank with a blank left half-tape walks left for ever.

**The reduction.** With the configurations `D:.*01[0]` exempt (`D` on a blank with only blanks
to its right and `1 0` to its left: a *D-visit*), the rank search finds a closed set and a rank
of seven levels. The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '---1LB_1LB0LC_1LA0RD_1RC1RD' --sweep --exempt 'D:.*01[0]' --lean machine
```

unchanged. The rest proves that every D-visit halts or enters the closed set (`dv_all`).

**Units and the recursion.** Read the tape left of a D-visit's `1 0`, nearest first, as *units*
`1 0^m 1 0` (the letter `m`; `m = 0` is the run `1 1`), possibly a *dangling* `1 0^d`, and then
the rest. A state is `(U, D)`: the letters `U` and the dangling count `D` (`St`). Working off a
run of `v` ones and `s` blanks from a state is the job `.rn v s q` (`J`, `Ev`): a run `1` adds a
dangling unit or closes one, a run `2` adds the letter `0`, and a longer run is a *turn*, which
rewrites the units `U` and the turned letter `y` as runs `m + 2`, one per letter
(`imgC (U ++ [y])`, `turnM`), and these are worked off from the empty state in turn: a fold
`.fd ([], none) (U ++ [y])` over the letters, each a run `m + 2`. So a turn is a recursive call.
`sim` checks the recursion against the machine.

**Termination.** No measure falls at every call; the proof is that the recursion is finite-state
up to an *inert prefix*. A word in `(0 | 1 1)*` (`InertN`) in front of a state rides along every
derivation and comes out as another inert word (`transp`), so a state is an inert prefix and one
of twelve core classes or the family `2 0^k` (`Core`), and the result of a class's callee is an
inert prefix and one of eight result classes (`RC`). The table (`callee`, `a0`, `rc_mg`,
`rc_tn`, `rc_e1`) is twelve callees on words of up to three letters, the family
`F (2 0^j) = 0 1 0^j`, and six halting words, computed by `ev`. Every fold from a class then
halts or returns a class (`run_ok`, `fd_ok`), by induction on the words and the run lengths,
and so every run from every state has an outcome (`rn_total`).
-/

namespace Decidability.M4N2.Halters.H6s

/-! ## The recursion on unit words -/

/-- A state: the letters of the spent units, nearest first, and the blank count of a dangling
    unit. -/
abbrev St := List Nat × Option Nat

/-- A run `1` followed by `s` blanks. -/
def one1 : St → Nat → Option St
  | (U, none), s => some (U, some s)
  | (U, some d), 1 => some (U ++ [d], none)
  | _, _ => none

/-- A run `1` followed by one blank (`one1 · 1`). -/
def push1 : St → St
  | (U, none) => (U, some 1)
  | (U, some d) => (U ++ [d], none)

theorem one1_one (q : St) : one1 q 1 = some (push1 q) := by
  rcases q with ⟨U, _ | d⟩ <;> rfl

/-- The turned letter: the dangling count, or `0` for a third `1`. -/
def ylet : Option Nat → Nat
  | none => 0
  | some d => d

/-- Jobs: a fold over letters (each a run `m + 2` and one blank), a run of `v` ones and `s`
    blanks, and the rest of a turned run (`w` ones and `s` blanks after the run `1` a turn
    leaves). -/
inductive J where
  | fd : St → List Nat → J
  | rn : Nat → Nat → St → J
  | tl : Nat → Nat → St → J

/-- The outcome of a job: `some` a state, or `none` if the machine halts. -/
inductive Ev : J → Option St → Prop
  | nil (q : St) : Ev (.fd q []) (some q)
  | cons {q q' : St} {m : Nat} {W : List Nat} {r : Option St} :
      Ev (.rn (m + 2) 1 q) (some q') → Ev (.fd q' W) r → Ev (.fd q (m :: W)) r
  | consh {q : St} {m : Nat} {W : List Nat} :
      Ev (.rn (m + 2) 1 q) none → Ev (.fd q (m :: W)) none
  | one (s : Nat) (q : St) : Ev (.rn 1 (s + 1) q) (one1 q (s + 1))
  | two (U : List Nat) : Ev (.rn 2 1 (U, none)) (some (U ++ [0], none))
  | twoh (U : List Nat) (s : Nat) : Ev (.rn 2 (s + 2) (U, none)) none
  | t3 {U : List Nat} {w s : Nat} {X : St} {r : Option St} :
      Ev (.fd ([], none) (U ++ [0])) (some X) → Ev (.tl w s X) r →
      Ev (.rn (w + 3) s (U, none)) r
  | t3h {U : List Nat} {w s : Nat} :
      Ev (.fd ([], none) (U ++ [0])) none → Ev (.rn (w + 3) s (U, none)) none
  | tp {U : List Nat} {d w s : Nat} {X : St} {r : Option St} :
      Ev (.fd ([], none) (U ++ [d])) (some X) → Ev (.tl w s X) r →
      Ev (.rn (w + 2) s (U, some d)) r
  | tph {U : List Nat} {d w s : Nat} :
      Ev (.fd ([], none) (U ++ [d])) none → Ev (.rn (w + 2) s (U, some d)) none
  | tl0 (s : Nat) (X : St) : Ev (.tl 0 s X) (one1 X (s + 1))
  | tls {w s : Nat} {X : St} {r : Option St} :
      Ev (.rn (w + 1) s (push1 X)) r → Ev (.tl (w + 1) s X) r

/-! ## An evaluator, for the finitely many words computed outright -/

def ev : Nat → J → Option (Option St)
  | 0, _ => none
  | _ + 1, .fd q [] => some (some q)
  | k + 1, .fd q (m :: W) =>
    match ev k (.rn (m + 2) 1 q) with
    | some (some q') => ev k (.fd q' W)
    | some none => some none
    | none => none
  | _ + 1, .rn 1 (s + 1) q => some (one1 q (s + 1))
  | _ + 1, .rn 2 1 (U, none) => some (some (U ++ [0], none))
  | _ + 1, .rn 2 (_ + 2) (_, none) => some none
  | k + 1, .rn (w + 3) s (U, none) =>
    match ev k (.fd ([], none) (U ++ [0])) with
    | some (some X) => ev k (.tl w s X)
    | some none => some none
    | none => none
  | k + 1, .rn (w + 2) s (U, some d) =>
    match ev k (.fd ([], none) (U ++ [d])) with
    | some (some X) => ev k (.tl w s X)
    | some none => some none
    | none => none
  | _ + 1, .tl 0 s X => some (one1 X (s + 1))
  | k + 1, .tl (w + 1) s X => ev k (.rn (w + 1) s (push1 X))
  | _ + 1, _ => none

theorem ev_sound : ∀ (k : Nat) (j : J) (r : Option St), ev k j = some r → Ev j r
  | 0, _, _, h => by simp [ev] at h
  | k + 1, .fd q [], r, h => by
    simp only [ev, Option.some.injEq] at h
    subst h
    exact Ev.nil q
  | k + 1, .fd q (m :: W), r, h => by
    simp only [ev] at h
    split at h
    · next q' heq => exact Ev.cons (ev_sound k _ _ heq) (ev_sound k _ _ h)
    · next heq => cases h; exact Ev.consh (ev_sound k _ _ heq)
    · cases h
  | k + 1, .rn 0 s q, r, h => by simp [ev] at h
  | k + 1, .rn 1 0 q, r, h => by simp [ev] at h
  | k + 1, .rn 1 (s + 1) q, r, h => by
    simp only [ev, Option.some.injEq] at h
    subst h
    exact Ev.one s q
  | k + 1, .rn 2 0 (U, none), r, h => by simp [ev] at h
  | k + 1, .rn 2 1 (U, none), r, h => by
    simp only [ev, Option.some.injEq] at h
    subst h
    exact Ev.two U
  | k + 1, .rn 2 (s + 2) (U, none), r, h => by
    simp only [ev, Option.some.injEq] at h
    subst h
    exact Ev.twoh U s
  | k + 1, .rn (w + 3) s (U, none), r, h => by
    simp only [ev] at h
    split at h
    · next X heq => exact Ev.t3 (ev_sound k _ _ heq) (ev_sound k _ _ h)
    · next heq => cases h; exact Ev.t3h (ev_sound k _ _ heq)
    · cases h
  | k + 1, .rn (w + 2) s (U, some d), r, h => by
    simp only [ev] at h
    split at h
    · next X heq => exact Ev.tp (ev_sound k _ _ heq) (ev_sound k _ _ h)
    · next heq => cases h; exact Ev.tph (ev_sound k _ _ heq)
    · cases h
  | k + 1, .tl 0 s X, r, h => by
    simp only [ev, Option.some.injEq] at h
    subst h
    exact Ev.tl0 s X
  | k + 1, .tl (w + 1) s X, r, h => by
    simp only [ev] at h
    exact Ev.tls (ev_sound k _ _ h)

theorem f11 : Ev (.fd ([], none) [1, 1]) (some ([0, 0, 1, 1], none)) := ev_sound 40 _ _ (by decide)
theorem f121 : Ev (.fd ([], none) [1, 2, 1]) (some ([0,0,0,0,0,0,0,0,1,1,0,1,1], none)) := ev_sound 60 _ _ (by decide)

/-! ## Folds -/

theorem fd_append : ∀ (A : List Nat) {q q' : St} {B : List Nat} {r : Option St},
    Ev (.fd q A) (some q') → Ev (.fd q' B) r → Ev (.fd q (A ++ B)) r
  | [], q, q', B, r, h1, h2 => by
    cases h1
    exact h2
  | m :: A, q, q', B, r, h1, h2 => by
    cases h1 with
    | cons ha hb => exact Ev.cons ha (fd_append A hb h2)

theorem fd_append_halt : ∀ (A : List Nat) {q : St} (B : List Nat),
    Ev (.fd q A) none → Ev (.fd q (A ++ B)) none
  | [], q, B, h => by cases h
  | m :: A, q, B, h => by
    cases h with
    | cons ha hb => exact Ev.cons ha (fd_append_halt A B hb)
    | consh ha => exact Ev.consh ha

/-! ## Inert prefixes -/

def pre (P : List Nat) (q : St) : St := (P ++ q.1, q.2)

def J.pre (P : List Nat) : J → J
  | .fd q W => .fd (_root_.Decidability.M4N2.Halters.H6s.pre P q) W
  | .rn v s q => .rn v s (_root_.Decidability.M4N2.Halters.H6s.pre P q)
  | .tl w s X => .tl w s (_root_.Decidability.M4N2.Halters.H6s.pre P X)

theorem one1_pre (P : List Nat) (q : St) (s : Nat) :
    one1 (pre P q) s = (one1 q s).map (pre P) := by
  rcases q with ⟨U, _ | d⟩
  · rfl
  · rcases s with _ | _ | s
    · rfl
    · show some ((P ++ U) ++ [d], none) = some (P ++ (U ++ [d]), none)
      rw [List.append_assoc]
    · rfl

theorem push1_pre (P : List Nat) (q : St) : push1 (pre P q) = pre P (push1 q) := by
  rcases q with ⟨U, _ | d⟩
  · rfl
  · show ((P ++ U) ++ [d], none) = (P ++ (U ++ [d]), none)
    rw [List.append_assoc]

/-- Words in `(0 | 1 1)*`, built from the far end, with their number of `1 1` blocks. -/
inductive InertN : Nat → List Nat → Prop
  | nil : InertN 0 []
  | z {n : Nat} {P : List Nat} : InertN n P → InertN n (P ++ [0])
  | e {n : Nat} {P : List Nat} : InertN n P → InertN (n + 1) (P ++ [1, 1])

/-- Every inert word of `n` blocks works off to an inert word of `n` blocks, with no dangling
    run. -/
def IAll (n : Nat) : Prop :=
  ∀ P, InertN n P → ∃ P', InertN n P' ∧ Ev (.fd ([], none) P) (some (P', none))

/-- Transparency at `n` blocks: an inert prefix rides along every derivation. -/
theorem transp_n (n : Nat) (hI : IAll n) {j : J} {r : Option St} (h : Ev j r) :
    ∀ P, InertN n P → ∃ P', InertN n P' ∧ Ev (j.pre P) (r.map (pre P')) := by
  induction h with
  | nil q => exact fun P hP => ⟨P, hP, Ev.nil _⟩
  | cons _ _ ih1 ih2 =>
    intro P hP
    obtain ⟨P1, hP1, e1⟩ := ih1 P hP
    obtain ⟨P2, hP2, e2⟩ := ih2 P1 hP1
    exact ⟨P2, hP2, Ev.cons e1 e2⟩
  | consh _ ih1 =>
    intro P hP
    obtain ⟨_, _, e1⟩ := ih1 P hP
    exact ⟨P, hP, Ev.consh e1⟩
  | one s q =>
    intro P hP
    refine ⟨P, hP, ?_⟩
    show Ev (.rn 1 (s + 1) (pre P q)) _
    rw [← one1_pre]
    exact Ev.one s _
  | two U =>
    intro P hP
    refine ⟨P, hP, ?_⟩
    show Ev (.rn 2 1 (P ++ U, none)) (some (P ++ (U ++ [0]), none))
    rw [← List.append_assoc]
    exact Ev.two _
  | twoh U s => exact fun P hP => ⟨P, hP, Ev.twoh _ s⟩
  | t3 _ _ ih1 ih2 =>
    rename_i U w s X r _ _
    intro P hP
    obtain ⟨P0, hP0, f0⟩ := hI P hP
    obtain ⟨P1, hP1, e1⟩ := ih1 P0 hP0
    obtain ⟨P2, hP2, e2⟩ := ih2 P1 hP1
    refine ⟨P2, hP2, Ev.t3 ?_ e2⟩
    rw [List.append_assoc]
    have e1' : Ev (.fd (P0, none) (U ++ [0])) (some (pre P1 X)) := by
      have h := e1
      simp only [J.pre, pre, List.append_nil] at h
      exact h
    exact fd_append P f0 e1'
  | t3h _ ih1 =>
    rename_i U w s _
    intro P hP
    obtain ⟨P0, hP0, f0⟩ := hI P hP
    obtain ⟨_, _, e1⟩ := ih1 P0 hP0
    refine ⟨P, hP, Ev.t3h ?_⟩
    rw [List.append_assoc]
    have e1' : Ev (.fd (P0, none) (U ++ [0])) none := by
      have h := e1
      simp only [J.pre, pre, List.append_nil, Option.map_none] at h
      exact h
    exact fd_append P f0 e1'
  | tp _ _ ih1 ih2 =>
    rename_i U d w s X r _ _
    intro P hP
    obtain ⟨P0, hP0, f0⟩ := hI P hP
    obtain ⟨P1, hP1, e1⟩ := ih1 P0 hP0
    obtain ⟨P2, hP2, e2⟩ := ih2 P1 hP1
    refine ⟨P2, hP2, Ev.tp ?_ e2⟩
    rw [List.append_assoc]
    have e1' : Ev (.fd (P0, none) (U ++ [d])) (some (pre P1 X)) := by
      have h := e1
      simp only [J.pre, pre, List.append_nil] at h
      exact h
    exact fd_append P f0 e1'
  | tph _ ih1 =>
    rename_i U d w s _
    intro P hP
    obtain ⟨P0, hP0, f0⟩ := hI P hP
    obtain ⟨_, _, e1⟩ := ih1 P0 hP0
    refine ⟨P, hP, Ev.tph ?_⟩
    rw [List.append_assoc]
    have e1' : Ev (.fd (P0, none) (U ++ [d])) none := by
      have h := e1
      simp only [J.pre, pre, List.append_nil, Option.map_none] at h
      exact h
    exact fd_append P f0 e1'
  | tl0 s X =>
    intro P hP
    refine ⟨P, hP, ?_⟩
    show Ev (.tl 0 s (pre P X)) _
    rw [← one1_pre]
    exact Ev.tl0 s _
  | tls _ ih =>
    intro P hP
    obtain ⟨P1, hP1, e1⟩ := ih P hP
    refine ⟨P1, hP1, Ev.tls ?_⟩
    show Ev (.rn _ _ (push1 (pre P _))) _
    rw [push1_pre]
    exact e1

theorem fd_zero (U : List Nat) :
    Ev (.fd (U, none) [0]) (some (U ++ [0], none)) :=
  Ev.cons (Ev.two U) (Ev.nil _)

theorem iall : ∀ n, IAll n := by
  intro n
  induction n with
  | zero =>
    intro P hP
    suffices h : ∀ k P, InertN k P → k = 0 →
        ∃ P', InertN k P' ∧ Ev (.fd ([], none) P) (some (P', none)) from h 0 P hP rfl
    intro k P hP
    induction hP with
    | nil => exact fun _ => ⟨[], InertN.nil, Ev.nil _⟩
    | z _ ih =>
      intro hk
      obtain ⟨P', hP', f⟩ := ih hk
      exact ⟨P' ++ [0], InertN.z hP', fd_append _ f (fd_zero P')⟩
    | e _ _ => intro hk; exact absurd hk (by omega)
  | succ n ihn =>
    intro P hP
    suffices h : ∀ k P, InertN k P → k = n + 1 →
        ∃ P', InertN k P' ∧ Ev (.fd ([], none) P) (some (P', none)) from h _ P hP rfl
    intro k P hP
    induction hP with
    | nil => intro hk; exact absurd hk (by omega)
    | z _ ih =>
      intro hk
      obtain ⟨P', hP', f⟩ := ih hk
      exact ⟨P' ++ [0], InertN.z hP', fd_append _ f (fd_zero P')⟩
    | @e m P0 hP0 _ =>
      intro hk
      have hm : m = n := by omega
      subst hm
      obtain ⟨P1, hP1, f1⟩ := ihn P0 hP0
      obtain ⟨P2, hP2, f2⟩ := transp_n m ihn f11 P1 hP1
      have f2' : Ev (.fd (P1, none) [1, 1]) (some (P2 ++ [0, 0, 1, 1], none)) := by
        have h := f2
        simp only [J.pre, pre, List.append_nil, Option.map_some] at h
        exact h
      refine ⟨P2 ++ [0, 0, 1, 1], ?_, fd_append _ f1 f2'⟩
      have := InertN.e (InertN.z (InertN.z hP2))
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

def Inert (P : List Nat) : Prop := ∃ n, InertN n P

/-- Transparency: an inert prefix in front of a word rides along its derivation. -/
theorem transp {P : List Nat} (hP : Inert P) {V : List Nat} {r : Option St}
    (h : Ev (.fd ([], none) V) r) :
    ∃ P', Inert P' ∧ Ev (.fd ([], none) (P ++ V)) (r.map (pre P')) := by
  obtain ⟨n, hn⟩ := hP
  obtain ⟨P0, hP0, f0⟩ := iall n P hn
  obtain ⟨P1, hP1, e1⟩ := transp_n n (iall n) h P0 hP0
  refine ⟨P1, ⟨n, hP1⟩, fd_append P f0 ?_⟩
  have h' := e1
  simp only [J.pre, pre, List.append_nil] at h'
  exact h'


theorem inertN_append {n : Nat} {P : List Nat} (hP : InertN n P) :
    ∀ {m : Nat} {Q : List Nat}, InertN m Q → InertN (n + m) (P ++ Q) := by
  intro m Q hQ
  induction hQ with
  | nil => simpa using hP
  | z _ ih =>
    rw [← List.append_assoc]
    exact InertN.z ih
  | e _ ih =>
    rw [← List.append_assoc]
    exact InertN.e ih

theorem inert_append {P Q : List Nat} (hP : Inert P) (hQ : Inert Q) : Inert (P ++ Q) := by
  obtain ⟨n, hn⟩ := hP
  obtain ⟨m, hm⟩ := hQ
  exact ⟨n + m, inertN_append hn hm⟩

/-- Inert words, read from the far end. -/
def inertR : List Nat → Bool
  | [] => true
  | 0 :: L => inertR L
  | 1 :: 1 :: L => inertR L
  | _ => false

theorem inert_of_R : ∀ L : List Nat, inertR L = true → Inert L.reverse
  | [], _ => ⟨0, InertN.nil⟩
  | 0 :: L, h => by
    obtain ⟨n, hn⟩ := inert_of_R L h
    exact ⟨n, by simpa using InertN.z hn⟩
  | 1 :: 1 :: L, h => by
    obtain ⟨n, hn⟩ := inert_of_R L h
    refine ⟨n + 1, ?_⟩
    have := InertN.e hn
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using this
  | [1], h => by simp [inertR] at h
  | 1 :: 0 :: _, h => by simp [inertR] at h
  | 1 :: (_ + 2) :: _, h => by simp [inertR] at h
  | (_ + 2) :: _, h => by simp [inertR] at h

theorem inert_lit (P : List Nat) (h : inertR P.reverse = true) : Inert P := by
  simpa using inert_of_R P.reverse h

theorem inert_nil : Inert [] := ⟨0, InertN.nil⟩

/-! ## The classes -/

/-- The states (with their inert prefix stripped) that the recursion reaches, as in
    `decidability/targets/4x2-h6s.md` §3; `dead` is any state whose callee halts. -/
inductive Core : List Nat → Option Nat → Prop
  | e : Core [] none
  | e1 : Core [] (some 1)
  | e2 : Core [] (some 2)
  | o1 : Core [1] (some 1)
  | o2 : Core [1] (some 2)
  | o : Core [1] none
  | t : Core [2] none
  | x1 : Core [1, 0] (some 1)
  | x2 : Core [1, 0] (some 2)
  | y1 : Core [1, 2] (some 1)
  | y : Core [1, 2] none
  | z (k : Nat) : Core (2 :: List.replicate (k + 1) 0) none
  | dead {R : List Nat} {D : Option Nat} : Ev (.fd ([], none) (R ++ [ylet D])) none → Core R D

/-- What a callee returns, inert prefix stripped. -/
inductive RC : List Nat → Option Nat → Prop
  | e : RC [] none
  | e2 : RC [] (some 2)
  | o : RC [1] none
  | o2 : RC [1] (some 2)
  | x : RC [1, 0] none
  | t1 : RC [2] (some 1)
  | t0 : RC [2, 0] none
  | zz (k : Nat) : RC (1 :: List.replicate (k + 2) 0) none

def Cls (q : St) : Prop := ∃ P R, Inert P ∧ Core R q.2 ∧ q.1 = P ++ R

def Good (r : Option St) : Prop := r = none ∨ ∃ q, r = some q ∧ Cls q

theorem cls_of {P R U : List Nat} {D : Option Nat} (hP : Inert P) (hc : Core R D)
    (he : U = P ++ R) : Cls (U, D) := ⟨P, R, hP, hc, he⟩

theorem good_of {P R U : List Nat} {D : Option Nat} (hP : Inert P) (hc : Core R D)
    (he : U = P ++ R) : Good (some (U, D)) := Or.inr ⟨_, rfl, cls_of hP hc he⟩

theorem dead_of {R : List Nat} {D : Option Nat} (A B : List Nat)
    (hA : Ev (.fd ([], none) A) none) (he : R ++ [ylet D] = A ++ B) : Core R D :=
  Core.dead (he ▸ fd_append_halt A B hA)

/-! ### Words computed outright -/

theorem c0 : Ev (.fd ([], none) [0]) (some ([0], none)) := ev_sound 10 _ _ (by decide)
theorem c1 : Ev (.fd ([], none) [1]) (some ([0], some 2)) := ev_sound 20 _ _ (by decide)
theorem c2 : Ev (.fd ([], none) [2]) (some ([0, 1], none)) := ev_sound 20 _ _ (by decide)
theorem c12 : Ev (.fd ([], none) [1, 2]) (some ([0, 0, 0, 0, 1, 1], some 2)) :=
  ev_sound 40 _ _ (by decide)
theorem c10 : Ev (.fd ([], none) [1, 0]) (some ([0, 0, 1], some 2)) := ev_sound 30 _ _ (by decide)
theorem c20 : Ev (.fd ([], none) [2, 0]) (some ([0, 1, 0], none)) := ev_sound 30 _ _ (by decide)
theorem c101 : Ev (.fd ([], none) [1, 0, 1]) (some ([0, 0, 0, 0, 0, 0, 1, 1, 2], some 1)) :=
  ev_sound 60 _ _ (by decide)
theorem c102 : Ev (.fd ([], none) [1, 0, 2]) (some ([0, 0, 0, 0, 0, 0, 1, 1, 2, 0], none)) :=
  ev_sound 60 _ _ (by decide)
theorem c120 : Ev (.fd ([], none) [1, 2, 0]) (some ([0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1], some 2)) :=
  ev_sound 60 _ _ (by decide)
theorem h100 : Ev (.fd ([], none) [1, 0, 0]) none := ev_sound 40 _ _ (by decide)
theorem h21 : Ev (.fd ([], none) [2, 1]) none := ev_sound 40 _ _ (by decide)
theorem h1010 : Ev (.fd ([], none) [1, 0, 1, 0]) none := ev_sound 200 _ _ (by decide)
theorem h202 : Ev (.fd ([], none) [2, 0, 2]) none := ev_sound 60 _ _ (by decide)
theorem h201 : Ev (.fd ([], none) [2, 0, 1]) none := ev_sound 60 _ _ (by decide)
theorem h1200 : Ev (.fd ([], none) [1, 2, 0, 0]) none := ev_sound 200 _ _ (by decide)

theorem fd_zeros (U : List Nat) : ∀ j : Nat,
    Ev (.fd (U, none) (List.replicate j 0)) (some (U ++ List.replicate j 0, none))
  | 0 => by simpa using Ev.nil (U, none)
  | j + 1 => by
    have h := Ev.cons (W := List.replicate j 0) (Ev.two U) (fd_zeros (U ++ [0]) j)
    simpa only [List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append] using h

theorem c2z (j : Nat) :
    Ev (.fd ([], none) (2 :: List.replicate j 0)) (some ([0, 1] ++ List.replicate j 0, none)) :=
  fd_append [2] c2 (fd_zeros [0, 1] j)


theorem rep_succ' (k : Nat) : List.replicate (k + 1) 0 = List.replicate k 0 ++ [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 0 :: List.replicate (k + 1) 0 = 0 :: List.replicate k 0 ++ [0]
    rw [ih]
    rfl

theorem cls_pre {P : List Nat} (hP : Inert P) {q : St} (h : Cls q) : Cls (pre P q) := by
  obtain ⟨P0, R, hP0, hc, he⟩ := h
  refine ⟨P ++ P0, R, inert_append hP hP0, hc, ?_⟩
  show P ++ q.1 = (P ++ P0) ++ R
  rw [he, List.append_assoc]

theorem good_map {P : List Nat} (hP : Inert P) {r : Option St} (h : Good r) :
    Good (r.map (pre P)) := by
  rcases h with rfl | ⟨q, rfl, hq⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl, cls_pre hP hq⟩

theorem cls_e : Cls ([], none) := ⟨[], [], inert_nil, Core.e, rfl⟩

/-- The callee of every class: halts, or returns a result class behind an inert prefix. -/
def CalleeOK (R : List Nat) (D : Option Nat) : Prop :=
  Ev (.fd ([], none) (R ++ [ylet D])) none ∨
  ∃ P R' D', Inert P ∧ RC R' D' ∧ Ev (.fd ([], none) (R ++ [ylet D])) (some (P ++ R', D'))

theorem callee : ∀ {R : List Nat} {D : Option Nat}, Core R D → CalleeOK R D
  | _, _, .e => Or.inr ⟨[0], [], none, inert_lit _ rfl, RC.e, c0⟩
  | _, _, .e1 => Or.inr ⟨[0], [], some 2, inert_lit _ rfl, RC.e2, c1⟩
  | _, _, .e2 => Or.inr ⟨[0], [1], none, inert_lit _ rfl, RC.o, c2⟩
  | _, _, .o1 => Or.inr ⟨[0, 0, 1, 1], [], none, inert_lit _ rfl, RC.e, f11⟩
  | _, _, .o2 => Or.inr ⟨[0, 0, 0, 0, 1, 1], [], some 2, inert_lit _ rfl, RC.e2, c12⟩
  | _, _, .o => Or.inr ⟨[0, 0], [1], some 2, inert_lit _ rfl, RC.o2, c10⟩
  | _, _, .t => Or.inr ⟨[0], [1, 0], none, inert_lit _ rfl, RC.x, c20⟩
  | _, _, .x1 => Or.inr ⟨[0, 0, 0, 0, 0, 0, 1, 1], [2], some 1, inert_lit _ rfl, RC.t1, c101⟩
  | _, _, .x2 => Or.inr ⟨[0, 0, 0, 0, 0, 0, 1, 1], [2, 0], none, inert_lit _ rfl, RC.t0, c102⟩
  | _, _, .y1 =>
    Or.inr ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1], [], none, inert_lit _ rfl, RC.e, f121⟩
  | _, _, .y =>
    Or.inr ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [1], some 2, inert_lit _ rfl, RC.o2, c120⟩
  | _, _, .z k => by
    refine Or.inr ⟨[0], 1 :: List.replicate (k + 2) 0, none, inert_lit _ rfl, RC.zz k, ?_⟩
    have e : (2 :: List.replicate (k + 1) 0) ++ [ylet none] = 2 :: List.replicate (k + 2) 0 := by
      show 2 :: (List.replicate (k + 1) 0 ++ [0]) = 2 :: List.replicate (k + 2) 0
      rw [← rep_succ']
    rw [e]
    exact c2z (k + 2)
  | _, _, .dead h => Or.inl h

/-- Appending a `0` (a run 2) to a class with no dangling run. -/
theorem a0 : ∀ {R : List Nat}, Core R none →
    ∃ P R', Inert P ∧ Core R' none ∧ R ++ [0] = P ++ R'
  | _, .e => ⟨[0], [], inert_lit _ rfl, Core.e, rfl⟩
  | _, .o => ⟨[], [1, 0], inert_nil, dead_of [1, 0, 0] [] h100 rfl, rfl⟩
  | _, .t => ⟨[], [2, 0], inert_nil, Core.z 0, rfl⟩
  | _, .y => ⟨[], [1, 2, 0], inert_nil, dead_of [1, 2, 0, 0] [] h1200 rfl, rfl⟩
  | _, .z k => by
    refine ⟨[], 2 :: List.replicate (k + 2) 0, inert_nil, Core.z (k + 1), ?_⟩
    show 2 :: (List.replicate (k + 1) 0 ++ [0]) = 2 :: List.replicate (k + 2) 0
    rw [← rep_succ']
  | R, .dead h => ⟨[], R ++ [0], inert_nil, Core.dead (by
      have := fd_append_halt _ [0] h
      simpa only [ylet, List.append_assoc] using this), rfl⟩

theorem zz_dead (k : Nat) (B : List Nat) :
    ∃ A, Ev (.fd ([], none) A) none ∧ (1 :: List.replicate (k + 2) 0) ++ B = A ++ (List.replicate k 0 ++ B) :=
  ⟨[1, 0, 0], h100, by
    show 1 :: 0 :: 0 :: (List.replicate k 0 ++ B) = [1, 0, 0] ++ (List.replicate k 0 ++ B)
    rfl⟩

theorem zz_core (k : Nat) (D : Option Nat) : Core (1 :: List.replicate (k + 2) 0) D := by
  obtain ⟨A, hA, he⟩ := zz_dead k [ylet D]
  exact dead_of A _ hA he

/-- The merge: `one1 ρ 2`. -/
theorem rc_mg : ∀ {R : List Nat} {D : Option Nat}, RC R D → Good (one1 (R, D) 2)
  | _, _, .e => good_of inert_nil Core.e2 rfl
  | _, _, .e2 => Or.inl rfl
  | _, _, .o => good_of inert_nil Core.o2 rfl
  | _, _, .o2 => Or.inl rfl
  | _, _, .x => good_of inert_nil Core.x2 rfl
  | _, _, .t1 => Or.inl rfl
  | _, _, .t0 => good_of inert_nil (dead_of [2, 0, 2] [] h202 rfl) rfl
  | _, _, .zz k => good_of inert_nil (zz_core k _) rfl

/-- A turn then `R 1 1`: `push1 ρ`. -/
theorem rc_tn : ∀ {R : List Nat} {D : Option Nat}, RC R D → Cls (push1 (R, D))
  | _, _, .e => cls_of inert_nil Core.e1 rfl
  | _, _, .e2 => cls_of inert_nil Core.t rfl
  | _, _, .o => cls_of inert_nil Core.o1 rfl
  | _, _, .o2 => cls_of inert_nil Core.y rfl
  | _, _, .x => cls_of inert_nil Core.x1 rfl
  | _, _, .t1 => cls_of inert_nil (dead_of [2, 1] [0] h21 rfl) rfl
  | _, _, .t0 => cls_of inert_nil (dead_of [2, 0, 1] [] h201 rfl) rfl
  | _, _, .zz k => cls_of inert_nil (zz_core k _) rfl

/-- `push1 (push1 ρ)`. -/
theorem rc_e1 : ∀ {R : List Nat} {D : Option Nat}, RC R D → Cls (push1 (push1 (R, D)))
  | _, _, .e => cls_of inert_nil Core.o rfl
  | _, _, .e2 => cls_of inert_nil (dead_of [2, 1] [] h21 rfl) rfl
  | _, _, .o => cls_of (inert_lit [1, 1] rfl) Core.e rfl
  | _, _, .o2 => cls_of inert_nil Core.y1 rfl
  | _, _, .x => cls_of inert_nil (dead_of [1, 0, 1, 0] [] h1010 rfl) rfl
  | _, _, .t1 => cls_of inert_nil (dead_of [2, 1] [1] h21 rfl) rfl
  | _, _, .t0 => cls_of inert_nil (dead_of [2, 0, 1] [0] h201 rfl) rfl
  | _, _, .zz k => by
    show Cls ((1 :: List.replicate (k + 2) 0) ++ [1], none)
    refine cls_of inert_nil (dead_of [1, 0, 0] (List.replicate k 0 ++ [1, 0]) h100 ?_) rfl
    simp [ylet, List.replicate_succ, List.append_assoc]

/-! ### Runs and folds -/

def RunOK (n : Nat) : Prop :=
  ∀ v, 2 ≤ v → v ≤ n → ∀ q, Cls q → ∃ r, Ev (.rn v 1 q) r ∧ Good r

theorem tl_good {n : Nat} (ih : RunOK n) {P R : List Nat} {D : Option Nat} (hP : Inert P)
    (hρ : RC R D) : ∀ w, w ≤ n → ∃ r, Ev (.tl w 1 (P ++ R, D)) r ∧ Good r
  | 0, _ => by
    refine ⟨_, Ev.tl0 1 _, ?_⟩
    have h := good_map hP (rc_mg hρ)
    rw [← one1_pre] at h
    exact h
  | 1, _ => by
    refine ⟨_, Ev.tls (Ev.one 0 _), ?_⟩
    rw [one1_one]
    have h := cls_pre hP (rc_e1 hρ)
    rw [← push1_pre, ← push1_pre] at h
    exact Or.inr ⟨_, rfl, h⟩
  | w + 2, hw => by
    have h := cls_pre hP (rc_tn hρ)
    rw [← push1_pre] at h
    obtain ⟨r, e, g⟩ := ih (w + 2) (by omega) hw _ h
    exact ⟨r, Ev.tls e, g⟩

/-- A callee from a class, with an inert prefix, then `tl`. -/
theorem turn_good {n : Nat} (ih : RunOK n) {P R : List Nat} {D : Option Nat} (hP : Inert P)
    (hc : Core R D) (w : Nat) (hw : w ≤ n) :
    Ev (.fd ([], none) (P ++ R ++ [ylet D])) none ∨
    ∃ X r, Ev (.fd ([], none) (P ++ R ++ [ylet D])) (some X) ∧ Ev (.tl w 1 X) r ∧ Good r := by
  rcases callee hc with h | ⟨P1, R', D', hP1, hρ, h⟩
  · obtain ⟨_, _, e⟩ := transp hP h
    left
    rw [List.append_assoc]
    exact e
  · obtain ⟨P', hP', e⟩ := transp hP h
    obtain ⟨r, et, g⟩ := tl_good ih (inert_append hP' hP1) hρ w hw
    right
    refine ⟨_, r, ?_, et, g⟩
    rw [List.append_assoc]
    have e' : Ev (.fd ([], none) (P ++ (R ++ [ylet D]))) (some ((P' ++ P1) ++ R', D')) := by
      have h2 := e
      simp only [Option.map_some, pre] at h2
      rw [List.append_assoc]
      exact h2
    exact e'

theorem run_ok : ∀ n, RunOK n
  | 0 => fun v hv hn => absurd (Nat.le_trans hv hn) (by omega)
  | n + 1 => by
    intro v hv hvn q hq
    have ih := run_ok n
    obtain ⟨P, R, hP, hc, he⟩ := hq
    rcases q with ⟨U, _ | d⟩
    · simp only at he hc
      subst he
      match v, hv with
      | 2, _ =>
        obtain ⟨P2, R2, hP2, hc2, e2⟩ := a0 hc
        refine ⟨_, Ev.two _, good_of (inert_append hP hP2) hc2 ?_⟩
        rw [List.append_assoc, e2, List.append_assoc]
      | w + 3, _ =>
        rcases turn_good ih hP hc w (by omega) with h | ⟨X, r, h1, h2, g⟩
        · exact ⟨none, Ev.t3h h, Or.inl rfl⟩
        · exact ⟨r, Ev.t3 h1 h2, g⟩
    · simp only at he hc
      subst he
      match v, hv with
      | w + 2, _ =>
        rcases turn_good ih hP hc w (by omega) with h | ⟨X, r, h1, h2, g⟩
        · exact ⟨none, Ev.tph h, Or.inl rfl⟩
        · exact ⟨r, Ev.tp h1 h2, g⟩

/-- Every fold from a class halts or returns a class. -/
theorem fd_ok : ∀ (W : List Nat) (q : St), Cls q → ∃ r, Ev (.fd q W) r ∧ Good r
  | [], q, hq => ⟨_, Ev.nil q, Or.inr ⟨q, rfl, hq⟩⟩
  | m :: W, q, hq => by
    obtain ⟨r, h, g⟩ := run_ok (m + 2) (m + 2) (by omega) (Nat.le_refl _) q hq
    rcases g with rfl | ⟨q', rfl, hq'⟩
    · exact ⟨none, Ev.consh h, Or.inl rfl⟩
    · obtain ⟨r', h', g'⟩ := fd_ok W q' hq'
      exact ⟨r', Ev.cons h h', g'⟩

/-- Every run, from every state, has an outcome. -/
theorem rn_total : ∀ (n v : Nat) (q : St), 1 ≤ v → v ≤ n → ∃ r, Ev (.rn v 1 q) r
  | 0, _, _, h1, h2 => absurd (Nat.le_trans h1 h2) (by omega)
  | n + 1, v, (U, D), h1, h2 => by
    have tl_tot : ∀ w, w < v → ∀ X, ∃ r, Ev (.tl w 1 X) r := by
      intro w hw X
      match w with
      | 0 => exact ⟨_, Ev.tl0 1 X⟩
      | w + 1 =>
        obtain ⟨r, h⟩ := rn_total n (w + 1) (push1 X) (by omega) (by omega)
        exact ⟨r, Ev.tls h⟩
    match v, D, h1 with
    | 1, _, _ => exact ⟨_, Ev.one 0 _⟩
    | 2, none, _ => exact ⟨_, Ev.two U⟩
    | w + 3, none, _ =>
      obtain ⟨r, h, g⟩ := fd_ok (U ++ [0]) _ cls_e
      rcases g with rfl | ⟨X, rfl, _⟩
      · exact ⟨none, Ev.t3h h⟩
      · obtain ⟨r', h'⟩ := tl_tot w (by omega) X
        exact ⟨r', Ev.t3 h h'⟩
    | w + 2, some d, _ =>
      obtain ⟨r, h, g⟩ := fd_ok (U ++ [d]) _ cls_e
      rcases g with rfl | ⟨X, rfl, _⟩
      · exact ⟨none, Ev.tph h⟩
      · obtain ⟨r', h'⟩ := tl_tot w (by omega) X
        exact ⟨r', Ev.tp h h'⟩

/-! ## The machine and its rank -/

open Utmost

/-- Standard-format TM (4, 2): `---1LB_1LB0LC_1LA0RD_1RC1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 8 2
    [0, 1, 2, 3, 4, 5, 4, 3, 4, 6, 0, 7, 4, 3, 2, 3]
    [0, 1, 1, 1]
    0x3000000003c0000000000c00300003c

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `D:.*01[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x1000100000000000000010000000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 8 2 1 3 0x1 0x1 0x249249249249 0x249 0x4924804934c04904925134c04904525000004124c94d34c04924924d34c04124c90134c04904804934c04104494c0000,
  .ofPacked 4 2 8 2 2 1 0x1 0x3 0x7b99d19999113171 0x1f15 0x113111003000100044c04444c040400055701004a000000040c44000c040400044c44444c0404000101100000000800011301100900010005050100020000000,
  .ofPacked 4 2 8 2 2 1 0x1 0x3 0x19b1b99131b539b1 0x1719 0x111110003060000011301115301010001110104dd000000010b510003010100011311114301090001010500000c0d0001110100030c0000010101000c0000000,
  .ofPacked 4 2 8 2 2 2 0x1 0x9 0x2010101050155112141010102010501 0x1058121 0x2020600020000000a0000000000000001010500010509100500010001000000020002000200000000000000000000001100552251000000050011001100000061416561114585210900150021000000020002000a000000000000000000000002020600020000000a0000000000000002000600060000000000000000000000,
  .ofPacked 4 2 8 2 2 2 0x1 0x9 0x45018581110189850985014105010501 0x25110121 0x964222000400000002000000000000000602020004006018020054005000000026001100140000000000000000000000020001000400000024006600660000000602010204006210020055000a000000120001000000000000000000000000004602020004000000020000000000000052000100040000000000000000000000,
  .ofPacked 4 2 8 2 1 3 0x1 0x1 0x249249249249 0x249 0xb00e40008000b00e1c018800a40e08000000c00e00618600b03e12008200c00000010000b00e40000000c00e00400000,
  .ofPacked 4 2 8 2 3 1 0x1 0x1 0x83c1e0f0783c1e0f0783c1e0f0783c1e0f31 0xa4d269391 0x28140a06028148241209048241209040000028140a06028148241209048241209040000028140a06028148241209048241209040000028140a06028148241209048241209040000028140a06028148241209048241209040000028140a06028148241209048241209040000028140a06028148241209048241209040000028140a06028149048209049048209040000]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

abbrev rep (k : Nat) (x : Sym) : List Sym := List.replicate k x

/-- The run from `c` halts or enters the closed set. -/
abbrev RS (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

/-! ### Steps -/

theorem step_A1 (l r : List Sym) :
    step machine (.running 0 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 2 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 2 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 3 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-- One step back. -/
theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : RS (.running q' t')) : RS (.running q t) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show Rank.settled machineClosed (run machine k (step machine (.running q t))) = true
  rw [hst]
  exact hk

theorem rs_A0 (l r : List Sym) : RS (.running 0 ⟨l, 0, r⟩) := ⟨1, rfl⟩

/-- `B` on a blank with a blank left half-tape is in the closed set (it walks left for ever). -/
theorem rs_closedB (r : List Sym) : RS (.running 1 ⟨[], 0, r⟩) := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 2 := machineClosed.classR_lt hR hdR r
  have key : ∀ b : Fin 2, machineClosed.nonhalt 0 1 0 b.val = true := by decide +kernel
  exact ⟨0, key ⟨_, hr⟩⟩

theorem rep_snoc (n : Nat) (a : Sym) (L : List Sym) :
    rep n a ++ a :: L = a :: (rep n a ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep, List.replicate_succ, List.cons_append] at ih ⊢; rw [ih]

/-! ### Passes

`Ar u r`, `Br u r`, `Cr u r`: the state on the first cell of `u` (nearest first), `r` to its
right. `Dr l r`: `D` on the first cell of `r`, `l` to its left. -/

def Ar (u r : List Sym) : Prop := RS (.running 0 ⟨u.tail, hd0 u, r⟩)
def Br (u r : List Sym) : Prop := RS (.running 1 ⟨u.tail, hd0 u, r⟩)
def Cr (u r : List Sym) : Prop := RS (.running 2 ⟨u.tail, hd0 u, r⟩)
def Dr (l r : List Sym) : Prop := RS (.running 3 ⟨l, hd0 r, r.tail⟩)

theorem ar1 (u r : List Sym) (h : Br u (1 :: r)) : Ar (1 :: u) r := hs (step_A1 u r) h
theorem br0 (u r : List Sym) (h : Br u (1 :: r)) : Br (0 :: u) r := hs (step_B0 u r) h
theorem br1 (u r : List Sym) (h : Cr u (0 :: r)) : Br (1 :: u) r := hs (step_B1 u r) h
theorem cr0 (u r : List Sym) (h : Ar u (1 :: r)) : Cr (0 :: u) r := hs (step_C0 u r) h
theorem cr1 (u r : List Sym) (h : Dr (0 :: u) r) : Cr (1 :: u) r := hs (step_C1 u r) h
theorem rp1 (l r : List Sym) (h : Dr (1 :: l) r) : Dr l (1 :: r) := hs (step_D1 l r) h
theorem rp01 (l r : List Sym) (h : Dr (0 :: 1 :: l) r) : Dr l (0 :: 1 :: r) :=
  hs (step_D0 l (1 :: r)) (hs (step_C1 (1 :: l) r) h)

/-- `B` fills blanks with `1`s on its way left. -/
theorem br_zeros : ∀ (d : Nat) (u r : List Sym), Br u (rep d 1 ++ r) → Br (rep d 0 ++ u) r
  | 0, _, _, h => h
  | d + 1, u, r, h => by
    apply br0
    apply br_zeros d u (1 :: r)
    rw [rep_snoc]
    exact h

theorem rp_rep : ∀ (n : Nat) (l r : List Sym), Dr (rep n 1 ++ l) r → Dr l (rep n 1 ++ r)
  | 0, _, _, h => h
  | n + 1, l, r, h => by
    apply rp1
    apply rp_rep n (1 :: l) r
    rw [rep_snoc]
    exact h

/-- A unit `1 0^m 1` with its blank, nearest first. -/
def unitC (m : Nat) : List Sym := 1 :: (rep m 0 ++ [1, 0])

/-- What the left pass leaves of a unit. -/
def pushU (m : Nat) : List Sym := 1 :: 0 :: (rep m 1 ++ [1])

theorem lp_unit (m : Nat) (u r : List Sym) (h : Ar u (pushU m ++ r)) : Ar (unitC m ++ u) r := by
  have e0 : unitC m ++ u = 1 :: (rep m 0 ++ 1 :: 0 :: u) := by
    simp only [unitC, List.cons_append, List.append_assoc, List.nil_append]
  rw [e0]
  apply ar1
  apply br_zeros
  apply br1
  apply cr0
  have e : pushU m ++ r = 1 :: 0 :: (rep m 1 ++ 1 :: r) := by
    simp only [pushU, List.cons_append, List.append_assoc, List.nil_append]
  rw [e] at h
  exact h

/-- A word of units, nearest first. -/
def wordC : List Nat → List Sym
  | [] => []
  | m :: U => unitC m ++ wordC U

def pushW : List Nat → List Sym → List Sym
  | [], r => r
  | m :: U, r => pushW U (pushU m ++ r)

theorem lp_word : ∀ (U : List Nat) (u r : List Sym), Ar u (pushW U r) → Ar (wordC U ++ u) r
  | [], _, _, h => h
  | m :: U, u, r, h => by
    show Ar ((unitC m ++ wordC U) ++ u) r
    rw [List.append_assoc]
    exact lp_unit m _ r (lp_word U u _ h)

theorem rp_unit (m : Nat) (l rest : List Sym) (h : Dr (rep m 1 ++ 0 :: 1 :: 1 :: l) rest) :
    Dr l (pushU m ++ rest) := by
  have e : pushU m ++ rest = 1 :: 0 :: 1 :: (rep m 1 ++ rest) := by
    simp only [pushU, List.cons_append, List.append_assoc, List.nil_append, rep_snoc]
  rw [e]
  exact rp1 _ _ (rp01 _ _ (rp_rep m _ rest h))

/-- What the right pass leaves of `pushW`. -/
def hW : List Nat → List Sym → List Sym
  | [], l => l
  | m :: U, l => rep m 1 ++ 0 :: 1 :: 1 :: hW U l

theorem rp_word : ∀ (U : List Nat) (l rest : List Sym), Dr (hW U l) rest → Dr l (pushW U rest)
  | [], _, _, h => h
  | m :: U, l, rest, h => rp_word U l _ (rp_unit m _ rest h)

/-- The turn: `A` on the `1` before `d` blanks and a run of at least two `1`s. -/
theorem turn (d : Nat) (u r : List Sym) (h : Dr (rep d 1 ++ 0 :: 1 :: 0 :: u) r) :
    Ar (1 :: (rep d 0 ++ 1 :: 1 :: u)) r := by
  apply ar1
  apply br_zeros
  apply br1
  apply cr1
  rw [rep_snoc]
  exact hs (step_D0 (0 :: u) _) (hs (step_C1 (1 :: 0 :: u) _) (rp_rep d _ r h))

/-- The token at the right end. -/
theorem token (l : List Sym) (h : Dr (1 :: 0 :: 1 :: 1 :: l) []) : Dr l [1, 0, 1, 1] :=
  rp1 _ _ (rp01 _ _ (rp1 _ _ h))

/-- A D-visit: `D` on the blank right of the support, `1 0 X` to its left. -/
def Dv (X : List Sym) : Prop := RS (.running 3 ⟨1 :: 0 :: X, 0, []⟩)

theorem dv_start (X : List Sym) (h : Ar X [1, 0, 1, 1]) : Dv X :=
  hs (step_D0 (1 :: 0 :: X) []) (hs (step_C0 (1 :: 1 :: 0 :: X) [])
    (hs (step_A1 (1 :: 0 :: X) [1]) (hs (step_B1 (0 :: X) [1, 1]) (hs (step_C0 X [0, 1, 1]) h))))

theorem dv_same {X X' : List Sym} (h : SameCells X X') (hh : Dv X') : Dv X := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  exact (Rank.reaches_settled_congr hwf machine
    (c := .running 3 ⟨1 :: 0 :: X, 0, []⟩) (c' := .running 3 ⟨1 :: 0 :: X', 0, []⟩)
    ⟨rfl, rfl, (h.cons 0).cons 1, SameCells.refl _⟩).2 hh

/-- The images of the units of a word, each a run `m + 2` with its blank, nearest first. -/
def imgC : List Nat → List Sym
  | [] => []
  | m :: W => (rep (m + 2) 1 ++ [0]) ++ imgC W

theorem imgC_append : ∀ (U V : List Nat), imgC (U ++ V) = imgC U ++ imgC V
  | [], _ => rfl
  | m :: U, V => by
    show (rep (m + 2) 1 ++ [0]) ++ imgC (U ++ V) = ((rep (m + 2) 1 ++ [0]) ++ imgC U) ++ imgC V
    rw [imgC_append U V]
    simp only [List.append_assoc]

theorem hW_img : ∀ (U : List Nat) (l : List Sym), 1 :: 1 :: hW U l = imgC U ++ 1 :: 1 :: l
  | [], _ => rfl
  | m :: U, l => by
    show 1 :: 1 :: (rep m 1 ++ 0 :: 1 :: 1 :: hW U l) =
      (1 :: 1 :: rep m 1 ++ [0]) ++ imgC U ++ 1 :: 1 :: l
    rw [List.append_assoc, ← hW_img U l]
    simp only [List.cons_append, List.append_assoc, List.nil_append]

/-- One turn: the units in front of a run of at least two `1`s (with the `1` and `d` blanks of
    a dangling unit, or a third `1`) become their images, then the run `1` and the rest. -/
theorem turnM (U : List Nat) (y : Nat) (u : List Sym)
    (h : Dv (imgC (U ++ [y]) ++ 1 :: 0 :: u)) : Dv (wordC U ++ 1 :: (rep y 0 ++ 1 :: 1 :: u)) := by
  apply dv_start
  apply lp_word
  apply turn
  apply rp_word
  apply token
  show Dv (1 :: 1 :: hW U (rep y 1 ++ 0 :: 1 :: 0 :: u))
  rw [hW_img]
  have e : imgC (U ++ [y]) ++ 1 :: 0 :: u = imgC U ++ 1 :: 1 :: (rep y 1 ++ 0 :: 1 :: 0 :: u) := by
    rw [imgC_append]
    show imgC U ++ ((rep (y + 2) 1 ++ [0]) ++ []) ++ 1 :: 0 :: u = _
    simp only [List.append_assoc, List.append_nil, rep, List.replicate_succ, List.cons_append,
      List.nil_append]
  rw [← e]
  exact h

/-! ### States on the tape -/

/-- A dangling unit: its `1` and `d` blanks. -/
def dangC : Option Nat → List Sym
  | none => []
  | some d => 1 :: rep d 0

/-- A state `(U, D)` on the tape: the units of `U`, then the dangling unit. -/
def stC (q : St) : List Sym := wordC q.1 ++ dangC q.2

theorem wordC_append : ∀ (U V : List Nat), wordC (U ++ V) = wordC U ++ wordC V
  | [], _ => rfl
  | m :: U, V => by
    show unitC m ++ wordC (U ++ V) = (unitC m ++ wordC U) ++ wordC V
    rw [wordC_append U V, List.append_assoc]

theorem wordC_snoc (U : List Nat) (d : Nat) :
    wordC (U ++ [d]) = wordC U ++ 1 :: (rep d 0 ++ [1, 0]) := by
  rw [wordC_append]
  show wordC U ++ (unitC d ++ []) = _
  rw [List.append_nil]
  rfl

theorem stC_push1 (X : St) (Z : List Sym) : stC X ++ 1 :: 0 :: Z = stC (push1 X) ++ Z := by
  rcases X with ⟨U, _ | d⟩
  · show (wordC U ++ []) ++ 1 :: 0 :: Z = (wordC U ++ [1, 0]) ++ Z
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  · show (wordC U ++ 1 :: rep d 0) ++ 1 :: 0 :: Z = (wordC (U ++ [d]) ++ []) ++ Z
    rw [wordC_snoc]
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- `A` on a dangling `1`, then `d` blanks and a run `1` followed by two blanks: halts. -/
theorem halt_dang (d : Nat) (Y r : List Sym) : Ar (1 :: (rep d 0 ++ 1 :: 0 :: 0 :: Y)) r :=
  ar1 _ _ (br_zeros d _ _ (br1 _ _ (cr0 _ _ (rs_A0 _ _))))

theorem dv_halt (U : List Nat) (d : Nat) (Y : List Sym) :
    Dv (wordC U ++ 1 :: (rep d 0 ++ 1 :: 0 :: 0 :: Y)) :=
  dv_start _ (lp_word U _ _ (halt_dang d Y _))

/-! ### The simulation -/

def J.st : J → St
  | .fd q _ => q
  | .rn _ _ q => q
  | .tl _ _ X => X

/-- The cells a job reads. -/
def cellsJ : J → List Sym
  | .fd _ W => imgC W
  | .rn v s _ => rep v 1 ++ rep s 0
  | .tl w s _ => 1 :: 0 :: (rep w 1 ++ rep s 0)

/-- What a result promises: the D-visit with the returned state in front of `T`. -/
def Post (r : Option St) (T : List Sym) : Prop := ∀ q, r = some q → Dv (stC q ++ T)

theorem one_sim (s : Nat) (q : St) (T : List Sym) (h : Post (one1 q (s + 1)) T) :
    Dv (stC q ++ (1 :: rep (s + 1) 0 ++ T)) := by
  rcases q with ⟨U, _ | d⟩
  · have h1 := h _ rfl
    show Dv ((wordC U ++ []) ++ (1 :: rep (s + 1) 0 ++ T))
    have e : (wordC U ++ []) ++ (1 :: rep (s + 1) 0 ++ T) = stC (U, some (s + 1)) ++ T := by
      simp only [stC, dangC, List.append_nil, List.append_assoc, List.cons_append]
    rw [e]
    exact h1
  · rcases s with _ | s
    · have h1 := h _ rfl
      have e : stC (U, some d) ++ (1 :: rep (0 + 1) 0 ++ T) = stC (U ++ [d], none) ++ T := by
        simp only [stC, dangC, wordC_snoc, List.append_nil, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl
      rw [e]
      exact h1
    · have e : stC (U, some d) ++ (1 :: rep (s + 1 + 1) 0 ++ T) =
          wordC U ++ 1 :: (rep d 0 ++ 1 :: 0 :: 0 :: (rep s 0 ++ T)) := by
        simp only [stC, dangC, List.append_assoc, List.cons_append]
        rfl
      rw [e]
      exact dv_halt U d _

theorem sim {j : J} {r : Option St} (h : Ev j r) :
    ∀ T, Post r T → Dv (stC j.st ++ (cellsJ j ++ T)) := by
  induction h with
  | nil q => exact fun T hp => hp q rfl
  | cons _ _ ih1 ih2 =>
    intro T hp
    have e := ih1 _ (fun q' hq' => by cases hq'; exact ih2 T hp)
    show Dv (stC _ ++ (imgC (_ :: _) ++ T))
    simp only [J.st, cellsJ, imgC, List.append_assoc] at e ⊢
    exact e
  | @consh _ _ W _ ih1 =>
    intro T _
    have e := ih1 (imgC W ++ T) (fun q' hq' => nomatch hq')
    show Dv (stC _ ++ (imgC (_ :: _) ++ T))
    simp only [J.st, cellsJ, imgC, List.append_assoc] at e ⊢
    exact e
  | one s q => exact fun T hp => one_sim s q T hp
  | two U =>
    intro T hp
    have h1 := hp _ rfl
    show Dv ((wordC U ++ []) ++ ((rep 2 1 ++ rep 1 0) ++ T))
    have e : (wordC U ++ []) ++ ((rep 2 1 ++ rep 1 0) ++ T) = stC (U ++ [0], none) ++ T := by
      simp only [stC, dangC, wordC_snoc, List.append_nil, List.append_assoc]
      rfl
    rw [e]
    exact h1
  | twoh U s =>
    intro T _
    show Dv ((wordC U ++ []) ++ ((rep 2 1 ++ rep (s + 2) 0) ++ T))
    have e : (wordC U ++ []) ++ ((rep 2 1 ++ rep (s + 2) 0) ++ T) =
        wordC U ++ 1 :: (rep 0 0 ++ 1 :: 0 :: 0 :: (rep s 0 ++ T)) := by
      simp only [List.append_nil]
      rfl
    rw [e]
    exact dv_halt U 0 _
  | @t3 U w s X r _ _ ih1 ih2 =>
    intro T hp
    have e : stC (U, none) ++ ((rep (w + 3) 1 ++ rep s 0) ++ T) =
        wordC U ++ 1 :: (rep 0 0 ++ 1 :: 1 :: (rep w 1 ++ (rep s 0 ++ T))) := by
      simp only [stC, dangC, List.append_nil, List.append_assoc]
      rfl
    show Dv (stC (U, none) ++ ((rep (w + 3) 1 ++ rep s 0) ++ T))
    rw [e]
    apply turnM
    have h1 := ih1 (1 :: 0 :: (rep w 1 ++ (rep s 0 ++ T))) (fun q' hq' => by
      cases hq'
      have h2 := ih2 T hp
      simp only [J.st, cellsJ, List.cons_append, List.append_assoc] at h2
      exact h2)
    exact h1
  | @t3h U w s _ ih1 =>
    intro T _
    have e : stC (U, none) ++ ((rep (w + 3) 1 ++ rep s 0) ++ T) =
        wordC U ++ 1 :: (rep 0 0 ++ 1 :: 1 :: (rep w 1 ++ (rep s 0 ++ T))) := by
      simp only [stC, dangC, List.append_nil, List.append_assoc]
      rfl
    show Dv (stC (U, none) ++ ((rep (w + 3) 1 ++ rep s 0) ++ T))
    rw [e]
    apply turnM
    exact ih1 _ (fun q' hq' => nomatch hq')
  | @tp U d w s X r _ _ ih1 ih2 =>
    intro T hp
    have e : stC (U, some d) ++ ((rep (w + 2) 1 ++ rep s 0) ++ T) =
        wordC U ++ 1 :: (rep d 0 ++ 1 :: 1 :: (rep w 1 ++ (rep s 0 ++ T))) := by
      simp only [stC, dangC, List.append_assoc, List.cons_append]
      rfl
    show Dv (stC (U, some d) ++ ((rep (w + 2) 1 ++ rep s 0) ++ T))
    rw [e]
    apply turnM
    have h1 := ih1 (1 :: 0 :: (rep w 1 ++ (rep s 0 ++ T))) (fun q' hq' => by
      cases hq'
      have h2 := ih2 T hp
      simp only [J.st, cellsJ, List.cons_append, List.append_assoc] at h2
      exact h2)
    exact h1
  | @tph U d w s _ ih1 =>
    intro T _
    have e : stC (U, some d) ++ ((rep (w + 2) 1 ++ rep s 0) ++ T) =
        wordC U ++ 1 :: (rep d 0 ++ 1 :: 1 :: (rep w 1 ++ (rep s 0 ++ T))) := by
      simp only [stC, dangC, List.append_assoc, List.cons_append]
      rfl
    show Dv (stC (U, some d) ++ ((rep (w + 2) 1 ++ rep s 0) ++ T))
    rw [e]
    apply turnM
    exact ih1 _ (fun q' hq' => nomatch hq')
  | tl0 s X => exact fun T hp => one_sim s X T hp
  | @tls w s X r _ ih =>
    intro T hp
    have h1 := ih T hp
    show Dv (stC X ++ ((1 :: 0 :: (rep (w + 1) 1 ++ rep s 0)) ++ T))
    rw [List.cons_append, List.cons_append, stC_push1]
    exact h1

/-! ### Every D-visit settles -/

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- A half-tape is a run of `1`s, then nothing or a blank. -/
theorem ones : ∀ L : List Sym, ∃ v L', L = rep v 1 ++ L' ∧ (L' = [] ∨ ∃ L'', L' = 0 :: L'')
  | [] => ⟨0, [], rfl, Or.inl rfl⟩
  | x :: L => by
    rcases sym_cases x with rfl | rfl
    · exact ⟨0, 0 :: L, rfl, Or.inr ⟨L, rfl⟩⟩
    · obtain ⟨v, L', e, h⟩ := ones L
      exact ⟨v + 1, L', by rw [e]; rfl, h⟩

/-- The end of the tape: no dangling unit halts, a dangling unit enters the closed set. -/
theorem top_nil (q : St) : Dv (stC q ++ []) := by
  rcases q with ⟨U, _ | d⟩
  · show Dv ((wordC U ++ []) ++ [])
    rw [List.append_nil, List.append_nil]
    have h := lp_word U [] [1, 0, 1, 1] (rs_A0 [] _)
    rw [List.append_nil] at h
    exact dv_start _ h
  · show Dv ((wordC U ++ 1 :: rep d 0) ++ [])
    rw [List.append_nil]
    refine dv_start _ (lp_word U _ _ (ar1 _ _ ?_))
    have h := br_zeros d [] _ (rs_closedB (rep d 1 ++ 1 :: pushW U [1, 0, 1, 1]))
    rw [List.append_nil] at h
    exact h

theorem top : ∀ (n : Nat) (q : St) (L : List Sym), L.length < n → Dv (stC q ++ L)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, q, L, hn => by
    obtain ⟨v, L', e, hL'⟩ := ones L
    subst e
    rcases v with _ | v
    · -- a blank next
      rcases hL' with rfl | ⟨L'', rfl⟩
      · exact top_nil q
      · rcases q with ⟨U, _ | d⟩
        · show Dv ((wordC U ++ []) ++ ([] ++ 0 :: L''))
          rw [List.append_nil, List.nil_append]
          exact dv_start _ (lp_word U _ _ (rs_A0 _ _))
        · have h := top n (U, some (d + 1)) L'' (by simp at hn; omega)
          have e : stC (U, some (d + 1)) ++ L'' = stC (U, some d) ++ (rep 0 1 ++ 0 :: L'') := by
            simp only [stC, dangC, List.append_assoc, List.cons_append]
            show _ = wordC U ++ 1 :: (rep d 0 ++ 0 :: L'')
            rw [rep_snoc]
            rfl
          rw [← e]
          exact h
    · obtain ⟨r, hr⟩ := rn_total (v + 1) (v + 1) q (by omega) (Nat.le_refl _)
      rcases hL' with rfl | ⟨L'', rfl⟩
      · -- the last run: write out a blank after it
        have hs := sim hr [] (fun q' _ => top_nil q')
        simp only [J.st, cellsJ] at hs
        apply dv_same _ hs
        simp only [List.append_nil]
        have := sameCells_append_replicate (stC q ++ rep (v + 1) 1) 1
        simp only [List.append_assoc] at this
        exact this.symm
      · have hs := sim hr L'' (fun q' _ => top n q' L'' (by simp at hn; omega))
        simp only [J.st, cellsJ] at hs
        have e : stC q ++ (rep (v + 1) 1 ++ 0 :: L'') = stC q ++ ((rep (v + 1) 1 ++ rep 1 0) ++ L'') := by
          simp only [List.append_assoc]
          rfl
        rw [e]
        exact hs

theorem dv_all (L : List Sym) : Dv L := top _ ([], none) L (Nat.lt_succ_self _)

/-! ## The exempt classes, and the decider -/

theorem left_of_exempt : ∀ l : List Sym,
    (machineClosed.classL l = 1 ∨ machineClosed.classL l = 5 ∨ machineClosed.classL l = 6) →
    ∃ L, SameCells l (1 :: 0 :: L)
  | [], h => by rcases h with h | h | h <;> exact absurd h (by decide)
  | x :: xs, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have k1 : ∀ (a : Fin 8) (x : Fin 2),
        (machineClosed.dL a.val x.val = 1 ∨ machineClosed.dL a.val x.val = 5 ∨
          machineClosed.dL a.val x.val = 6) →
        x = 1 ∧ (a.val = 0 ∨ a.val = 2 ∨ a.val = 4) := by
      decide +kernel
    have k0 : ∀ (a : Fin 8) (x : Fin 2),
        (machineClosed.dL a.val x.val = 0 ∨ machineClosed.dL a.val x.val = 2 ∨
          machineClosed.dL a.val x.val = 4) → x = 0 := by
      decide +kernel
    obtain ⟨rfl, ha⟩ := k1 ⟨_, machineClosed.classL_lt hL hdL xs⟩ x h
    match xs, ha with
    | [], _ => exact ⟨[], (sameCells_append_replicate [1] 1).symm⟩
    | y :: ys, ha =>
      have hy := k0 ⟨_, machineClosed.classL_lt hL hdL ys⟩ y ha
      subst hy
      exact ⟨ys, SameCells.refl _⟩

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List Sym, machineClosed.classR R = 0 →
    R = List.replicate R.length 0
  | [], _ => rfl
  | x :: R, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
    have key : ∀ (b : Fin 2) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = 0 := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact congrArg (0 :: ·) (blank_of_classR R hb)

theorem machineExempt_spec : ∀ (a : Fin 8) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true →
      (a.val = 1 ∨ a.val = 5 ∨ a.val = 6) ∧ q = 3 ∧ s = 0 ∧ b.val = 0 := by
  decide +kernel

/-- Every configuration of `machineExempt` (a D-visit) halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) : RS (.running q t) := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 8 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 2 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨ha, hq, hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  subst hq
  cases t with
  | mk l hd r =>
    have hs' : hd = 0 := hs
    subst hs'
    obtain ⟨L, hLs⟩ := left_of_exempt l ha
    have hrb : SameCells r [] := by
      have e := blank_of_classR r hb
      rw [e]
      exact sameCells_append_replicate [] r.length
    exact (Rank.reaches_settled_congr hwf machine
      (c := .running 3 ⟨l, 0, r⟩) (c' := .running 3 ⟨1 :: 0 :: L, 0, []⟩)
      ⟨rfl, rfl, hLs, hrb⟩).2 (dv_all L)

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---1LB_1LB0LC_1LA0RD_1RC1RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machine_decided_of_exempt exempt_settles

/-- `machine` is the table of code 255,871,623, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 255871623 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 255871623) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Halters.H6s
