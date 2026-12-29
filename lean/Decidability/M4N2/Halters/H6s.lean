import Utmost.Exempt
import Utmost.Blanks

namespace Decidability.M4N2.Halters.H6s

/-! ## The recursion on unit words -/

abbrev St := List Nat × Option Nat

def one1 : St → Nat → Option St
  | (U, none), s => some (U, some s)
  | (U, some d), 1 => some (U ++ [d], none)
  | _, _ => none

def push1 : St → St
  | (U, none) => (U, some 1)
  | (U, some d) => (U ++ [d], none)

theorem one1_one (q : St) : one1 q 1 = some (push1 q) := by
  rcases q with ⟨U, _ | d⟩ <;> rfl

def ylet : Option Nat → Nat
  | none => 0
  | some d => d

inductive J where
  | fd : St → List Nat → J
  | rn : Nat → Nat → St → J
  | tl : Nat → Nat → St → J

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

theorem iall_zero_step : ∀ (n k : Nat) (P : List Nat), InertN k P → k = n → IAll n →
    ∃ P', InertN k P' ∧ Ev (.fd ([], none) P) (some (P', none)) := by
  intro n k P hP hk hI
  subst hk
  exact hI P hP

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

end Decidability.M4N2.Halters.H6s
