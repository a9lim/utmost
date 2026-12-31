import Decidability.M4N2.Narrow.N26.Tape
import Decidability.M4N2.Narrow.N26.Words

/-!
# Restarts at the right frontier of #26

In B on the blank, a D return on w gives the new left word 10x.
A B return gives 110x, then 10100x. Only a sequence of returns
B,B,D on successive remainders can require further work. If the
second return is D, the next B turn feeds the glider.
-/

namespace Decidability.M4N2.Narrow.N26

open Utmost Out

def Front (w : Word) : Prop := Settles (enter 1 w [])
abbrev Q (k : Nat) (w : Word) : Prop := Front (odd k (O :: w))

variable {w x y z : Word} {k : Nat}

theorem Front.of_stop (p : Scan w stop) : Front w := by
  have a : Reaches machine (enter 1 w []) (start w [I]) := ⟨1, by cases w <;> rfl⟩
  exact Rank.reaches_of_reaches a (p.sound _)

theorem Front.of_c (p : Scan w (c x)) : Front w := by
  have a : Reaches machine (enter 1 w []) (start w [I]) := ⟨1, by cases w <;> rfl⟩
  exact Rank.reaches_of_reaches a
    (Rank.reaches_of_reaches (p.sound _) ⟨1, rfl⟩)

theorem Front.of_d (p : Scan w (d x)) (h : Front (P x)) : Front w := by
  have a : Reaches machine (enter 1 w []) (start w [I]) := ⟨1, by cases w <;> rfl⟩
  exact Rank.reaches_of_reaches a (Rank.reaches_of_reaches (p.sound _)
    (Rank.reaches_of_reaches ⟨2, rfl⟩ h))

theorem Front.two (p : Scan w (b x)) (h : Front (P (P (O :: x)))) : Front w := by
  have a : Reaches machine (enter 1 w []) (start w [I]) := ⟨1, by cases w <;> rfl⟩
  exact Rank.reaches_of_reaches a (Rank.reaches_of_reaches (p.sound _)
    (Rank.reaches_of_reaches ⟨3, rfl⟩ (Front.of_d .zz h)))

theorem Front.bd (p : Scan w (b x)) (q : Scan x (d y)) : Front w := by
  obtain ⟨t, rfl⟩ := p.head.d q
  exact Front.two p (Front.two ((Scan.d0 q).even_b 1) (glider (O :: t)))

theorem Front.of_b (p : Scan w (b x))
    (h : ∀ y z, Scan x (b y) → Scan y (d z) → Paired z → Q 1 z) : Front w := by
  obtain ⟨s, q⟩ := scans x
  cases s with
  | d => exact Front.bd p q
  | stop => exact Front.two p (Front.of_stop ((Scan.end0 q).even_stop 1))
  | c => exact (p.head.no_c q).elim
  | b y =>
    obtain ⟨r, t⟩ := scans y
    cases r with
    | stop | c => exact Front.two p (Front.of_stop (.p (.p (.b0 q t))))
    | b => exact Front.two p (Front.of_stop (.p (.p (.b0 q t))))
    | d =>
      have u := q.head.d t
      exact Front.two p (Front.of_d (.p (.p (.b0 q t))) (h _ _ q t u))

/-- The state left after two successive calls in B and D. -/
inductive BD : Word → Word → Prop where
  | mk : Scan u (b v) → Scan v (d t) → BD u t

theorem BD.paired (p : BD w y) : Paired y := by
  cases p with
  | mk s t => exact s.head.d t

theorem BD.falls (p : BD w y) : val y < val w := by
  cases p with
  | mk s g => exact Nat.lt_trans (show val y < _ from g.falls) (show _ < val w from s.falls)

theorem BD.zero (p : BD w y) : Scan (O :: w) (d (O :: y)) := by
  cases p with
  | mk s t => exact .b0 s t


/-- Only two ways to get past a zero under a nonempty stack of pairs. -/
theorem Head.zero (h : Head w) :
    Scan (O :: w) stop ∨ (∃ x, Scan (O :: w) (c x)) ∨
    (∃ x, BD w x) ∨ ∃ x, Scan w (Out.d x) := by
  rcases h.cases with s | ⟨x, p⟩ | ⟨x, p⟩
  · exact .inl (.end0 s)
  · obtain ⟨r, q⟩ := scans (P x)
    cases r with
    | stop | c => exact .inl (.b0 p q)
    | b => exact .inr (.inl ⟨_, .b0 p q⟩)
    | d => exact .inr (.inr (.inl ⟨_, .mk p q⟩))
  · exact .inr (.inr (.inr ⟨_, p⟩))

theorem odd_b_inv (h : Head w) (p : Scan (odd k (O :: w)) (b y)) :
    ∃ x, BD w x ∧ y = odd k (O :: x) := by
  rcases h.zero with a | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
  · cases p.unique (a.odd_stop k)
  · cases p.unique (a.odd_c k)
  · cases p.unique (a.zero.odd_d k)
    exact ⟨_, a, rfl⟩
  · cases p.unique ((Scan.d0 a).odd_b k)

theorem odd_d_inv (h : Head w) (p : Scan (odd k (O :: w)) (d y)) :
    ∃ x, Scan w (d x) ∧ y = odd k (I :: x) := by
  rcases h.zero with a | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
  · cases p.unique (a.odd_stop k)
  · cases p.unique (a.odd_c k)
  · cases p.unique (a.zero.odd_d k)
  · cases p.unique ((Scan.d0 a).odd_b k)
    exact ⟨_, a, rfl⟩

theorem even_d_inv (h : Head w) (p : Scan (even k (O :: w)) (d y)) :
    ∃ x, BD w x ∧ y = even k (O :: x) := by
  obtain ⟨x, a, eq⟩ := odd_b_inv (k := k) (y := P y) h (.p p)
  exact ⟨_, a, (List.cons.inj (List.cons.inj eq).2).2⟩

theorem even_b_inv (h : Head w) (p : Scan (even k (O :: w)) (b y)) :
    ∃ x, Scan w (d x) ∧ y = even k (I :: x) := by
  obtain ⟨x, a, eq⟩ := odd_d_inv (k := k) (y := P y) h (.p p)
  exact ⟨_, a, (List.cons.inj (List.cons.inj eq).2).2⟩

/-- Two B,D pairs followed by D are necessary for the exceptional restart. -/
theorem q_b (p : Scan w (b x))
    (h : ∀ t₂ t₄ u, BD w t₂ → BD t₂ t₄ → Scan t₄ (d (P u)) →
      Head u → Q 1 (odd k (R u))) : Q k w := by
  obtain ⟨r, q⟩ := scans x
  cases r with
  | stop | c => exact Front.of_stop ((show Scan (O :: w) stop from .b0 p q).odd_stop k)
  | b => exact Front.of_stop ((show Scan (O :: w) (c _) from .b0 p q).odd_c k)
  | d t₂ =>
    have a : BD w t₂ := .mk p q
    apply Front.of_b (a.zero.odd_d k)
    intro y z s t _
    obtain ⟨t₄, m, rfl⟩ := odd_b_inv a.paired.head s
    obtain ⟨v, g, rfl⟩ := odd_d_inv m.paired.head t
    obtain ⟨u, rfl, hu⟩ := m.paired.d g
    exact h _ _ _ a m g hu


theorem BD.after (g : BD w y) (p : Scan w (Out.b x)) : Scan x (Out.d y) := by
  cases g with
  | mk s t => cases p.unique s; exact t

theorem BD.split (g : BD w y) : ∃ x, Scan w (b x) ∧ Scan x (d y) := by
  cases g with
  | mk s t => exact ⟨_, s, t⟩

theorem odd_R (k w) : Scan (odd k (R w)) (b (even (k+1) (O :: w))) := by
  rw [← odd_p]
  exact Scan.zz.odd_d k

/-- On the second exceptional restart, the even stack in the remainder
forces B where D was required. -/
theorem blocked (k n w) : Q 1 (odd k (R (even n (R w)))) := by
  apply q_b (odd_R _ _)
  intro t₂ _ _ a _ _ _
  have g := a.after (odd_R _ _)
  cases g.unique ((Scan.d0 (Scan.zz.even_d n)).even_b (k+1))

theorem special (k x) (h : Head x) : Q 1 (odd k (R x)) := by
  apply q_b (odd_R _ _)
  intro t₂ t₄ u a m g _
  obtain ⟨x₂, f, rfl⟩ := even_d_inv h (a.after (odd_R _ _))
  obtain ⟨t₃, b₃, d₄⟩ := m.split
  obtain ⟨x₃, d₃, rfl⟩ := even_b_inv f.paired.head b₃
  obtain ⟨s, rfl, hs⟩ := f.paired.d d₃
  have eq := d₄.unique (Scan.zz.even_d (k+1))
  rw [even_p] at eq
  cases eq
  obtain ⟨v, dv, eq⟩ := odd_d_inv (k := k+1) hs g
  obtain ⟨w, rfl⟩ := hs.d dv
  cases (List.cons.inj (List.cons.inj eq).2).2
  exact blocked 1 (k+1) w

end Decidability.M4N2.Narrow.N26
