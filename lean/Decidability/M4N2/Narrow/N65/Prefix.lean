import Decidability.M4N2.Narrow.N65.Glider

/-!
# Prefixes on successive returns of #65

Write G(v) for R followed by a B block v, and consider scans of
S w. In addition to their own outputs we need the outputs from
S G(v) and S S G(v). A clean block rules out the C branch of
the former. All three classifications are proved together.
-/

namespace Decidability.M4N2.Narrow.N65

open Out

abbrev G (v : Block) := R v.word

def Clean (v : Block) : Prop := ∀ t, ¬ Scan v.word (c t)

variable {w x y : Word} {u : Out} {v z : Block}

theorem Scan.s_stop (p : Scan w stop) : Scan (S w) stop := .end0 (.pend p)

theorem Scan.s_c (p : Scan w (c v)) : Scan (S w) stop := .end0 (.pc p)

theorem Scan.ds_stop (p : Scan w (d x)) (q : Scan (S x) stop) : Scan (S w) stop :=
  .end0 (.pd p q)

theorem Scan.ds_c (p : Scan w (d x)) (q : Scan (S x) (c v)) : Scan (S w) stop :=
  .end0 (.pd p q)

theorem Scan.ds_b (p : Scan w (d x)) (q : Scan (S x) (b v)) : Scan (S w) (d v.word) :=
  .c0 (.pd p q)

theorem Scan.ds_d (p : Scan w (d x)) (q : Scan (S x) (d y)) (f : Scan (S y) u) :
    Scan (S w) (one u) := .b0 (.pd p q) f

theorem Scan.no_c_stop (p : Scan v.word stop) : Clean v := by
  intro t q
  cases p.unique q

theorem Scan.no_c_b (p : Scan v.word (b z)) : Clean v := by
  intro t q
  cases p.unique q

theorem Scan.no_c_d (p : Scan v.word (d y)) : Clean v := by
  intro t q
  cases p.unique q

theorem clean_r (x) : Clean (.r x) := Scan.no_c_d .zz

/-- On a zero the D case always comes from a C on the suffix. -/
theorem zero_cases (w) :
    Scan (O :: w) stop ∨ (∃ z, Scan (O :: w) (c z)) ∨
    (∃ z, Scan (O :: w) (b z)) ∨ (∃ z, Scan w (c z)) := by
  obtain ⟨t, p⟩ := scans w
  cases t with
  | stop => exact .inl (.end0 p)
  | c => exact .inr (.inr (.inr ⟨_, p⟩))
  | d => exact .inr (.inr (.inl ⟨_, .d0 p⟩))
  | b y =>
    obtain ⟨t, q⟩ := scans y.word
    cases t with
    | stop | c => exact .inl (.b0 p q)
    | b => exact .inr (.inl ⟨_, .b0 p q⟩)
    | d => exact .inr (.inr (.inl ⟨_, .b0 p q⟩))

theorem Clean.first (h : Clean v) :
    Scan (S (G v)) stop ∨ ∃ z, Scan (S (G v)) (d (G z)) := by
  rcases zero_cases v.word with p | ⟨_, p⟩ | ⟨_, p⟩ | ⟨_, p⟩
  · exact .inl (Scan.ds_stop .zz p.s_stop)
  · exact .inl (Scan.ds_stop .zz p.s_c)
  · exact .inr ⟨_, p.shift⟩
  · exact (h _ p).elim

theorem Clean.next (h : Clean v) : Clean (.s (G v)) := by
  rcases h.first with p | ⟨_, p⟩
  · exact Scan.no_c_stop p
  · exact Scan.no_c_d p

inductive Shape (w : Word) : Prop where
  | halt : Scan (S w) stop → Shape w
  | retC (v : Block) : Scan (S w) (c (.s (G v))) → Shape w
  | br (v : Block) : Scan (S w) (b (.r v.word)) → Shape w
  | bs (v : Block) : Scan (S w) (b (.s (G v))) → Clean v → Shape w
  | dr (v : Block) : Scan (S w) (d (G v)) → Shape w
  | ds (v : Block) : Scan (S w) (d (S (G v))) → Shape w

inductive First (v : Block) : Prop where
  | halt : Scan (S (G v)) stop → First v
  | retC (z : Block) : Scan (S (G v)) (c (.s (G z))) → First v
  | dr (z : Block) : Scan (S (G v)) (d (G z)) → Clean z → First v

inductive Second (v : Block) : Prop where
  | halt : Scan (S (S (G v))) stop → Second v
  | bs (z : Block) : Scan (S (S (G v))) (b (.s (G z))) → Clean z → Second v

structure Earlier (n : Nat) : Prop where
  shape : ∀ w : Word, w.length < n → Shape w
  first : ∀ v, (G v).length < n → First v
  second : ∀ v, (S (G v)).length < n → Second v

variable {n : Nat}


theorem Earlier.c_block (ih : Earlier n) (l : v.word.length < n)
    (p : Scan v.word (c z)) : ∃ t, z = .s (G t) := by
  cases v with
  | r => cases p.unique .zz
  | s x =>
    change (S x).length < n at l
    cases ih.shape x (by simp only [S, P, List.length_cons] at l; omega) with
    | halt q | retC _ q | br _ q | bs _ q _ | dr _ q | ds _ q =>
      cases p.unique q <;> exact ⟨_, rfl⟩

theorem Earlier.after_zero (ih : Earlier n) (l : v.word.length < n)
    (p : Scan v.word (c (.s (G z)))) :
    Scan (S (O :: v.word)) stop ∨
    ∃ t, Scan (S (O :: v.word)) (d (S (G t))) := by
  have a : (S (G z)).length + 1 = v.word.length := p.c_len
  cases ih.second z (by omega) with
  | halt q => exact .inl ((Scan.c0 p).ds_stop q)
  | bs _ q _ => exact .inr ⟨_, (Scan.c0 p).ds_b q⟩

theorem Earlier.clean_zero (ih : Earlier n) (l : v.word.length < n) :
    Clean (.s (O :: v.word)) := by
  rcases zero_cases v.word with p | ⟨_, p⟩ | ⟨_, p⟩ | ⟨z, p⟩
  · exact Scan.no_c_stop p.s_stop
  · exact Scan.no_c_stop p.s_c
  · exact Scan.no_c_b p.extra
  · obtain ⟨t, rfl⟩ := ih.c_block l p
    rcases ih.after_zero l p with f | ⟨_, f⟩
    · exact Scan.no_c_stop f
    · exact Scan.no_c_d f

theorem Earlier.clean_return (ih : Earlier n) (l : v.word.length < n)
    (p : Scan (O :: v.word) (b z)) : Clean z := by
  cases v with
  | r => cases p.unique (.d0 .zz); exact clean_r _
  | s x =>
    change x.length + 3 < n at l
    cases ih.shape x (by omega) with
    | halt q => cases p.unique (.end0 q)
    | retC _ q => cases p.unique (.c0 q)
    | dr _ q | ds _ q => cases p.unique (.d0 q); exact clean_r _
    | br t q =>
      cases p.unique (.b0 q .zz)
      have a : t.word.length + 3 = x.length + 3 := q.b_len
      exact ih.clean_zero (by omega)
    | bs t q _ =>
      have a : (G t).length + 3 = x.length + 3 := q.b_len
      cases ih.first t (by omega) with
      | halt f | retC _ f => cases p.unique (.b0 q f)
      | dr _ f h =>
        cases p.unique (.b0 q f)
        exact h.next


theorem Earlier.prove_first (ih : Earlier n) (v) (l : (G v).length = n) :
    First v := by
  change v.word.length + 3 = n at l
  have a : v.word.length < n := by omega
  rcases zero_cases v.word with p | ⟨_, p⟩ | ⟨_, p⟩ | ⟨z, p⟩
  · exact .halt (Scan.ds_stop .zz p.s_stop)
  · exact .halt (Scan.ds_stop .zz p.s_c)
  · exact .dr _ p.shift (ih.clean_return a p)
  · obtain ⟨_, rfl⟩ := ih.c_block a p
    rcases ih.after_zero a p with f | ⟨t, f⟩
    · exact .halt (Scan.ds_stop .zz f)
    have b : (S (G t)).length + 2 = v.word.length + 4 := f.d_len
    cases ih.second t (by omega) with
    | halt g => exact .halt (Scan.ds_d .zz f g)
    | bs _ g _ => exact .retC _ (Scan.ds_d .zz f g)

theorem Earlier.prove_second (ih : Earlier n) (v) (l : (S (G v)).length = n) :
    Second v := by
  change (G v).length + 3 = n at l
  cases ih.first v (by omega) with
  | halt p => exact .halt p.s_stop
  | retC _ p => exact .halt p.s_c
  | dr t p _ =>
    have a : (G t).length + 2 = (G v).length + 3 := p.d_len
    cases ih.first t (by omega) with
    | halt q => exact .halt (p.ds_stop q)
    | retC _ q => exact .halt (p.ds_c q)
    | dr z q _ =>
      have f : (G z).length + 2 = (G t).length + 3 := q.d_len
      cases ih.first z (by omega) with
      | halt g | retC _ g => exact .halt (p.ds_d q g)
      | dr _ g h => exact .bs _ (p.ds_d q g) h

theorem Earlier.prove_shape (ih : Earlier n) (w : Word) (l : w.length = n) :
    Shape w := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact .halt p.s_stop
  | c => exact .halt p.s_c
  | b => exact .br _ p.extra
  | d x =>
    have a := p.d_len
    cases ih.shape x (by omega) with
    | halt q => exact .halt (p.ds_stop q)
    | retC _ q => exact .halt (p.ds_c q)
    | br _ q => exact .dr _ (p.ds_b q)
    | bs _ q _ => exact .ds _ (p.ds_b q)
    | dr t q =>
      have b : (G t).length + 2 = x.length + 3 := q.d_len
      cases ih.first t (by omega) with
      | halt g | retC _ g => exact .halt (p.ds_d q g)
      | dr _ g h => exact .bs _ (p.ds_d q g) h
    | ds t q =>
      have b : (S (G t)).length + 2 = x.length + 3 := q.d_len
      cases ih.second t (by omega) with
      | halt g => exact .halt (p.ds_d q g)
      | bs _ g _ => exact .retC _ (p.ds_d q g)

theorem earlier (n : Nat) : Earlier n := by
  induction n with
  | zero =>
    constructor <;> intro _ h <;> exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    constructor
    · intro w h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l | l
      · exact ih.shape _ l
      · exact ih.prove_shape _ l
    · intro v h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l | l
      · exact ih.first _ l
      · exact ih.prove_first _ l
    · intro v h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l | l
      · exact ih.second _ l
      · exact ih.prove_second _ l

theorem shape (w : Word) : Shape w := (earlier _).shape w (Nat.lt_succ_self _)

theorem first (v) : First v := (earlier _).first v (Nat.lt_succ_self _)

theorem second (v) : Second v := (earlier _).second v (Nat.lt_succ_self _)

end Decidability.M4N2.Narrow.N65
