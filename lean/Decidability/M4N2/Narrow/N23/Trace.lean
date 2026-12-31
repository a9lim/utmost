import Decidability.M4N2.Narrow.N23.Weight

/-!
# Recording successive calls

A call `G w` either settles or returns in B with a word `a x`. On the
blank left half the next call is on `x`. Inside a scan we can instead
need the next call on `11x`. To control such calls, a trace records
a finite chain of the latter kind with a decreasing bound on the
weights of the outputs, until a pair of zeros is lost. After a loss
we still require finiteness.
-/

namespace Decidability.M4N2.Narrow.N23

def Fits (z : Nat) (m : Int) (x : Word) : Prop := zz x < z ∨ zz x = z ∧ wt x ≤ m

inductive Trace (z : Nat) : Int → Word → Prop where
  | stop {m w} : Stops (G w) → Trace z m w
  | step {m w x} : G w ⟹ B (a x) → Fits z m x → Trace z (m - 2) (two x) → Trace z m w

variable {z z' : Nat} {m n : Int} {w x y : Word}

theorem Fits.le (h : Fits z m x) : zz x ≤ z := by
  rcases h with l | ⟨e, _⟩ <;> omega

theorem Fits.raise (h : Fits z m x) (le : m ≤ n) : Fits z n x :=
  h.imp_right fun ⟨e, l⟩ => ⟨e, Int.le_trans l le⟩

theorem Trace.raise (h : Trace z m w) (le : m ≤ n) : Trace z n w := by
  induction h generalizing n with
  | stop s => exact .stop s
  | step r l _ ih => exact .step r (l.raise le) (ih (by omega))

theorem Trace.lift (h : Trace z m w) (lt : z < z') (n) : Trace z' n w := by
  induction h generalizing n with
  | stop s => exact .stop s
  | step r l _ ih => exact .step r (.inl (Nat.lt_of_le_of_lt l.le lt)) (ih _)

theorem Trace.pre (h : Trace z m x) (r : G w ⟹ G x) : Trace z m w := by
  cases h with
  | stop s => exact .stop (r.stop s)
  | step u l t => exact .step (r.trans u) l t

/-- Returning from H through G consumes the first entry of the trace. -/
theorem Trace.tail (h : Trace z m x) (r : H w ⟹ G x) : Trace z (m - 2) w := by
  cases h with
  | stop s => exact .stop (r.stop s).G
  | step u _ t => exact t.pre (r.trans u).G_B

theorem Trace.bt (h : Trace z m (three x)) : Trace z (m - 4) (b (t x)) := by
  have u := h.tail (H_d (I :: x))
  exact (u.tail (H_t x).H_b_C).raise (by omega)

/-- For each entry `y` in the trace on `11x`, the trace on `b (d x)`
    has the entry `a (d y)`. This costs just two extra units, even for
    a long trace. -/
theorem Trace.map (h : Trace z m (two x)) : Trace z (m + 2) (b (d x)) := by
  suffices ∀ {w m}, Trace z m w → ∀ x, w = two x → Trace z (m + 2) (b (d x)) from
    this h x rfl
  intro w m v
  induction v with
  | stop s =>
    rintro x rfl
    exact .stop ((H_d x).stop s).E_b.T.G
  | @step m w y r l _ ih =>
    rintro x rfl
    refine .step ((H_d x).trans r).H_b_B.G_C ?_ ((ih y rfl).raise (by omega))
    simp only [Fits, wt_a, wt_d, zz_a, zz_d]
    exact l.imp_right fun ⟨e, a⟩ => ⟨e, by omega⟩

inductive Shape : Word → Prop where
  | a (w : Word) : Shape (N23.a w)
  | b (w : Word) : Shape (N23.b w)

/-- The two live exits of H have different bounds. In C the weight
    has already decreased. In B one more entry from the trace will
    give that decrease. -/
inductive Report (w : Word) : Prop where
  | stop : Stops (H w) → Report w
  | c {x : Word} : H w ⟹ C x → Shape x → Fits (zz w) (wt w - 1) x →
      Trace (zz w) (budget w - 2) (two x) → Report w
  | back {y : Word} : H w ⟹ B (a y) → Fits (zz w) (wt w + 1) y →
      Trace (zz w) (wt w - 1) (two y) → Report w

theorem Report.first (h : Report w) : Stops (G w) ∨ ∃ x, G w ⟹ B (a x) ∧
    Fits (zz w) (wt w - 1) x ∧ Trace (zz w) (budget w - 2) (two x) := by
  cases h with
  | stop s => exact .inl s.G
  | c r _ l t => exact .inr ⟨_, r.G_C, l, t⟩
  | back r _ t =>
    cases t with
    | stop s => exact .inl (r.G_B.stop s)
    | step u l v =>
      have := (bounds w).budget_ge
      exact .inr ⟨_, r.G_B.trans u, l, v.raise (by omega)⟩

theorem Report.trace (h : Report w) : Trace (zz w) (budget w) w := by
  rcases h.first with s | ⟨x, r, l, t⟩
  · exact .stop s
  · exact .step r (l.raise (bounds w).budget_ge) t

theorem Report.via (r : H w ⟹ G x) (h : Trace (zz w) (wt w + 1) x) : Report w := by
  cases h with
  | stop s => exact .stop (r.stop s)
  | step u l t => exact .back (r.trans u) l (t.raise (by omega))

theorem Report.ca (r : H w ⟹ C (a x)) (l : Fits (zz w) (wt w - 1) x)
    (t : Trace (zz w) (budget w - 2) (b x)) : Report w :=
  .c r (.a _) (by simpa only [Fits, zz_a, wt_a] using l) t

end Decidability.M4N2.Narrow.N23
