import Universality.M2N17

/-!
# `TransformSpec` for the `(2,17)` candidate

`transformSpec` proves `M2N17.TransformSpec`: on the program `compile S` of a
2-tag system whose run is never short, every step is legal and the program
halts exactly when the system does. With it the `(2,17)` claim rests on
`M2N17.MachineSpec` alone, which is still open (`witnessOfMachineSpec`).

The proof reads the word of the program as a sequence of items: segments
`[b₀, μ, b₁]` of symbols, pairs `μ μ` and inert blocks `ω μ w t w' t`. A
segment at the front is read at `b₀` and `b₁`, two cells of one family, and
puts out the segments of the production and one inert block. The junk up to
the next segment is then read from its second cell (`μ μ ↦ μ μ`, a block
`↦ μ μ μ μ`), that segment is read at its `μ` only, and the junk up to the
segment after it is read from its first cell and reproduces itself. Every
family below the top is read twice in a row or not at all.
-/

namespace Utmost

namespace M2N17

open List (replicate)

/-! ## `locate` -/

theorem locate_cons_lt (f : List Nat) (P : Prog) (u : Nat) (h : u < f.length) :
    locate (f :: P) u = some (0, u) := by
  simp [locate, h]

theorem locate_cons_ge (f : List Nat) (P : Prog) (u : Nat) :
    locate (f :: P) (f.length + 1 + u) = (locate P u).map fun p => (p.1 + 1, p.2) := by
  have h1 : ¬ (f.length + 1 + u < f.length) := by omega
  have h2 : ¬ (f.length + 1 + u = f.length) := by omega
  have h3 : f.length + 1 + u - f.length - 1 = u := by omega
  simp only [locate, h1, h2, if_false, h3]

theorem getD_append_length (xs : List Nat) (a b d : Nat) :
    (xs ++ [a, b]).getD xs.length d = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem drop_append_length_succ (xs : List Nat) (a b : Nat) :
    (xs ++ [a, b]).drop (xs.length + 1) = [b] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-! ## Legal paths -/

/-- `n` steps from `s` to `s'`, each of them legal. -/
def LSteps (P : Prog) (n : Nat) (s s' : PState) : Prop :=
  iter P.step n s = s' ∧ ∀ j, j < n → P.legalAt (iter P.step j s) = true

theorem LSteps.refl (P : Prog) (s : PState) : LSteps P 0 s s := ⟨rfl, fun _ h => absurd h (by omega)⟩

theorem LSteps.trans {P : Prog} {a b : Nat} {s s' s'' : PState}
    (h₁ : LSteps P a s s') (h₂ : LSteps P b s' s'') : LSteps P (a + b) s s'' := by
  refine ⟨by rw [iter_add, h₁.1, h₂.1], fun j hj => ?_⟩
  by_cases hja : j < a
  · exact h₁.2 j hja
  · have e : j = a + (j - a) := by omega
    rw [e, iter_add, h₁.1]
    exact h₂.2 (j - a) (by omega)

theorem LSteps.one {P : Prog} {s : PState} (h : P.legalAt s = true) : LSteps P 1 s (P.step s) :=
  ⟨rfl, fun j hj => by
    have : j = 0 := by omega
    subst this; exact h⟩

/-- Reading a cell: the step and its legality. -/
theorem lsteps_read {P : Prog} {u v : Nat} {rest : List Nat} {σ : List Bool} {f i : Nat}
    (h : locate P u = some (f, i)) (h1 : (σ.take f).all (· == false) = true)
    (h2 : ∀ x ∈ (cellOut P f i).tail, 1 ≤ x) :
    LSteps P 1 ⟨u :: v :: rest, σ⟩ ⟨rest ++ cellOut P f i, toggle σ f⟩ := by
  have hs : P.step ⟨u :: v :: rest, σ⟩ = ⟨rest ++ cellOut P f i, toggle σ f⟩ := by
    simp [Prog.step, h]
  rw [← hs]
  refine LSteps.one ?_
  have h2' : ((P.getD f []).drop (i + 1)).all (1 ≤ ·) = true := by
    rw [List.all_eq_true]
    intro x hx
    exact decide_eq_true (h2 x hx)
  simp only [Prog.legalAt, h, h1, h2', Bool.and_self]

/-! ## Stale lists -/

theorem toggle_toggle (σ : List Bool) (j : Nat) : toggle (toggle σ j) j = σ := by
  induction σ generalizing j with
  | nil => rfl
  | cons b bs ih =>
    cases j with
    | zero => simp [toggle]
    | succ j => simp [toggle, ih]

theorem take_toggle (σ : List Bool) (j : Nat) : (toggle σ j).take j = σ.take j := by
  induction σ generalizing j with
  | nil => rfl
  | cons b bs ih =>
    cases j with
    | zero => rfl
    | succ j => simp [toggle, ih]

/-- Every family below the top fresh, the top one `c`. -/
def st (n : Nat) (c : Bool) : List Bool := replicate n false ++ [c]

theorem toggle_st (n : Nat) (c : Bool) : toggle (st n c) n = st n (!c) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [st, List.replicate_succ, List.cons_append, toggle]; exact congrArg _ ih

theorem take_st {n j : Nat} (c : Bool) (h : j ≤ n) :
    ((st n c).take j).all (· == false) = true := by
  rw [List.all_eq_true]
  intro x hx
  have hx' := List.mem_of_mem_take hx
  have : (st n c).take j = (replicate n false).take j := by
    rw [st, List.take_append_of_le_length (by simpa using h)]
  rw [this] at hx
  have := List.mem_of_mem_take hx
  simp at this
  simp [this.2]

section Compile

variable {k : Nat} (S : TwoTag (Fin k))

theorem length_seg (b : Fin k) : (seg S b).length = 3 := by
  unfold seg; split <;> rfl

theorem length_flatMap_seg (p : List (Fin k)) : (p.flatMap (seg S)).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [List.flatMap_cons, length_seg, ih]; omega

theorem length_famBody (i : Nat) : (famBody S i).length = 3 * (prodAt S i).length + 2 := by
  rw [famBody, List.length_append, length_flatMap_seg]; rfl

theorem length_fam (i : Nat) : (fam S i).length = 3 * (prodAt S i).length + 4 := by
  have := length_famBody S i
  simp [fam, List.length_tail]; omega

theorem base_succ (i : Nat) : base S (i + 1) = base S i + (fam S i).length + 1 := by
  rw [length_fam]; rfl

theorem base_ge (i : Nat) : 8 ≤ base S i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [base_succ]; omega

theorem base_mono {i j : Nat} (h : i ≤ j) : base S i ≤ base S j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [base_succ]; omega

/-- Past `n` families of symbols. -/
theorem locate_range (rest : Prog) (n i u : Nat) :
    locate ((List.range' i n).map (fam S) ++ rest) (base S (i + n) - base S i + u)
      = (locate rest u).map fun p => (p.1 + n, p.2) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hb := base_succ S i
    have hm := base_mono S (show i + 1 ≤ i + 1 + n by omega)
    have e : base S (i + (n + 1)) - base S i + u
        = (fam S i).length + 1 + (base S (i + 1 + n) - base S (i + 1) + u) := by
      have : i + (n + 1) = i + 1 + n := by omega
      rw [this]; omega
    rw [List.range'_succ, List.map_cons, List.cons_append, e, locate_cons_ge, ih (i + 1),
      Option.map_map]
    rfl

/-- Inside the family of symbol `j`. -/
theorem locate_fam (rest : Prog) (n i j off : Nat) (hj : i ≤ j) (hjn : j < i + n)
    (hoff : off < (fam S j).length) :
    locate ((List.range' i n).map (fam S) ++ rest) (base S j - base S i + off)
      = some (j - i, off) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.cons_append]
    by_cases hij : j = i
    · subst hij
      have : base S j - base S j + off = off := by omega
      rw [this, locate_cons_lt _ _ _ hoff]; simp
    · have hb := base_succ S i
      have hm := base_mono S (show i + 1 ≤ j by omega)
      have e : base S j - base S i + off
          = (fam S i).length + 1 + (base S j - base S (i + 1) + off) := by omega
      rw [e, locate_cons_ge, ih (i + 1) (by omega) (by omega)]
      simp only [Option.map_some]
      congr 2
      omega

/-! ## Lookups in `compile S` -/

theorem compile_eq : compile S = [1] :: [mu S - 1] :: [mu S - 1, wAddr, tAddr] ::
    ((List.range' 0 k).map (fam S) ++ [[mu S - 1, mu S]]) := by
  simp [compile, List.range_eq_range']

theorem locate_compile_add (v : Nat) :
    locate (compile S) (8 + v)
      = (locate ((List.range' 0 k).map (fam S) ++ [[mu S - 1, mu S]]) v).map
          fun p => (p.1 + 3, p.2) := by
  rw [compile_eq]
  have e : 8 + v = [1].length + 1 + ([mu S - 1].length + 1 +
      ([mu S - 1, wAddr, tAddr].length + 1 + v)) := by
    simp only [List.length_cons, List.length_nil]; omega
  rw [e, locate_cons_ge, locate_cons_ge, locate_cons_ge, Option.map_map, Option.map_map]
  rfl

theorem mu_ge : 8 ≤ mu S := base_ge S k

theorem locate_t : locate (compile S) tAddr = some (1, 0) := by
  rw [compile_eq]; simp [locate, tAddr]

theorem locate_w : locate (compile S) wAddr = some (2, 0) := by
  rw [compile_eq]; simp [locate, tAddr, wAddr]

theorem locate_w' : locate (compile S) (wAddr + 1) = some (2, 1) := by
  rw [compile_eq]; simp [locate, tAddr, wAddr]

/-- Cell `off` of the family of symbol `b`. -/
theorem locate_sym (b : Fin k) (off : Nat) (h : off < (fam S b.val).length) :
    locate (compile S) (base S b.val + off) = some (b.val + 3, off) := by
  have hb := base_ge S b.val
  have e : base S b.val + off = 8 + (base S b.val - base S 0 + off) := by
    show _ = 8 + (base S b.val - 8 + off); omega
  rw [e, locate_compile_add, locate_fam S _ k 0 b.val off (Nat.zero_le _) (by have := b.isLt; omega) h]
  rfl

theorem locate_top (u : Nat) :
    locate (compile S) (mu S + u) = (locate [[mu S - 1, mu S]] u).map fun p => (p.1 + (k + 3), p.2) := by
  have hb := base_ge S k
  have e : mu S + u = 8 + (base S (0 + k) - base S 0 + u) := by
    show base S k + u = 8 + (base S (0 + k) - 8 + u)
    rw [Nat.zero_add]; omega
  rw [e, locate_compile_add, locate_range, Option.map_map]
  rfl

theorem locate_mu : locate (compile S) (mu S) = some (k + 3, 0) := by
  have := locate_top S 0
  rw [Nat.add_zero] at this; rw [this]; simp [locate]

theorem locate_om : locate (compile S) (om S) = some (k + 3, 1) := by
  rw [om, locate_top]; simp [locate]

theorem locate_halt : locate (compile S) (haltAddr S) = none := by
  rw [haltAddr, locate_top]; simp [locate]

/-! ## The families and their outputs -/

theorem getD_t : (compile S).getD 1 [] = [mu S - 1] := by rw [compile_eq]; rfl

theorem getD_w : (compile S).getD 2 [] = [mu S - 1, wAddr, tAddr] := by rw [compile_eq]; rfl

theorem getD_sym (b : Fin k) : (compile S).getD (b.val + 3) [] = fam S b.val := by
  rw [compile_eq]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, b.isLt]

theorem getD_top : (compile S).getD (k + 3) [] = [mu S - 1, mu S] := by
  rw [compile_eq]
  simp [List.getD_eq_getElem?_getD]

theorem cellOut_t : cellOut (compile S) 1 0 = [mu S] := by
  have := mu_ge S
  rw [cellOut, getD_t]; simp; omega

theorem cellOut_w : cellOut (compile S) 2 0 = [mu S, wAddr, tAddr] := by
  have := mu_ge S
  rw [cellOut, getD_w]; simp; omega

theorem cellOut_w' : cellOut (compile S) 2 1 = [wAddr + 1, tAddr] := by
  rw [cellOut, getD_w]; simp

theorem cellOut_mu : cellOut (compile S) (k + 3) 0 = [mu S, mu S] := by
  have := mu_ge S
  rw [cellOut, getD_top]; simp; omega

theorem cellOut_om : cellOut (compile S) (k + 3) 1 = [om S] := by
  rw [cellOut, getD_top]; simp [om]

/-- A segment starts with a positive address. -/
theorem seg_eq (b : Fin k) : ∃ x y, seg S b = [x, mu S, y] ∧ 1 ≤ x ∧ 1 ≤ y := by
  have := mu_ge S
  have := base_ge S b.val
  unfold seg
  split
  · exact ⟨_, _, rfl, by unfold haltAddr; omega, by unfold haltAddr; omega⟩
  · exact ⟨_, _, rfl, by omega, by omega⟩

theorem famBody_eq (i : Nat) : ∃ x xs, famBody S i = x :: xs ∧ 1 ≤ x := by
  have := mu_ge S
  unfold famBody
  cases prodAt S i with
  | nil => exact ⟨om S, [mu S], rfl, by unfold om; omega⟩
  | cons a p =>
    obtain ⟨x, y, hxy, hx, _⟩ := seg_eq S a
    exact ⟨x, _, by rw [List.flatMap_cons, hxy]; rfl, hx⟩

/-- The long output: the body of the family, then `w t`. -/
theorem cellOut_sym0 (b : Fin k) :
    cellOut (compile S) (b.val + 3) 0 = famBody S b.val ++ [wAddr, tAddr] := by
  obtain ⟨x, xs, hx, h1⟩ := famBody_eq S b.val
  rw [cellOut, getD_sym, fam, hx]; simp; omega

/-- The short output, from the cell that holds `w`. -/
theorem cellOut_sym1 (b : Fin k) :
    cellOut (compile S) (b.val + 3) (3 * (prodAt S b.val).length + 2) = [wAddr + 1, tAddr] := by
  obtain ⟨x, xs, hx, h1⟩ := famBody_eq S b.val
  have hl := length_famBody S b.val
  rw [hx, List.length_cons] at hl
  have e : 3 * (prodAt S b.val).length + 2 = xs.length + 1 := by omega
  rw [cellOut, getD_sym, fam, hx, e]
  simp only [List.headD_cons, List.tail_cons, List.getD_cons_succ, List.drop_succ_cons,
    getD_append_length, drop_append_length_succ]

theorem famBody_pos (i : Nat) : ∀ x ∈ famBody S i, 1 ≤ x := by
  have := mu_ge S
  intro x hx
  rw [famBody, List.mem_append, List.mem_flatMap] at hx
  rcases hx with ⟨a, _, hxa⟩ | hx
  · obtain ⟨x0, y0, hxy, hx0, hy0⟩ := seg_eq S a
    rw [hxy] at hxa
    simp at hxa
    rcases hxa with rfl | rfl | rfl <;> omega
  · simp [om] at hx
    rcases hx with rfl | rfl <;> omega

/-! ## Reads -/

/-- Two consecutive reads in one family below the top: both legal, and the
    stale list is as before. -/
theorem lsteps_pair {u₁ u₂ v₁ v₂ f i₁ i₂ : Nat} {rest : List Nat} (c : Bool) (hf : f ≤ k + 3)
    (h₁ : locate (compile S) u₁ = some (f, i₁)) (h₂ : locate (compile S) u₂ = some (f, i₂))
    (t₁ : ∀ x ∈ (cellOut (compile S) f i₁).tail, 1 ≤ x)
    (t₂ : ∀ x ∈ (cellOut (compile S) f i₂).tail, 1 ≤ x) :
    LSteps (compile S) 2 ⟨u₁ :: v₁ :: u₂ :: v₂ :: rest, st (k + 3) c⟩
      ⟨rest ++ cellOut (compile S) f i₁ ++ cellOut (compile S) f i₂, st (k + 3) c⟩ := by
  have a := lsteps_read (v := v₁) (rest := u₂ :: v₂ :: rest) h₁ (take_st c hf) t₁
  have b := lsteps_read (v := v₂) (rest := rest ++ cellOut (compile S) f i₁)
    (σ := toggle (st (k + 3) c) f) h₂ (by rw [take_toggle]; exact take_st c hf) t₂
  rw [toggle_toggle] at b
  exact a.trans b

theorem lsteps_mu (c : Bool) (v : Nat) (rest : List Nat) :
    LSteps (compile S) 1 ⟨mu S :: v :: rest, st (k + 3) c⟩
      ⟨rest ++ [mu S, mu S], st (k + 3) (!c)⟩ := by
  have := mu_ge S
  have a := lsteps_read (v := v) (rest := rest) (locate_mu S) (take_st c (Nat.le_refl _))
    (by rw [cellOut_mu]; intro x hx; simp at hx; omega)
  rwa [cellOut_mu, toggle_st] at a

theorem lsteps_om (c : Bool) (v : Nat) (rest : List Nat) :
    LSteps (compile S) 1 ⟨om S :: v :: rest, st (k + 3) c⟩
      ⟨rest ++ [om S], st (k + 3) (!c)⟩ := by
  have a := lsteps_read (v := v) (rest := rest) (locate_om S) (take_st c (Nat.le_refl _))
    (by rw [cellOut_om]; intro x hx; simp at hx)
  rwa [cellOut_om, toggle_st] at a

theorem lsteps_tt (c : Bool) (v₁ v₂ : Nat) (rest : List Nat) :
    LSteps (compile S) 2 ⟨tAddr :: v₁ :: tAddr :: v₂ :: rest, st (k + 3) c⟩
      ⟨rest ++ [mu S] ++ [mu S], st (k + 3) c⟩ := by
  have a := lsteps_pair S (v₁ := v₁) (v₂ := v₂) (rest := rest) c (by omega) (locate_t S) (locate_t S)
    (by rw [cellOut_t]; intro x hx; simp at hx) (by rw [cellOut_t]; intro x hx; simp at hx)
  rwa [cellOut_t] at a

theorem lsteps_ww (c : Bool) (v₁ v₂ : Nat) (rest : List Nat) :
    LSteps (compile S) 2 ⟨wAddr :: v₁ :: (wAddr + 1) :: v₂ :: rest, st (k + 3) c⟩
      ⟨rest ++ [mu S, wAddr, tAddr] ++ [wAddr + 1, tAddr], st (k + 3) c⟩ := by
  have a := lsteps_pair S (v₁ := v₁) (v₂ := v₂) (rest := rest) c (by omega) (locate_w S) (locate_w' S)
    (by rw [cellOut_w]; intro x hx; simp [wAddr, tAddr] at hx; omega)
    (by rw [cellOut_w']; intro x hx; simp [tAddr] at hx; omega)
  rwa [cellOut_w, cellOut_w'] at a

/-- The two reads of an active segment. -/
theorem lsteps_sym (c : Bool) (b : Fin k) (v₁ v₂ : Nat) (rest : List Nat) :
    LSteps (compile S) 2
      ⟨base S b.val :: v₁ :: (base S b.val + (3 * (prodAt S b.val).length + 2)) :: v₂ :: rest,
        st (k + 3) c⟩
      ⟨rest ++ (famBody S b.val ++ [wAddr, tAddr]) ++ [wAddr + 1, tAddr], st (k + 3) c⟩ := by
  have hl := length_fam S b.val
  have h0 : locate (compile S) (base S b.val) = some (b.val + 3, 0) := by
    have := locate_sym S b 0 (by omega)
    rwa [Nat.add_zero] at this
  have a := lsteps_pair S (v₁ := v₁) (v₂ := v₂) (rest := rest) c (by have := b.isLt; omega) h0
    (locate_sym S b (3 * (prodAt S b.val).length + 2) (by omega))
    (by
      rw [cellOut_sym0]; intro x hx
      have hx' := List.mem_of_mem_tail hx
      rw [List.mem_append] at hx'
      rcases hx' with h | h
      · exact famBody_pos S _ x h
      · simp [wAddr, tAddr] at h; omega)
    (by rw [cellOut_sym1]; intro x hx; simp [tAddr] at hx; omega)
  rwa [cellOut_sym0, cellOut_sym1] at a

end Compile

/-! ## Halted states and whole runs -/

theorem step_of_isHalted (P : Prog) (s : PState) (h : P.isHalted s = true) : P.step s = s := by
  obtain ⟨w, σ⟩ := s
  match w with
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest =>
    cases hl : locate P u with
    | none => simp [Prog.step, hl]
    | some p => simp [Prog.isHalted, hl] at h

theorem iter_of_isHalted (P : Prog) (s : PState) (h : P.isHalted s = true) (n : Nat) :
    iter P.step n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show iter P.step n (P.step s) = s
    rw [step_of_isHalted P s h, ih]

/-- A run is legal if every state of a class is either halted and legal or
    leads by legal steps, at least one, to another state of the class. -/
theorem legal_of_sim (P : Prog) (R : PState → Prop)
    (h : ∀ s, R s → (P.isHalted s = true ∧ P.legalAt s = true) ∨
      ∃ m s', 0 < m ∧ LSteps P m s s' ∧ R s') :
    ∀ s, R s → P.Legal s := by
  intro s hs n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    rcases h s hs with ⟨hh, hl⟩ | ⟨m, s', hm, hst, hR⟩
    · rw [iter_of_isHalted P s hh]; exact hl
    · by_cases hnm : n < m
      · exact hst.2 n hnm
      · have e : n = m + (n - m) := by omega
        rw [e, iter_add, hst.1]
        exact ih (n - m) (by omega) s' hR

/-! ## The size of the compiled program -/

theorem size_cons (f : List Nat) (P : Prog) : size (f :: P) = f.length + 1 + size P := by
  simp [size]

section Size

variable {k : Nat} (S : TwoTag (Fin k))

theorem size_range (rest : Prog) (n i : Nat) :
    size ((List.range' i n).map (fam S) ++ rest) + base S i = base S (i + n) + size rest := by
  induction n generalizing i with
  | zero => simp [Nat.add_comm]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.cons_append, size_cons]
    have h := ih (i + 1)
    have hb := base_succ S i
    have e : i + (n + 1) = i + 1 + n := by omega
    rw [e]; omega

theorem size_compile : size (compile S) = mu S + 3 := by
  have h := size_range S [[mu S - 1, mu S]] k 0
  rw [Nat.zero_add] at h
  have h0 : base S 0 = 8 := rfl
  have h1 : size [[mu S - 1, mu S]] = 3 := rfl
  have h2 : mu S = base S k := rfl
  rw [compile_eq, size_cons, size_cons, size_cons]
  simp only [List.length_cons, List.length_nil]
  omega

theorem length_compile : (compile S).length = k + 4 := by
  simp [compile]

end Size

/-! ## Legal steps between words -/

/-- At least `m` legal steps lead from the word `w` to the word `w'`, with
    every family below the top fresh at both ends, whatever the state of the
    top one. -/
def Go {k : Nat} (S : TwoTag (Fin k)) (m : Nat) (w w' : List Nat) : Prop :=
  ∀ c, ∃ n c', m ≤ n ∧ LSteps (compile S) n ⟨w, st (k + 3) c⟩ ⟨w', st (k + 3) c'⟩

section Go

variable {k : Nat} {S : TwoTag (Fin k)}

theorem Go.refl (w : List Nat) : Go S 0 w w := fun c => ⟨0, c, Nat.le_refl _, LSteps.refl _ _⟩

theorem Go.trans {a b : Nat} {w w' w'' : List Nat} (h₁ : Go S a w w') (h₂ : Go S b w' w'') :
    Go S (a + b) w w'' := by
  intro c
  obtain ⟨n₁, c₁, hn₁, l₁⟩ := h₁ c
  obtain ⟨n₂, c₂, hn₂, l₂⟩ := h₂ c₁
  exact ⟨n₁ + n₂, c₂, by omega, l₁.trans l₂⟩

theorem Go.mono {a b : Nat} {w w' : List Nat} (h : Go S a w w') (hb : b ≤ a) : Go S b w w' := by
  intro c
  obtain ⟨n, c', hn, l⟩ := h c
  exact ⟨n, c', by omega, l⟩

theorem go_mu (W : List Nat) (hW : W ≠ []) : Go S 1 (mu S :: W) (W.tail ++ [mu S, mu S]) := by
  obtain ⟨v, T, rfl⟩ := List.exists_cons_of_ne_nil hW
  exact fun c => ⟨1, !c, Nat.le_refl _, lsteps_mu S c v T⟩

theorem go_om (W : List Nat) (hW : W ≠ []) : Go S 1 (om S :: W) (W.tail ++ [om S]) := by
  obtain ⟨v, T, rfl⟩ := List.exists_cons_of_ne_nil hW
  exact fun c => ⟨1, !c, Nat.le_refl _, lsteps_om S c v T⟩

theorem go_tt (v : Nat) (W : List Nat) (hW : W ≠ []) :
    Go S 2 (tAddr :: v :: tAddr :: W) (W.tail ++ [mu S] ++ [mu S]) := by
  obtain ⟨v', T, rfl⟩ := List.exists_cons_of_ne_nil hW
  exact fun c => ⟨2, c, Nat.le_refl _, lsteps_tt S c v v' T⟩

theorem go_ww (v : Nat) (W : List Nat) (hW : W ≠ []) :
    Go S 2 (wAddr :: v :: (wAddr + 1) :: W)
      (W.tail ++ [mu S, wAddr, tAddr] ++ [wAddr + 1, tAddr]) := by
  obtain ⟨v', T, rfl⟩ := List.exists_cons_of_ne_nil hW
  exact fun c => ⟨2, c, Nat.le_refl _, lsteps_ww S c v v' T⟩

theorem go_sym (b : Fin k) (v : Nat) (W : List Nat) (hW : W ≠ []) :
    Go S 2 (base S b.val :: v :: (base S b.val + (3 * (prodAt S b.val).length + 2)) :: W)
      (W.tail ++ (famBody S b.val ++ [wAddr, tAddr]) ++ [wAddr + 1, tAddr]) := by
  obtain ⟨v', T, rfl⟩ := List.exists_cons_of_ne_nil hW
  exact fun c => ⟨2, c, Nat.le_refl _, lsteps_sym S c b v v' T⟩

end Go

/-! ## Items

The word of the program is a sequence of segments of symbols with two kinds
of junk between them: pairs `μ μ` and the inert block `ω μ w t w' t`. -/

inductive Item (k : Nat) where
  | sym (b : Fin k)
  | mm
  | bb

section Items

variable {k : Nat} (S : TwoTag (Fin k))

def Item.flat : Item k → List Nat
  | .sym b => seg S b
  | .mm => [mu S, mu S]
  | .bb => [om S, mu S, wAddr, tAddr, wAddr + 1, tAddr]

def flat : List (Item k) → List Nat
  | [] => []
  | x :: I => Item.flat S x ++ flat I

/-- The symbols among the items. -/
def syms : List (Item k) → List (Fin k)
  | [] => []
  | .sym b :: I => b :: syms I
  | .mm :: I => syms I
  | .bb :: I => syms I

/-- What junk becomes when it is read from its second cell on. -/
def odd : List (Item k) → List (Item k)
  | [] => []
  | .sym _ :: I => odd I
  | .mm :: I => .mm :: odd I
  | .bb :: I => .mm :: .mm :: odd I

theorem flat_append (I I' : List (Item k)) : flat S (I ++ I') = flat S I ++ flat S I' := by
  induction I with
  | nil => rfl
  | cons x I ih => simp [flat, ih]

theorem syms_append (I I' : List (Item k)) : syms (I ++ I') = syms I ++ syms I' := by
  induction I with
  | nil => rfl
  | cons x I ih => cases x <;> simp [syms, ih]

theorem syms_odd (I : List (Item k)) : syms (odd I) = [] := by
  induction I with
  | nil => rfl
  | cons x I ih => cases x <;> simp [syms, odd, ih]

theorem syms_map_sym (p : List (Fin k)) : syms (p.map Item.sym) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [syms, ih]

theorem flat_map_sym (p : List (Fin k)) : flat S (p.map Item.sym) = p.flatMap (seg S) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [flat, Item.flat, ih]

theorem tail_append_cons (A : List Nat) (e : Nat) (Y Z : List Nat) :
    (A ++ e :: Y).tail ++ Z = (A ++ e :: (Y ++ Z)).tail := by
  cases A <;> simp

/-- Junk read from its first cell reproduces itself. -/
theorem even_pass (J : List (Item k)) (hJ : syms J = []) :
    ∀ X : List Nat, Go S 0 (flat S J ++ X) (X ++ flat S J) := by
  induction J with
  | nil => intro X; simpa [flat] using Go.refl (S := S) X
  | cons x J ih =>
    intro X
    cases x with
    | sym b => simp [syms] at hJ
    | mm =>
      have a : Go S 1 (mu S :: mu S :: (flat S J ++ X)) (flat S J ++ (X ++ [mu S, mu S])) := by
        have := go_mu (S := S) (mu S :: (flat S J ++ X)) (by simp)
        simpa using this
      have b := ih hJ (X ++ [mu S, mu S])
      have e : X ++ flat S (.mm :: J) = X ++ [mu S, mu S] ++ flat S J := by
        simp [flat, Item.flat]
      rw [e]
      exact (a.trans b).mono (Nat.zero_le _)
    | bb =>
      have a : Go S 1 (om S :: mu S :: wAddr :: tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ X))
          (wAddr :: tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ (X ++ [om S]))) := by
        have := go_om (S := S)
          (mu S :: wAddr :: tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ X)) (by simp)
        simpa using this
      have b : Go S 2 (wAddr :: tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ (X ++ [om S])))
          (flat S J ++ (X ++ [om S, mu S, wAddr, tAddr, wAddr + 1, tAddr])) := by
        have := go_ww (S := S) tAddr (tAddr :: (flat S J ++ (X ++ [om S]))) (by simp)
        simpa using this
      have c := ih hJ (X ++ [om S, mu S, wAddr, tAddr, wAddr + 1, tAddr])
      have e : X ++ flat S (.bb :: J)
          = X ++ [om S, mu S, wAddr, tAddr, wAddr + 1, tAddr] ++ flat S J := by
        simp [flat, Item.flat]
      rw [e]
      exact ((a.trans b).trans c).mono (Nat.zero_le _)

/-- Junk read from its second cell on turns into pairs `μ μ`. -/
theorem odd_pass (J : List (Item k)) (hJ : syms J = []) :
    ∀ (e : Nat) (Y : List Nat), Go S 0 ((flat S J ++ e :: Y).tail) (Y ++ flat S (odd J)) := by
  induction J with
  | nil => intro e Y; simpa [flat, odd] using Go.refl (S := S) Y
  | cons x J ih =>
    intro e Y
    cases x with
    | sym b => simp [syms] at hJ
    | mm =>
      have a : Go S 1 (mu S :: (flat S J ++ e :: Y))
          ((flat S J ++ e :: (Y ++ [mu S, mu S])).tail) := by
        have := go_mu (S := S) (flat S J ++ e :: Y) (by simp)
        rwa [tail_append_cons] at this
      have b := ih hJ e (Y ++ [mu S, mu S])
      have h : Y ++ flat S (odd (.mm :: J)) = Y ++ [mu S, mu S] ++ flat S (odd J) := by
        simp [flat, odd, Item.flat]
      rw [h]
      exact (a.trans b).mono (Nat.zero_le _)
    | bb =>
      have a : Go S 1 (mu S :: wAddr :: tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ e :: Y))
          (tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ e :: (Y ++ [mu S, mu S]))) := by
        have := go_mu (S := S)
          (wAddr :: tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ e :: Y)) (by simp)
        simpa using this
      have b : Go S 2 (tAddr :: (wAddr + 1) :: tAddr :: (flat S J ++ e :: (Y ++ [mu S, mu S])))
          ((flat S J ++ e :: (Y ++ [mu S, mu S, mu S, mu S])).tail) := by
        have := go_tt (S := S) (wAddr + 1) (flat S J ++ e :: (Y ++ [mu S, mu S])) (by simp)
        rw [List.append_assoc, tail_append_cons] at this
        simpa using this
      have c := ih hJ e (Y ++ [mu S, mu S, mu S, mu S])
      have h : Y ++ flat S (odd (.bb :: J))
          = Y ++ [mu S, mu S, mu S, mu S] ++ flat S (odd J) := by
        simp [flat, odd, Item.flat]
      rw [h]
      exact ((a.trans b).trans c).mono (Nat.zero_le _)

theorem syms_split (I : List (Item k)) (a : Fin k) (t : List (Fin k)) (h : syms I = a :: t) :
    ∃ J I', I = J ++ .sym a :: I' ∧ syms J = [] ∧ syms I' = t := by
  induction I with
  | nil => simp [syms] at h
  | cons x I ih =>
    cases x with
    | sym b =>
      simp only [syms, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨[], I, rfl, rfl, h⟩
    | mm =>
      obtain ⟨J, I', rfl, hJ, hI⟩ := ih h
      exact ⟨.mm :: J, I', rfl, hJ, hI⟩
    | bb =>
      obtain ⟨J, I', rfl, hJ, hI⟩ := ih h
      exact ⟨.bb :: J, I', rfl, hJ, hI⟩

theorem prodAt_of_prod (a : Fin k) (p : List (Fin k)) (hp : S.prod a = some p) :
    prodAt S a.val = p := by
  simp [prodAt, a.isLt, TwoTag.out, hp]

theorem seg_of_some (a : Fin k) (p : List (Fin k)) (hp : S.prod a = some p) :
    seg S a = [base S a.val, mu S, base S a.val + (3 * p.length + 2)] := by
  simp [seg, hp, Nat.add_assoc]

theorem seg_of_none (a : Fin k) (hp : S.prod a = none) :
    seg S a = [haltAddr S, mu S, haltAddr S] := by
  simp [seg, hp]

/-- Moving the junk in front of the first symbol to the end. -/
theorem go_norm (I : List (Item k)) (a : Fin k) (t : List (Fin k)) (h : syms I = a :: t) :
    ∃ I', Go S 0 (flat S I) (flat S (.sym a :: I')) ∧ syms (.sym a :: I') = a :: t := by
  obtain ⟨J, I0, rfl, hJ, hI0⟩ := syms_split I a t h
  refine ⟨I0 ++ J, ?_, by simp [syms, syms_append, hJ, hI0]⟩
  have := even_pass S J hJ (flat S (.sym a :: I0))
  have e : flat S (.sym a :: (I0 ++ J)) = flat S (.sym a :: I0) ++ flat S J := by
    simp [flat, flat_append]
  rw [flat_append, e]; exact this

/-- One step of the tag system: the segment of `a` is read twice and puts out
    the segments of its production and an inert block; the junk up to the
    next segment is read from its second cell; that segment is skipped. -/
theorem go_step (a : Fin k) (p : List (Fin k)) (hp : S.prod a = some p) (I : List (Item k))
    (a' : Fin k) (rest : List (Fin k)) (hI : syms I = a' :: rest) :
    ∃ I'', Go S 1 (flat S (.sym a :: I)) (flat S I'') ∧ syms I'' = rest ++ p := by
  obtain ⟨J, I', rfl, hJ, hI'⟩ := syms_split I a' rest hI
  obtain ⟨e, y, hseg, _, _⟩ := seg_eq S a'
  have hpa := prodAt_of_prod S a p hp
  refine ⟨I' ++ (p.map Item.sym ++ (.bb :: (odd J ++ [.mm]))), ?_,
    by simp [syms_append, syms, syms_map_sym, syms_odd, hI']⟩
  have hw : flat S (.sym a :: (J ++ .sym a' :: I'))
      = base S a.val :: mu S :: (base S a.val + (3 * (prodAt S a.val).length + 2)) ::
          (flat S J ++ e :: (mu S :: y :: flat S I')) := by
    rw [hpa]; simp [flat, Item.flat, flat_append, seg_of_some S a p hp, hseg]
  have s1 := go_sym (S := S) a (mu S) (flat S J ++ e :: (mu S :: y :: flat S I')) (by simp)
  rw [List.append_assoc, tail_append_cons] at s1
  have s2 := odd_pass S J hJ e
    ((mu S :: y :: flat S I') ++ ((famBody S a.val ++ [wAddr, tAddr]) ++ [wAddr + 1, tAddr]))
  have s3 := go_mu (S := S)
    (y :: (flat S I' ++ ((famBody S a.val ++ [wAddr, tAddr]) ++ [wAddr + 1, tAddr])
      ++ flat S (odd J))) (by simp)
  have e3 : flat S (I' ++ (p.map Item.sym ++ (.bb :: (odd J ++ [.mm]))))
      = (y :: (flat S I' ++ ((famBody S a.val ++ [wAddr, tAddr]) ++ [wAddr + 1, tAddr])
          ++ flat S (odd J))).tail ++ [mu S, mu S] := by
    simp [flat_append, flat, Item.flat, flat_map_sym, famBody, hpa]
  rw [hw, e3]
  exact ((s1.trans s2).trans s3).mono (by omega)

/-! ## The simulation -/

/-- The program state stands for the word `sw` of the system: its word is a
    sequence of items that starts with a segment, the segments spell `sw`,
    and every family below the top is fresh. -/
def Rel (sw : List (Fin k)) (s : PState) : Prop :=
  S.NeverShort sw ∧ ∃ (a : Fin k) (I : List (Item k)) (c : Bool),
    s = ⟨flat S (.sym a :: I), st (k + 3) c⟩ ∧ syms (.sym a :: I) = sw

theorem st_false (n : Nat) : st n false = replicate (n + 1) false := by
  simp [st, List.replicate_succ']

theorem rel_init (w : List (Fin k)) (h : S.NeverShort w) :
    Rel S w ((compile S).init (encWord S w)) := by
  cases w with
  | nil => exact absurd (h 0) (by simp [TwoTag.run])
  | cons a w' =>
    refine ⟨h, a, w'.map Item.sym, false, ?_, by simp [syms, syms_map_sym]⟩
    have e : flat S (.sym a :: w'.map Item.sym) = encWord S (a :: w') := by
      have := flat_map_sym S (a :: w')
      simpa [encWord] using this
    rw [e, Prog.init, length_compile, st_false]

theorem rel_halted {sw : List (Fin k)} {s : PState} (hR : Rel S sw s)
    (hh : S.isHalted sw = true) :
    (compile S).isHalted s = true ∧ (compile S).legalAt s = true := by
  obtain ⟨hN, a, I, c, rfl, rfl⟩ := hR
  have h2 := hN 0
  cases hI : syms I with
  | nil => simp [TwoTag.run, syms, hI] at h2
  | cons a2 rest' =>
    have hp : S.prod a = none := by
      simpa [syms, hI, TwoTag.isHalted] using hh
    have hw : flat S (.sym a :: I) = haltAddr S :: mu S :: haltAddr S :: flat S I := by
      simp [flat, Item.flat, seg_of_none S a hp]
    rw [hw]
    constructor
    · simp [Prog.isHalted, locate_halt]
    · have hl : (compile S).length - 1 = k + 3 := by rw [length_compile]; rfl
      have hs : size (compile S) ≤ haltAddr S + 1 := by rw [size_compile, haltAddr]; omega
      simp only [Prog.legalAt, locate_halt, hl, take_st c (Nat.le_refl _), decide_eq_true hs,
        Bool.and_self]

theorem rel_back {sw : List (Fin k)} {s : PState} (hR : Rel S sw s)
    (hh : (compile S).isHalted s = true) : S.isHalted sw = true := by
  obtain ⟨hN, a, I, c, rfl, rfl⟩ := hR
  have h2 := hN 0
  cases hI : syms I with
  | nil => simp [TwoTag.run, syms, hI] at h2
  | cons a2 rest' =>
    cases hp : S.prod a with
    | none => simp [syms, hI, TwoTag.isHalted, hp]
    | some p =>
      have hw : flat S (.sym a :: I)
          = base S a.val :: mu S :: (base S a.val + (3 * p.length + 2)) :: flat S I := by
        simp [flat, Item.flat, seg_of_some S a p hp]
      have hloc : locate (compile S) (base S a.val) = some (a.val + 3, 0) := by
        have := locate_sym S a 0 (by rw [length_fam]; omega)
        rwa [Nat.add_zero] at this
      rw [hw] at hh
      simp [Prog.isHalted, hloc] at hh

theorem rel_running {sw : List (Fin k)} {s : PState} (hR : Rel S sw s)
    (hh : S.isHalted sw = false) :
    ∃ m s', 0 < m ∧ LSteps (compile S) m s s' ∧ Rel S (S.step sw) s' := by
  obtain ⟨hN, a, I, c, rfl, rfl⟩ := hR
  have h2 := hN 0
  have hN' : S.NeverShort (S.step (syms (.sym a :: I))) := fun j => hN (j + 1)
  cases hI : syms I with
  | nil => simp [TwoTag.run, syms, hI] at h2
  | cons a2 rest' =>
    cases hp : S.prod a with
    | none => simp [syms, hI, TwoTag.isHalted, hp] at hh
    | some p =>
      have hstep : S.step (syms (.sym a :: I)) = rest' ++ p := by
        simp [syms, hI, TwoTag.step, hp]
      rw [hstep] at hN' ⊢
      obtain ⟨I2, g1, hs2⟩ := go_step S a p hp I a2 rest' hI
      have h3 := hN' 0
      cases hrp : rest' ++ p with
      | nil => rw [hrp] at h3; simp [TwoTag.run] at h3
      | cons a3 t =>
        obtain ⟨I3, g2, hs3⟩ := go_norm S I2 a3 t (hs2.trans hrp)
        obtain ⟨n, c', hn, l⟩ := (g1.trans g2) c
        exact ⟨n, _, by omega, l, by rw [← hrp]; exact hN', a3, I3, c', rfl, hs3⟩

end Items

/-- On the program of a 2-tag system whose run is never short, every step is
    legal, and the program halts exactly when the system does. -/
theorem transformSpec : TransformSpec := by
  intro k S w hN
  have h0 := rel_init S w hN.neverShort
  constructor
  · refine legal_of_sim (compile S) (fun s => ∃ sw, Rel S sw s) ?_ _ ⟨w, h0⟩
    rintro s ⟨sw, hR⟩
    cases hh : S.isHalted sw with
    | true => exact Or.inl (rel_halted S hR hh)
    | false =>
      obtain ⟨m, s', hm, hl, hR'⟩ := rel_running S hR hh
      exact Or.inr ⟨m, s', hm, hl, _, hR'⟩
  · have := halts_iff_of_simulation S.step (compile S).step S.isHalted (compile S).isHalted
      (Rel S)
      (fun b hb => by rw [step_of_isHalted _ b hb]; exact hb)
      (fun a b hR ha => ⟨0, (rel_halted S hR ha).1⟩)
      (fun a b hR hb => ⟨0, rel_back S hR hb⟩)
      (fun a b hR ha => by
        obtain ⟨m, s', hm, hl, hR'⟩ := rel_running S hR ha
        exact ⟨m, hm, by rw [hl.1]; exact hR'⟩)
      h0
    unfold Prog.Halts TwoTag.Halts
    simpa [TwoTag.run_eq_iter] using this

/-- A standard universal Turing machine with 2 states and 17 symbols, if
    `MachineSpec` holds. -/
def witnessOfMachineSpec (hM : MachineSpec) : StandardUTMWitness machine :=
  witness hM transformSpec

end M2N17

end Utmost
