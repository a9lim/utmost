import Utmost.Exempt
import Utmost.Cell

/-!
# `---1LB_1LC0RD_0LC1LA_0RB1RD`: a potential that falls at every step

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 257,679,743), #9 of the few-visit
lane (`decidability/targets/4x2-few.md`). `A`: 0 halts, 1 → 1LB. `B`: 0 → 1LC, 1 → 0RD.
`C`: 0 → 0LC, 1 → 1LA. `D`: 0 → 0RB, 1 → 1RD.

**The certificate** is the three-part one of `Utmost/Exempt.lean`: the closed set `C:[0].*`
(`C` walking left over blanks forever), the frontier `B:.*0[0]` exempt, and a rank of four
levels for everything else. The definitions from `machine` to `machine_decided_of_exempt` are
the output of

```bash
utmost rank ---1LB_1LC0RD_0LC1LA_0RB1RD --sweep --exempt 'B:.*0[0]' --closed 'C:[0].*' \
  --lean machine
```

unchanged. The rest proves that every exempt configuration halts or enters the closed set
(`exempt_settles`).

**The frontier.** Put the exempt `B` at cell `0`, with a 0 at cell `-1`. Its first step writes
a 1 at cell `0`, and from then on the cells from `0` rightwards are a binary counter on the
even cells, least significant first, with the odd cells blank (`JF`). The head leaves the
cells left of `0` only for an excursion into the counter: `D` reading cell `-1` steps in, `B`
adds one (`inc`, carrying over 1s), and `C` walks back. From `D` on a 0 the excursion adds one
from cell `0` and `C` comes back to cell `-1`; from `D` on a 1 it adds one from cell `2`, `C`
stops at the 1 in cell `0`, and `A` comes back to cell `-1` (`exc_one`); from `B` on a 1 the
same excursion brings `A` back to the 0 that `B` left at cell `-1`, and the run halts.

**The potential.** Left of cell `0`, read the cells from `-1` leftwards as a binary number,
cell `-1` least significant (`St.W`, `val`), and set `phi = 4 · val W − κ(q) · 2^k` with the
head `k` cells left of `-1` and `κ = (A 3, B 2, C 4, D −2)` (`St.phi`). Each of the seven moving
transitions lowers `phi` by at least `2^k`, from any tape, and each excursion lowers it by 5
or 6. Since `W` keeps its length until the run settles (a head that walks off the left end
settles within two steps), `phi` is bounded below, and the run halts or enters the closed set
(`settles_of_inv`).

**The invariant** (`Inv`) is what the excursions need: cell `0` holds a 1 whenever `D` or `B`
reads a 1 at cell `-1`. It follows from parities of the distance to the first 1 (`lead`): `D`
reads a 0 only an even distance past a 1 (`dpar`), `B` comes from `A` with two 1s to its right
or from `D` a cell back (`bpar`), `A` has a 1 to its right (`a1`), and cell `0` holds a 1
whenever the first 1 left of it is an odd distance away (`kc`). `next` checks all of it, and
the potential, case by case over the eight transitions.
-/

namespace Decidability.M4N2.Few.F9

/-- Standard-format TM (4, 2): `---1LB_1LC0RD_0LC1LA_0RB1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 2
    [0, 1, 2, 1, 2, 1]
    [0, 1, 1, 1]
    0x300

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `B:.*0[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x1000000010

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0x4502554504c04504d44534c0450240440240,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0xffff31 0xff91 0xf0f000f0f0f0f000f0f0f0f0f0f0f0003020000020000000,
  .ofPacked 4 2 3 2 2 2 0x1 0x1 0x858185810101 0x12624101 0x220021000000200021002000210000002200210021002000280020002100000001000000000000000500000000000000,
  .ofPacked 4 2 3 2 3 1 0x1 0x1 0x20f0783c1e0f31 0xa4d269391 0x28140a06209048241028148241209040000028140a06209048241028148241209040000028140a06209049048028149048209040000]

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

open Utmost

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem sym_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

/-! ## Settling -/

/-- `machine` gets from `c` to `c'`. -/
abbrev Rch (c c' : Config 4 2) : Prop := Utmost.Reaches machine c c'

theorem rch_trans {a b c : Config 4 2} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  Utmost.Reaches.trans h₁ h₂

theorem rch_run {c c' : Config 4 2} (k : Nat) (h : run machine k c = c') : Rch c c' := ⟨k, h⟩

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_rch {c c' : Config 4 2} (h : Rch c c') (h' : Settles c') : Settles c :=
  Rank.reaches_of_reaches h h'

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

theorem settles_same {q : Fin 4} {t t' : Tape 2} (h : t.Same t')
    (h' : Settles (.running q t')) : Settles (.running q t) :=
  (Rank.reaches_settled_congr hwf machine (c := .running q t) (c' := .running q t')
    ⟨rfl, h⟩).2 h'

/-- `C` on a blank with nothing to its left: the closed set (`C:[0].*`), whatever lies to
    its right. -/
theorem closed_C (r : List (Fin 2)) : Settles (.running sC ⟨[], O, r⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 2 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 2, machineClosed.nonhalt 0 2 0 c.val = true := by decide +kernel
  exact key ⟨_, hr⟩

/-! ## The counter right of the start

Right of the start cell the odd cells stay blank: the even cells are a binary counter, least
significant digit first, that `B` increments and `C` walks back over. -/

/-- The odd cells of a list are blank. -/
def JF : List (Fin 2) → Prop
  | [] => True
  | [_] => True
  | _ :: c :: r => c = O ∧ JF r

/-- `D` on a blank steps right into `B`. -/
theorem run_D0 (l r : List (Fin 2)) :
    run machine 1 (.running sD ⟨l, O, r⟩) = .running sB ⟨O :: l, r.headD O, r.tail⟩ := by
  cases r <;> rfl

/-- `B` on a 1 steps right into `D`. -/
theorem run_B1 (l r : List (Fin 2)) :
    run machine 1 (.running sB ⟨l, I, r⟩) = .running sD ⟨O :: l, r.headD O, r.tail⟩ := by
  cases r <;> rfl

/-- `D` on a 1 steps right. -/
theorem run_D1 (l r : List (Fin 2)) :
    run machine 1 (.running sD ⟨l, I, r⟩) = .running sD ⟨I :: l, r.headD O, r.tail⟩ := by
  cases r <;> rfl

/-- `B` at the start of the counter adds one and `C` comes back to the cell before it. -/
theorem inc : ∀ (R : List (Fin 2)), JF R → ∀ (x : Fin 2) (l : List (Fin 2)),
    ∃ R', JF R' ∧ Rch (.running sB ⟨x :: l, R.headD O, R.tail⟩) (.running sC ⟨l, x, R'⟩)
  | [], _, x, l => ⟨[I], trivial, rch_run 1 rfl⟩
  | [b], _, x, l => by
    rcases sym_cases b with rfl | rfl
    · exact ⟨[I], trivial, rch_run 1 rfl⟩
    · exact ⟨[O, O, I], ⟨rfl, trivial⟩, rch_run 5 rfl⟩
  | b :: c :: r, h, x, l => by
    obtain ⟨hc, hr⟩ := h
    subst hc
    rcases sym_cases b with rfl | rfl
    · exact ⟨I :: O :: r, ⟨rfl, hr⟩, rch_run 1 rfl⟩
    · obtain ⟨R', hR', hrun⟩ := inc r hr O (O :: x :: l)
      refine ⟨O :: O :: R', ⟨rfl, hR'⟩, ?_⟩
      exact rch_trans (rch_run 1 rfl) (rch_trans (rch_run 1 (run_D0 _ r))
        (rch_trans hrun (rch_run 2 rfl)))

/-- `D` at cell `0` on a 1, with `v` at cell `-1`: the counter from cell `2` adds one, `C`
    walks back to the 1 at cell `0`, and `A` reads cell `-1`. -/
theorem exc_one (v : Fin 2) (L : List (Fin 2)) : ∀ (R₁ : List (Fin 2)), JF (I :: R₁) →
    ∃ R', JF R' ∧ Rch (.running sD ⟨v :: L, I, R₁⟩) (.running sA ⟨L, v, I :: O :: R'⟩)
  | [], _ => by
    obtain ⟨R', hR', hrun⟩ := inc [] trivial O (I :: v :: L)
    exact ⟨R', hR', rch_trans (rch_run 2 rfl) (rch_trans hrun (rch_run 2 rfl))⟩
  | c :: r, h => by
    obtain ⟨hc, hr⟩ := h
    subst hc
    obtain ⟨R', hR', hrun⟩ := inc r hr O (I :: v :: L)
    exact ⟨R', hR', rch_trans (rch_run 1 rfl) (rch_trans (rch_run 1 (run_D0 _ r))
      (rch_trans hrun (rch_run 2 rfl)))⟩

/-! ## Configurations left of the frontier

Number the cells so that the frontier start is `B` at cell `0` with a 0 at cell `-1`. After
the first step the head is at or left of cell `-1` except inside the excursions of
`exc_one` and `inc`, and the cells from `0` rightwards are the counter. `St` is such a
configuration: the head reads `h` with `L` to its left, `M` is the cells from the head's right
neighbour to cell `-1` (nearest first), and `R` the counter from cell `0`. -/

structure St where
  q : Fin 4
  L : List (Fin 2)
  h : Fin 2
  M : List (Fin 2)
  R : List (Fin 2)

def St.cfg (s : St) : Config 4 2 := .running s.q ⟨s.L, s.h, s.M ++ s.R⟩

/-- The cells from `-1` leftwards. -/
def St.W (s : St) : List (Fin 2) := s.M.reverse ++ s.h :: s.L

/-- Cell `0`. -/
def St.f0 (s : St) : Fin 2 := s.R.headD O

/-- The value of a list of bits, nearest first as the least significant. -/
def val : List (Fin 2) → Nat
  | [] => 0
  | x :: l => x.val + 2 * val l

theorem val_mid (A B : List (Fin 2)) (b : Fin 2) :
    val (A ++ b :: B) = val A + 2 ^ A.length * b.val + 2 * (2 ^ A.length * val B) := by
  induction A with
  | nil => simp [val]
  | cons a A ih =>
    simp only [List.cons_append, val, ih, List.length_cons, Nat.pow_succ,
      Nat.mul_right_comm _ 2]
    omega

theorem vO : (O : Fin 2).val = 0 := rfl
theorem vI : (I : Fin 2).val = 1 := rfl

/-- The weight of each state in the potential. -/
def kap (q : Fin 4) : Int :=
  match q.val with
  | 0 => 3
  | 1 => 2
  | 2 => 4
  | _ => -2

theorem kap_A : kap sA = 3 := rfl
theorem kap_B : kap sB = 2 := rfl
theorem kap_C : kap sC = 4 := rfl
theorem kap_D : kap sD = -2 := rfl

/-- The potential: four times the value of the cells left of the start, read with cell `-1`
    least significant, less the state's weight at the head's place. It falls at every step
    left of the start and over every excursion. -/
def St.phi (s : St) : Int := 4 * (val s.W : Int) - kap s.q * ((2 ^ s.M.length : Nat) : Int)

theorem phi_gen (s : St) (A B : List (Fin 2)) (b : Fin 2) (hW : s.W = A ++ b :: B) :
    s.phi = 4 * ((val A + 2 ^ A.length * b.val + 2 * (2 ^ A.length * val B) : Nat) : Int)
      - kap s.q * ((2 ^ s.M.length : Nat) : Int) := by
  unfold St.phi
  rw [hW, val_mid]

theorem phi_lb (s : St) : 0 ≤ s.phi + 4 * ((2 ^ s.W.length : Nat) : Int) := by
  have hle : 2 ^ s.M.length ≤ 2 ^ s.W.length :=
    Nat.pow_le_pow_right (by decide) (by simp [St.W])
  have hq : s.q = sA ∨ s.q = sB ∨ s.q = sC ∨ s.q = sD := by
    generalize s.q = q; revert q; decide
  have hp : 0 < 2 ^ s.M.length := Nat.two_pow_pos _
  have hv : 0 ≤ val s.W := Nat.zero_le _
  unfold St.phi
  rcases hq with h | h | h | h <;> rw [h]
  · rw [kap_A]; omega
  · rw [kap_B]; omega
  · rw [kap_C]; omega
  · rw [kap_D]; omega

/-! ## Where the first 1 is

`lead l` is the place of the first 1 in `l`. Its parity is what the invariants track: `D`
reads a 0 only an even distance past a 1, and cell `0` holds a 1 whenever the first 1 left of
it is an odd distance away. -/

def lead : List (Fin 2) → Option Nat
  | [] => none
  | x :: l => if x = I then some 0 else (lead l).map (· + 1)

theorem lead_I (l : List (Fin 2)) : lead (I :: l) = some 0 := rfl
theorem lead_O (l : List (Fin 2)) : lead (O :: l) = (lead l).map (· + 1) := rfl

theorem lead_append_some {A : List (Fin 2)} (B : List (Fin 2)) :
    ∀ {i : Nat}, lead A = some i → lead (A ++ B) = some i := by
  induction A with
  | nil => intro i h; exact absurd h (by simp [lead])
  | cons x A ih =>
    intro i h
    rcases sym_cases x with rfl | rfl
    · rw [List.cons_append, lead_O]
      rw [lead_O] at h
      cases hA : lead A with
      | none => rw [hA] at h; exact absurd h (by simp)
      | some i' => rw [hA] at h; rw [ih hA]; exact h
    · exact h

theorem lead_append_none {A : List (Fin 2)} (B : List (Fin 2)) :
    lead A = none → lead (A ++ B) = (lead B).map (· + A.length) := by
  induction A with
  | nil => intro _; show lead B = _; cases lead B <;> rfl
  | cons x A ih =>
    intro h
    rcases sym_cases x with rfl | rfl
    · rw [lead_O] at h
      cases hA : lead A with
      | some i => rw [hA] at h; exact absurd h (by simp)
      | none =>
        rw [List.cons_append, lead_O, ih hA, List.length_cons]
        cases lead B with
        | none => rfl
        | some n => show some (n + A.length + 1) = some (n + (A.length + 1)); rw [Nat.add_assoc]
    · exact absurd h (by simp [lead_I])

/-- A change that keeps the parity of the first 1 past `A`, when `A` has no 1, keeps a
    property of even leads. -/
theorem k_transfer {A B B' : List (Fin 2)} {P : Prop}
    (hK : ∀ j, lead (A ++ B) = some (2 * j) → P)
    (hB : lead A = none → ∀ n', lead B' = some n' → ∃ n, lead B = some n ∧ n % 2 = n' % 2) :
    ∀ j, lead (A ++ B') = some (2 * j) → P := by
  intro j hj
  cases hA : lead A with
  | some i =>
    rw [lead_append_some B' hA] at hj
    exact hK j (by rw [lead_append_some B hA]; exact hj)
  | none =>
    rw [lead_append_none B' hA] at hj
    cases hB' : lead B' with
    | none => rw [hB'] at hj; exact absurd hj (by simp)
    | some n' =>
      rw [hB'] at hj
      have hj' : n' + A.length = 2 * j := Option.some.inj hj
      obtain ⟨n, hn, hmod⟩ := hB hA n' hB'
      refine hK ((n + A.length) / 2) ?_
      rw [lead_append_none B hA, hn]
      show some (n + A.length) = some (2 * ((n + A.length) / 2))
      congr 1
      omega

/-- A list ending in a 1 before `f` has a 1. -/
theorem lead_rev_ne {M : List (Fin 2)} {f : Fin 2} {t : List (Fin 2)}
    (h : M ++ [f] = I :: I :: t) : lead M.reverse ≠ none := by
  cases M with
  | nil => exact absurd (List.cons.inj h).2 (by simp)
  | cons y M =>
    have hy : y = I := (List.cons.inj h).1
    subst hy
    rw [List.reverse_cons]
    cases hA : lead M.reverse with
    | some i => rw [lead_append_some [I] hA]; simp
    | none => rw [lead_append_none [I] hA]; simp [lead_I]

/-! ## The invariant -/

structure Inv (s : St) : Prop where
  /-- The counter's odd cells are blank. -/
  jf : JF s.R
  /-- `D` reads a 0 only an even distance past a 1. -/
  dpar : s.q = sD → s.h = O → ∃ j, lead s.L = some (2 * j)
  /-- `B` came from `A` (two 1s to its right) or from `D` (by `dpar`, a cell back). -/
  bpar : s.q = sB → (∃ t, s.M ++ [s.f0] = I :: I :: t) ∨ (∃ j, lead s.L = some (2 * j + 1))
  /-- `A` has a 1 to its right. -/
  a1 : s.q = sA → ∃ t, s.M ++ [s.f0] = I :: t
  /-- Cell `0` holds a 1 when the first 1 left of it is an odd distance away. -/
  kc : ∀ j, lead s.W = some (2 * j) → s.f0 = I

theorem headD_I {R : List (Fin 2)} (h : R.headD O = I) : ∃ R₁, R = I :: R₁ := by
  cases R with
  | nil => exact absurd h (by decide)
  | cons x R₁ => exact ⟨R₁, by rw [show x = I from h]⟩

/-- One step left of the start, or one excursion, or the end of the run. -/
def Next (s : St) : Prop :=
  Settles s.cfg ∨ ∃ s' : St, Rch s.cfg s'.cfg ∧ Inv s' ∧ s'.W.length = s.W.length ∧ s'.phi < s.phi

theorem W_left (q : Fin 4) (L : List (Fin 2)) (x h : Fin 2) (M R : List (Fin 2)) :
    (St.mk q L x (h :: M) R).W = M.reverse ++ h :: x :: L := by
  simp [St.W]

theorem W_right (q : Fin 4) (L : List (Fin 2)) (y h : Fin 2) (M R : List (Fin 2)) :
    (St.mk q (h :: L) y M R).W = (y :: M).reverse ++ h :: L := by
  simp [St.W]


theorem fin4_cases (q : Fin 4) : q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by revert q; decide

/-! ## The steps -/

theorem next_A1 (L M R : List (Fin 2)) (hI : Inv ⟨sA, L, I, M, R⟩) : Next ⟨sA, L, I, M, R⟩ := by
  cases L with
  | nil => exact Or.inl (settles_of_rch (rch_run 2 rfl) (closed_C _))
  | cons x L =>
    refine Or.inr ⟨⟨sB, L, x, I :: M, R⟩, rch_run 1 rfl, ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hI.a1 rfl
      refine ⟨hI.jf, fun h => absurd h (by simp <;> decide), fun _ => Or.inl ⟨t, ?_⟩,
        fun h => absurd h (by simp <;> decide), ?_⟩
      · show I :: (M ++ [R.headD O]) = I :: I :: t
        rw [show M ++ [R.headD O] = I :: t from ht]
      · intro j hj
        rw [W_left] at hj
        exact hI.kc j hj
    · simp [St.W]
    · rw [phi_gen _ M.reverse (x :: L) I (W_left ..),
        phi_gen ⟨sA, x :: L, I, M, R⟩ M.reverse (x :: L) I rfl]
      simp only [List.length_reverse, List.length_cons, Nat.pow_succ, kap_A, kap_B, vI]
      have := Nat.two_pow_pos M.length
      omega

theorem next_B0 (L M R : List (Fin 2)) (hI : Inv ⟨sB, L, O, M, R⟩) : Next ⟨sB, L, O, M, R⟩ := by
  cases L with
  | nil => exact Or.inl (settles_of_rch (rch_run 1 rfl) (closed_C _))
  | cons x L =>
    refine Or.inr ⟨⟨sC, L, x, I :: M, R⟩, rch_run 1 rfl, ?_, ?_, ?_⟩
    · refine ⟨hI.jf, fun h => absurd h (by simp <;> decide), fun h => absurd h (by simp <;> decide),
        fun h => absurd h (by simp <;> decide), ?_⟩
      intro j hj
      rw [W_left] at hj
      refine k_transfer (A := M.reverse) (B := O :: x :: L) (B' := I :: x :: L) hI.kc ?_ j hj
      intro hA n' hn'
      rw [lead_I] at hn'
      have hn0 : n' = 0 := (Option.some.inj hn').symm
      subst hn0
      rcases hI.bpar rfl with ⟨t, ht⟩ | ⟨j', hj'⟩
      · exact absurd hA (lead_rev_ne ht)
      · refine ⟨2 * j' + 1 + 1, ?_, by omega⟩
        show (lead (x :: L)).map (· + 1) = _
        rw [hj']
        rfl
    · simp [St.W]
    · rw [phi_gen _ M.reverse (x :: L) I (W_left ..),
        phi_gen ⟨sB, x :: L, O, M, R⟩ M.reverse (x :: L) O rfl]
      simp only [List.length_reverse, List.length_cons, Nat.pow_succ, kap_B, kap_C, vI, vO]
      have := Nat.two_pow_pos M.length
      omega

theorem next_B1 (L M R : List (Fin 2)) (hI : Inv ⟨sB, L, I, M, R⟩) : Next ⟨sB, L, I, M, R⟩ := by
  cases M with
  | nil =>
    left
    have hf : R.headD O = I := hI.kc 0 rfl
    obtain ⟨R₁, rfl⟩ := headD_I hf
    obtain ⟨R', _, hrun⟩ := exc_one O L R₁ hI.jf
    exact settles_of_rch (rch_trans (rch_run 1 rfl) hrun) ⟨1, rfl⟩
  | cons y M =>
    refine Or.inr ⟨⟨sD, O :: L, y, M, R⟩, rch_run 1 rfl, ?_, ?_, ?_⟩
    · refine ⟨hI.jf, ?_, fun h => absurd h (by simp <;> decide), fun h => absurd h (by simp <;> decide), ?_⟩
      · intro _ hy
        rcases hI.bpar rfl with ⟨t, ht⟩ | ⟨j', hj'⟩
        · have hy' : y = I := (List.cons.inj ht).1
          exact absurd (hy.symm.trans hy') (by decide)
        · refine ⟨j' + 1, ?_⟩
          show (lead L).map (· + 1) = _
          rw [hj']
          rfl
      · intro j hj
        rw [W_right] at hj
        refine k_transfer (A := (y :: M).reverse) (B := I :: L) (B' := O :: L) hI.kc ?_ j hj
        intro hA n' hn'
        rcases hI.bpar rfl with ⟨t, ht⟩ | ⟨j', hj'⟩
        · exact absurd hA (lead_rev_ne ht)
        · rw [lead_O, hj'] at hn'
          have hn : 2 * j' + 1 + 1 = n' := Option.some.inj hn'
          exact ⟨0, rfl, by omega⟩
    · simp [St.W]
    · rw [phi_gen _ (y :: M).reverse L O (W_right ..),
        phi_gen ⟨sB, L, I, y :: M, R⟩ (y :: M).reverse L I rfl]
      simp only [List.length_reverse, List.length_cons, Nat.pow_succ, kap_B, kap_D, vI, vO]
      have := Nat.two_pow_pos M.length
      omega

theorem next_C0 (L M R : List (Fin 2)) (hI : Inv ⟨sC, L, O, M, R⟩) : Next ⟨sC, L, O, M, R⟩ := by
  cases L with
  | nil => exact Or.inl (closed_C _)
  | cons x L =>
    refine Or.inr ⟨⟨sC, L, x, O :: M, R⟩, rch_run 1 rfl, ?_, ?_, ?_⟩
    · refine ⟨hI.jf, fun h => absurd h (by simp <;> decide), fun h => absurd h (by simp <;> decide),
        fun h => absurd h (by simp <;> decide), ?_⟩
      intro j hj
      rw [W_left] at hj
      exact hI.kc j hj
    · simp [St.W]
    · rw [phi_gen _ M.reverse (x :: L) O (W_left ..),
        phi_gen ⟨sC, x :: L, O, M, R⟩ M.reverse (x :: L) O rfl]
      simp only [List.length_reverse, List.length_cons, Nat.pow_succ, kap_C, vO]
      have := Nat.two_pow_pos M.length
      omega

theorem next_C1 (L M R : List (Fin 2)) (hI : Inv ⟨sC, L, I, M, R⟩) : Next ⟨sC, L, I, M, R⟩ := by
  cases L with
  | nil => exact Or.inl ⟨2, rfl⟩
  | cons x L =>
    refine Or.inr ⟨⟨sA, L, x, I :: M, R⟩, rch_run 1 rfl, ?_, ?_, ?_⟩
    · refine ⟨hI.jf, fun h => absurd h (by simp <;> decide), fun h => absurd h (by simp <;> decide),
        fun _ => ⟨M ++ [R.headD O], rfl⟩, ?_⟩
      intro j hj
      rw [W_left] at hj
      exact hI.kc j hj
    · simp [St.W]
    · rw [phi_gen _ M.reverse (x :: L) I (W_left ..),
        phi_gen ⟨sC, x :: L, I, M, R⟩ M.reverse (x :: L) I rfl]
      simp only [List.length_reverse, List.length_cons, Nat.pow_succ, kap_A, kap_C, vI]
      have := Nat.two_pow_pos M.length
      omega

theorem next_D0 (L M R : List (Fin 2)) (hI : Inv ⟨sD, L, O, M, R⟩) : Next ⟨sD, L, O, M, R⟩ := by
  obtain ⟨j, hj⟩ := hI.dpar rfl rfl
  cases M with
  | nil =>
    obtain ⟨R', hR', hrun⟩ := inc R hI.jf O L
    refine Or.inr ⟨⟨sC, L, O, [], R'⟩, rch_trans (rch_run 1 (run_D0 L R)) hrun, ?_, rfl, ?_⟩
    · refine ⟨hR', fun h => absurd h (by simp <;> decide), fun h => absurd h (by simp <;> decide),
        fun h => absurd h (by simp <;> decide), ?_⟩
      intro j' hj'
      have h1 : lead (O :: L) = some (2 * j + 1) := by rw [lead_O, hj]; rfl
      have h2 : some (2 * j + 1) = some (2 * j') := h1.symm.trans hj'
      have h3 := Option.some.inj h2
      omega
    · unfold St.phi
      simp only [St.W, kap_C, kap_D, List.length_nil]
      omega
  | cons y M =>
    refine Or.inr ⟨⟨sB, O :: L, y, M, R⟩, rch_run 1 rfl, ?_, ?_, ?_⟩
    · refine ⟨hI.jf, fun h => absurd h (by simp <;> decide), fun _ => Or.inr ⟨j, ?_⟩,
        fun h => absurd h (by simp <;> decide), ?_⟩
      · show (lead L).map (· + 1) = _
        rw [hj]
        rfl
      · intro j' hj'
        rw [W_right] at hj'
        exact hI.kc j' hj'
    · simp [St.W]
    · rw [phi_gen _ (y :: M).reverse L O (W_right ..),
        phi_gen ⟨sD, L, O, y :: M, R⟩ (y :: M).reverse L O rfl]
      simp only [List.length_reverse, List.length_cons, Nat.pow_succ, kap_B, kap_D, vO]
      have := Nat.two_pow_pos M.length
      omega

theorem next_D1 (L M R : List (Fin 2)) (hI : Inv ⟨sD, L, I, M, R⟩) : Next ⟨sD, L, I, M, R⟩ := by
  cases M with
  | nil =>
    have hf : R.headD O = I := hI.kc 0 rfl
    obtain ⟨R₁, rfl⟩ := headD_I hf
    obtain ⟨R', hR', hrun⟩ := exc_one I L R₁ hI.jf
    refine Or.inr ⟨⟨sA, L, I, [], I :: O :: R'⟩, rch_trans (rch_run 1 rfl) hrun, ?_, rfl, ?_⟩
    · exact ⟨⟨rfl, hR'⟩, fun h => absurd h (by simp <;> decide), fun h => absurd h (by simp <;> decide),
        fun _ => ⟨[], rfl⟩, fun _ _ => rfl⟩
    · unfold St.phi
      simp only [St.W, kap_A, kap_D, List.length_nil]
      omega
  | cons y M =>
    refine Or.inr ⟨⟨sD, I :: L, y, M, R⟩, rch_run 1 rfl, ?_, ?_, ?_⟩
    · refine ⟨hI.jf, fun _ _ => ⟨0, rfl⟩, fun h => absurd h (by simp <;> decide),
        fun h => absurd h (by simp <;> decide), ?_⟩
      intro j' hj'
      rw [W_right] at hj'
      exact hI.kc j' hj'
    · simp [St.W]
    · rw [phi_gen _ (y :: M).reverse L I (W_right ..),
        phi_gen ⟨sD, L, I, y :: M, R⟩ (y :: M).reverse L I rfl]
      simp only [List.length_reverse, List.length_cons, Nat.pow_succ, kap_D, vI]
      have := Nat.two_pow_pos M.length
      omega

theorem next (s : St) (hI : Inv s) : Next s := by
  obtain ⟨q, L, h, M, R⟩ := s
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;> rcases sym_cases h with rfl | rfl
  · exact Or.inl ⟨1, rfl⟩
  · exact next_A1 L M R hI
  · exact next_B0 L M R hI
  · exact next_B1 L M R hI
  · exact next_C0 L M R hI
  · exact next_C1 L M R hI
  · exact next_D0 L M R hI
  · exact next_D1 L M R hI

/-- Every configuration of the invariant halts or enters the closed set: the potential is an
    integer bounded below, the length of `W` stays put, and `next` lowers the potential. -/
theorem settles_of_inv : ∀ (n : Nat) (s : St), Inv s →
    s.phi + 4 * ((2 ^ s.W.length : Nat) : Int) < n → Settles s.cfg
  | 0, s, _, hn => absurd hn (by have := phi_lb s; omega)
  | n + 1, s, hI, hn => by
    rcases next s hI with h | ⟨s', hr, hI', hl, hp⟩
    · exact h
    · refine settles_of_rch hr (settles_of_inv n s' hI' ?_)
      rw [hl]
      omega

theorem settles_inv (s : St) (hI : Inv s) : Settles s.cfg :=
  settles_of_inv (s.phi + 4 * ((2 ^ s.W.length : Nat) : Int) + 1).toNat s hI (by omega)

/-- The frontier: `B` on a blank with a 0 to its left and blanks to its right. -/
theorem frontier (w : List (Fin 2)) : Settles (.running sB ⟨O :: w, O, []⟩) :=
  settles_of_rch (rch_run 1 rfl)
    (settles_inv ⟨sC, w, O, [], [I]⟩
      ⟨trivial, fun h => absurd h (by simp <;> decide), fun h => absurd h (by simp <;> decide),
        fun h => absurd h (by simp <;> decide), fun _ _ => rfl⟩)


/-! ## The exempt classes -/

theorem machineExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true →
      q = sB ∧ s = O ∧ b.val = 0 ∧ (a.val = 0 ∨ a.val = 2) := by
  decide +kernel

theorem dL_I : ∀ (a : Fin 3), machineClosed.dL a.val 1 = 1 := by decide +kernel

/-- Left classes `0` and `2` are the half-tapes with a blank nearest the head. -/
theorem left_of_class (l : List (Fin 2))
    (h : machineClosed.classL l = 0 ∨ machineClosed.classL l = 2) :
    l = [] ∨ ∃ w, l = O :: w := by
  cases l with
  | nil => exact Or.inl rfl
  | cons x w =>
    rcases sym_cases x with rfl | rfl
    · exact Or.inr ⟨w, rfl⟩
    · obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
      have hl : machineClosed.classL w < 3 := machineClosed.classL_lt hL hdL w
      have h1 : machineClosed.classL (I :: w) = 1 := dL_I ⟨_, hl⟩
      rw [h1] at h
      rcases h with h | h <;> exact absurd h (by decide)

/-- Right class `0` is the blank half-tape. -/
theorem blank_of_classR : ∀ r : List (Fin 2), machineClosed.classR r = 0 → SameCells r []
  | [], _ => SameCells.refl _
  | x :: r, h => by
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR r < 2 := machineClosed.classR_lt hR hdR r
    have key : ∀ (b : Fin 2) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact SameCells.blank_cons (blank_of_classR r hb)

/-- Every configuration in a class of `machineExempt` halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 3 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 2 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hq, hs, hb, ha⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h
  subst hq
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have hr' : SameCells r [] := blank_of_classR r hb
    rcases left_of_class l ha with rfl | ⟨w, rfl⟩
    · exact settles_same (t' := ⟨[], O, []⟩) ⟨rfl, SameCells.refl _, hr'⟩
        (settles_of_rch (rch_run 1 rfl) (closed_C _))
    · exact settles_same (t' := ⟨O :: w, O, []⟩) ⟨rfl, SameCells.refl _, hr'⟩ (frontier w)

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---1LB_1LC0RD_0LC1LA_0RB1RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

/-- `machine` is the table of code 257,679,743, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 257679743 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 257679743) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Few.F9

#print axioms Decidability.M4N2.Few.F9.decided
