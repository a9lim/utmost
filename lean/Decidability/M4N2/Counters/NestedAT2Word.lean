import Decidability.M4N2.Counters.NestedAT2

/-!
# AT2: the frontier map without fuel

The word map `fg` of `NestedAT2` carries fuel. Here it becomes two total functions, `F` and
`G` (`fg` with fuel one more than the length, which `fg_total` shows is enough), with the six
rules of the recursion as equations, so that identities about the map can be proved by
unfolding with the far part of the word kept abstract. Words are nearest cell first, as in
`NestedAT2`: the tape-order word `W 0` is `false :: w`.

Also here: the tails `T = 0 0 1 0 0` and `G_0 = 0 0 1^7 0 0` can be dropped from the near end
of a word without changing whether its orbit stops (`stops_tB`, `stops_g0`), and a concrete
evaluator `stopsB` for the orbit of one word.
-/

namespace Decidability.M4N2.Counters.NestedAT2

/-! ## Fuel -/

/-- More fuel changes nothing once the result is not `.fuel`. -/
theorem fg_succ : ∀ (n : Nat) (b : Bool) (w : List Bool), fg n b w ≠ .fuel →
    fg (n + 1) b w = fg n b w
  | 0, _, _, h => absurd rfl h
  | n + 1, true, false :: w, h => by
    have h' : fg n false w ≠ .fuel := fun e => h (by show (fg n false w).map _ = _; rw [e]; rfl)
    show (fg (n + 1) false w).map _ = (fg n false w).map _
    rw [fg_succ n false w h']
  | n + 1, true, true :: true :: w, h => by
    have h' : fg n false w ≠ .fuel := fun e => h (by show (fg n false w).map _ = _; rw [e]; rfl)
    show (fg (n + 1) false w).map _ = (fg n false w).map _
    rw [fg_succ n false w h']
  | n + 1, true, true :: false :: false :: w, h => by
    have e : ∀ k, fg (k + 1) true (true :: false :: false :: w) =
        (match fg k true w with
         | .word c => (fg k true c).map (true :: ·)
         | .stop => .stop
         | .fuel => .fuel) := fun _ => rfl
    rw [e (n + 1), e n]
    rw [e n] at h
    cases h1 : fg n true w with
    | word c =>
      rw [h1] at h
      have h2 : fg n true c ≠ .fuel := fun e2 => h (by simp only [e2]; rfl)
      rw [fg_succ n true w (by rw [h1]; simp), h1]
      simp only
      rw [fg_succ n true c h2]
    | stop =>
      rw [fg_succ n true w (by rw [h1]; simp), h1]
    | fuel => rw [h1] at h; exact absurd rfl h
  | n + 1, true, true :: false :: true :: w, _ => rfl
  | n + 1, false, false :: w, h => by
    have h' : fg n false w ≠ .fuel := fun e => h (by show (fg n false w).map _ = _; rw [e]; rfl)
    show (fg (n + 1) false w).map _ = (fg n false w).map _
    rw [fg_succ n false w h']
  | n + 1, false, true :: true :: w, _ => rfl
  | n + 1, false, true :: false :: false :: w, h => by
    have h' : fg n true w ≠ .fuel := fun e => h (by show (fg n true w).map _ = _; rw [e]; rfl)
    show (fg (n + 1) true w).map _ = (fg n true w).map _
    rw [fg_succ n true w h']
  | n + 1, false, true :: false :: true :: w, _ => rfl
  | n + 1, true, [], _ => rfl
  | n + 1, false, [], _ => rfl
  | n + 1, true, [true], _ => rfl
  | n + 1, false, [true], _ => rfl
  | n + 1, true, [true, false], _ => rfl
  | n + 1, false, [true, false], _ => rfl

theorem fg_add (n k : Nat) (b : Bool) (w : List Bool) (h : fg n b w ≠ .fuel) :
    fg (n + k) b w = fg n b w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, fg_succ _ _ _ (by rw [ih]; exact h), ih]

/-! ## The total maps -/

/-- The frontier map: the next frontier word, or `.stop`. -/
def F (w : List Bool) : Res := fg (w.length + 1) true w

/-- The arrival map on `W 0`. -/
def G (w : List Bool) : Res := fg (w.length + 1) false w

theorem fg_ne_fuel (b : Bool) (w : List Bool) : fg (w.length + 1) b w ≠ .fuel :=
  fg_total _ b w (Nat.lt_succ_self _)

theorem F_ne_fuel (w : List Bool) : F w ≠ .fuel := fg_ne_fuel true w
theorem G_ne_fuel (w : List Bool) : G w ≠ .fuel := fg_ne_fuel false w

/-- Enough fuel gives the total map. -/
theorem fg_big {n : Nat} (b : Bool) (w : List Bool) (h : w.length + 1 ≤ n) :
    fg n b w = fg (w.length + 1) b w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact fg_add _ k b w (fg_ne_fuel b w)

/-- Any fuel that gives an answer gives the total map's answer. -/
theorem fg_eq_total {n : Nat} {b : Bool} {w : List Bool} {r : Res} (h : fg n b w = r)
    (hr : r ≠ .fuel) : fg (w.length + 1) b w = r := by
  rcases Nat.le_total n (w.length + 1) with hn | hn
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk, fg_add n k b w (by rw [h]; exact hr), h]
  · rw [← fg_big b w hn, h]

theorem F_of_fg {n : Nat} {w : List Bool} {r : Res} (h : fg n true w = r) (hr : r ≠ .fuel) :
    F w = r := fg_eq_total h hr

theorem G_of_fg {n : Nat} {w : List Bool} {r : Res} (h : fg n false w = r) (hr : r ≠ .fuel) :
    G w = r := fg_eq_total h hr

/-! ### `Res` as a monad -/

/-- Continue with a word, pass `.stop` and `.fuel` on. -/
def Res.bind : Res → (List Bool → Res) → Res
  | .word c, f => f c
  | .stop, _ => .stop
  | .fuel, _ => .fuel

@[simp] theorem Res.map_word (f : List Bool → List Bool) (c : List Bool) :
    (Res.word c).map f = .word (f c) := rfl
@[simp] theorem Res.map_stop (f : List Bool → List Bool) : Res.stop.map f = .stop := rfl
@[simp] theorem Res.bind_word (c : List Bool) (f : List Bool → Res) : (Res.word c).bind f = f c := rfl
@[simp] theorem Res.bind_stop (f : List Bool → Res) : Res.stop.bind f = .stop := rfl

@[simp] theorem Res.map_map (f g : List Bool → List Bool) (r : Res) :
    (r.map f).map g = r.map (fun c => g (f c)) := by cases r <;> rfl

@[simp] theorem Res.bind_map (r : Res) (f : List Bool → List Bool) (k : List Bool → Res) :
    (r.map f).bind k = r.bind (fun c => k (f c)) := by cases r <;> rfl

@[simp] theorem Res.map_bind (r : Res) (k : List Bool → Res) (f : List Bool → List Bool) :
    (r.bind k).map f = r.bind (fun c => (k c).map f) := by cases r <;> rfl

@[simp] theorem Res.bind_bind (r : Res) (k₁ k₂ : List Bool → Res) :
    (r.bind k₁).bind k₂ = r.bind (fun c => (k₁ c).bind k₂) := by cases r <;> rfl

@[simp] theorem Res.bind_word_eq_map (r : Res) (f : List Bool → List Bool) :
    r.bind (fun c => .word (f c)) = r.map f := by cases r <;> rfl

theorem Res.bind_congr {r : Res} {k₁ k₂ : List Bool → Res} (h : ∀ c, r = .word c → k₁ c = k₂ c) :
    r.bind k₁ = r.bind k₂ := by
  cases r with
  | word c => exact h c rfl
  | stop => rfl
  | fuel => rfl

/-! ### The rules -/

theorem F_nil : F [] = .stop := rfl
theorem F_one : F [true] = .stop := rfl
theorem F_onezero : F [true, false] = .stop := rfl
theorem G_nil : G [] = .stop := rfl
theorem G_one : G [true] = .stop := rfl
theorem G_onezero : G [true, false] = .stop := rfl

@[simp] theorem F_zero (w : List Bool) : F (false :: w) = (G w).map (fun c => false :: false :: c) :=
  rfl

@[simp] theorem F_oneone (w : List Bool) :
    F (true :: true :: w) = (G w).map (fun c => true :: false :: false :: c) := by
  show (fg (w.length + 2) false w).map _ = _
  rw [fg_big false w (by omega)]
  rfl

@[simp] theorem F_onezeroone (w : List Bool) : F (true :: false :: true :: w) = .stop := rfl

@[simp] theorem F_onezerozero (y : List Bool) :
    F (true :: false :: false :: y) = (F y).bind (fun c => (F c).map (true :: ·)) := by
  show (match fg (y.length + 3) true y with
    | .word c => (fg (y.length + 3) true c).map (true :: ·)
    | .stop => .stop
    | .fuel => .fuel) = _
  rw [fg_big true y (by omega)]
  show (match F y with
    | .word c => (fg (y.length + 3) true c).map (true :: ·)
    | .stop => .stop
    | .fuel => .fuel) = _
  cases h : F y with
  | word c =>
    have hl := fg_len _ true y c h
    simp only [gain] at hl
    show (fg (y.length + 3) true c).map _ = (fg (c.length + 1) true c).map _
    rw [hl]
  | stop => rfl
  | fuel => exact absurd h (F_ne_fuel y)

@[simp] theorem G_zero (w : List Bool) : G (false :: w) = (G w).map (true :: ·) := rfl

@[simp] theorem G_oneone (w : List Bool) :
    G (true :: true :: w) = .word (false :: false :: false :: w) := rfl

@[simp] theorem G_onezeroone (w : List Bool) : G (true :: false :: true :: w) = .stop := rfl

@[simp] theorem G_onezerozero (y : List Bool) :
    G (true :: false :: false :: y) = (F y).map (fun c => false :: false :: c) := by
  show (fg (y.length + 3) true y).map _ = _
  rw [fg_big true y (by omega)]
  rfl

theorem F_len {w c : List Bool} (h : F w = .word c) : c.length = w.length + 2 := fg_len _ true w c h
theorem G_len {w c : List Bool} (h : G w = .word c) : c.length = w.length + 1 := fg_len _ false w c h

/-! ## Stopping orbits -/

theorem stops_of_F_stop {w : List Bool} (h : F w = .stop) : Stops w := Stops.halt h

theorem stops_of_F_word {w c : List Bool} (h : F w = .word c) (hc : Stops c) : Stops w :=
  Stops.next h hc

theorem stops_of_pf {w : List Bool} (h : pf w = true) : Stops w := by
  obtain ⟨n, c, hn, hc⟩ := pf_step w h
  exact Stops.cycle hn hc

/-- The orbit stops if the next word does (or there is none). -/
def StopsR : Res → Prop
  | .word c => Stops c
  | .stop => True
  | .fuel => False

theorem stops_of_F {w : List Bool} (h : StopsR (F w)) : Stops w := by
  cases hF : F w with
  | word c => rw [hF] at h; exact stops_of_F_word hF h
  | stop => exact stops_of_F_stop hF
  | fuel => exact absurd hF (F_ne_fuel w)

/-- A `T = 0 0 1 0 0` at the near end does not change whether the orbit stops. -/
theorem stops_tB {v : List Bool} (h : Stops v) : Stops (tB ++ v) := by
  induction h with
  | halt hn =>
    exact Stops.halt (n := _ + 3) (by rw [fg_tB, hn]; rfl)
  | cycle hn hc =>
    exact Stops.cycle (n := _ + 3) (by rw [fg_tB, hn]; rfl) (pf_block mem_blocks.1 hc)
  | next hn _ ih =>
    exact Stops.next (n := _ + 3) (by rw [fg_tB, hn]; rfl) ih

/-- The clock of a `G_0` tail: from `g_0 ++ v`, six visits reach `T T g_0 ++ F(v)`. -/
theorem g0_clock (v : List Bool) (n : Nat) {r : Res} (hr : fg n true v = r)
    (hS : StopsR (r.map (fun c => tB ++ (tB ++ (g0 ++ c))))) : Stops (g0 ++ v) := by
  have s1 : fg 3 true (g0 ++ v) = .word (tB ++ (g1 ++ v)) := fg_g0 v
  have s2 : fg 5 true (tB ++ (g1 ++ v)) = .word (tB ++ (g2 ++ v)) := by
    rw [fg_tB 2, fg_g1]; rfl
  have s3 : fg 9 true (tB ++ (g2 ++ v)) = .word (tB ++ (g3 ++ v)) := by
    rw [fg_tB 6, fg_g2]; rfl
  have s4 : fg 6 true (tB ++ (g3 ++ v)) = .word (tB ++ (tB ++ (g4 ++ v))) := by
    rw [fg_tB 3, fg_g3]; rfl
  have s5 : fg 8 true (tB ++ (tB ++ (g4 ++ v))) = .word (tB ++ (tB ++ (g5 ++ v))) := by
    rw [fg_tB 5, fg_tB 2, fg_g4]; rfl
  have s6 : fg (n + 15) true (tB ++ (tB ++ (g5 ++ v))) =
      r.map (fun c => tB ++ (tB ++ (g0 ++ c))) := by
    rw [show n + 15 = (n + 9 + 3) + 3 from rfl, fg_tB, fg_tB, fg_g5, hr]
    cases r <;> rfl
  refine Stops.next s1 (Stops.next s2 (Stops.next s3 (Stops.next s4 (Stops.next s5 ?_))))
  cases r with
  | word c => exact Stops.next s6 hS
  | stop => exact Stops.halt s6
  | fuel => exact hS.elim

/-- A `G_0 = 0 0 1^7 0 0` at the near end does not change whether the orbit stops. -/
theorem stops_g0 {v : List Bool} (h : Stops v) : Stops (g0 ++ v) := by
  induction h with
  | halt hn => exact g0_clock _ _ hn trivial
  | cycle hn hc =>
    exact g0_clock _ _ hn (stops_of_pf (pf_block mem_blocks.1 (pf_block mem_blocks.1
      (pf_block mem_blocks.2.1 hc))))
  | next hn _ ih => exact g0_clock _ _ hn (stops_tB (stops_tB ih))

theorem stopsR_tB {r : Res} (h : StopsR r) : StopsR (r.map (tB ++ ·)) := by
  cases r with
  | word c => exact stops_tB h
  | stop => trivial
  | fuel => exact h

theorem stopsR_g0 {r : Res} (h : StopsR r) : StopsR (r.map (g0 ++ ·)) := by
  cases r with
  | word c => exact stops_g0 h
  | stop => trivial
  | fuel => exact h

/-! ## The orbit of one word, evaluated -/

/-- Follow the orbit of `w` for at most `k` visits: `true` if it stops on the way. -/
def stopsB : Nat → List Bool → Bool
  | 0, _ => false
  | k + 1, w =>
    match F w with
    | .word c => pf c || stopsB k c
    | .stop => true
    | .fuel => false

theorem stops_of_stopsB : ∀ (k : Nat) (w : List Bool), stopsB k w = true → Stops w
  | 0, _, h => by simp [stopsB] at h
  | k + 1, w, h => by
    unfold stopsB at h
    cases hF : F w with
    | word c =>
      rw [hF] at h
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact stops_of_F_word hF (stops_of_pf h)
      · exact stops_of_F_word hF (stops_of_stopsB k c h)
    | stop => exact stops_of_F_stop hF
    | fuel => rw [hF] at h; simp at h

end Decidability.M4N2.Counters.NestedAT2
