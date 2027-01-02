import Decidability.M4N2.Gliders.T19M7.Trits.M7Ternary

/-!
# A shared program model for T19 and M7

Start in exit(e). The same two instructions and the same ternary
interpreter work for both machines. In T19 coordinates the instructions
are 1 for turn and 0 for tick. The two boundary choices are the value
of jump at the empty string and the supply of additional program zeros.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Joint

open Utmost W Result Tiles.Golden Tiles.Golden.TriPos

inductive Tick (q : W → W) : Tri.Result → Tri.Result → Prop where
 | stay : Tick q hit hit
 | skip (x : W) : Tick q (nextW x) (nextW (q x))
 | work {x : W} {v : Tri.Result} : EvalT q x v → Tick q (exit x) (turn v)

inductive Program (q : W → W) : Tri.Result → Word → Prop where
 | done : Program q hit []
 | tick {a b : Tri.Result} {w : Word} : Tick q a b → Program q b w → Program q a (O :: w)
 | swap {a : Tri.Result} {w : Word} : Program q (turn a) w → Program q a (I :: w)

def Yes (q : W → W) (w : Word) := Program q (exit e) w

variable {q : W → W} {u v z : Tri.Result} {w : Word} {n k : Nat}

theorem tick_minus (p : Tick shift u v) : number v = G (number u) := by
  cases p with
  | stay => exact Rays.zero_G.symm
  | skip x => rw [number,number,shift_value,Rays.onward]
  | work h => rw [turn_num,number,G,H.num h]

theorem tick_total (u : Tri.Result) : ∃ v, Tick shift u v := by
  cases u with
  | hit => exact ⟨_,.stay⟩
  | nextW x => exact ⟨_,.skip x⟩
  | exit x => exact ⟨_,.work (correct x)⟩

theorem minus_zero (v : Tri.Result) : number v = 0 ↔ v = hit := by
  cases v with
  | hit => simp [number]
  | nextW x => simp [number]; have := Rays.flatHi (value x); omega
  | exit x => simp [number]; have := Rays.coreHi (value x); omega

theorem minus (v : Tri.Result) (w : Word) :
    Program shift v w ↔ read (number v) w = 0 := by
  constructor
  · intro p
    induction p with
    | done => rfl
    | tick h _ ih => rw [read,if_pos rfl,← tick_minus h]; exact ih
    | swap _ ih => rw [read,if_neg (by decide : I ≠ O),← turn_num]; exact ih
  · induction w generalizing v with
    | nil =>
      intro e
      rw [(minus_zero _).mp e]
      exact .done
    | cons i w ih =>
      intro e
      rcases bit i with rfl | rfl
      · obtain ⟨t,p⟩ := tick_total v
        rw [read,if_pos rfl,← tick_minus p] at e
        exact .tick p (ih t e)
      · rw [read,if_neg (by decide : I ≠ O),← turn_num] at e
        exact .swap (ih _ e)

theorem initial : number (exit e) = 4 := by
  change Tiles.Golden.A (Tiles.Golden.B 0) = 4
  rw [AB]; unfold Tiles.Golden.B; rw [A0]

theorem is_zero (w : Word) : Yes shift w ↔ read 4 w = 0 := by rw [Yes,minus,initial]

theorem blanks (n k : Nat) (x : Word) : read n (put O k x) = read (path n k) x := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [put,read,if_pos rfl,ih,path]

theorem pad (w : Word) (k : Nat) :
    Yes shift (w ++ put O k []) ↔ path (read 4 w) k = 0 := by
  rw [is_zero,read_append,blanks]; rfl

theorem t19 (w : Word) : Live.Success w ↔ ∃ k, Yes shift (w ++ put O k []) := by
  rw [success,Hits]
  exact exists_congr (fun k => (pad w k).symm)

theorem one_more (w : Word) :
    Live.Success w ∧ Live.Success (w ++ [I]) ↔ Yes shift w := by
  rw [success,success,read_append,is_zero]
  change Hits (read 4 w) ∧ Hits (phi (read 4 w)) ↔ _
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨v,p⟩ : ∃ v, number v = read 4 w := by
      rw [← initial]
      generalize exit e = t
      clear g h
      induction w generalizing t with
      | nil => exact ⟨t,rfl⟩
      | cons i w ih =>
        rcases bit i with rfl | rfl
        · obtain ⟨u,a⟩ := tick_total t
          rw [read,if_pos rfl,← tick_minus a]; exact ih u
        · rw [read,if_neg (by decide : I ≠ O),← turn_num]; exact ih _
    rw [← p] at h g ⊢
    cases v with
    | hit => rfl
    | nextW x => exact (Rays.no_flat _ g).elim
    | exit x =>
      rw [number,(Rays.sides _).2] at h
      exact (Rays.no_flat _ h).elim
  · intro h
    rw [h,phi_zero]; exact ⟨reached,reached⟩

theorem exact_prefix (w : Word) (k : Nat) :
    (∃ z, Space.probe w k = some z) ↔ Yes shift (w ++ put O k []) := by
  rw [← one_more,Fence.check0]
  simp [Space.probe,put,length_put]

theorem at_most (w : Word) (k : Nat) :
    (∃ y, J w (some y) ∧ y.length ≤ w.length+2+k) ↔ path (read 4 w) k = 0 :=
  (Space.limit _ _).symm.trans ((exact_prefix _ _).trans (pad w k))

theorem tick_plus (p : Tick push u v) : ∃ t, F (outN u) t ∧ liftZ t = outN v := by
  cases p with
  | stay => exact ⟨0,.zero,rfl⟩
  | skip x => exact ⟨_,F.simpleB' _,pushD x⟩
  | work h => exact ⟨_,to_num h,(swap_num _).symm⟩

theorem tick_back (p : F (outN v) k) : ∃ u, Tick push v u ∧ liftZ k = outN u := by
  cases v with
  | hit => rw [p.unique .zero]; exact ⟨_,.stay,rfl⟩
  | nextW x =>
    rw [p.unique (F.simpleB' (val x))]
    exact ⟨_,.skip x,pushD _⟩
  | exit x =>
    obtain ⟨u,h,rfl⟩ := call_iff.mp p
    exact ⟨_,.work h,(swap_num _).symm⟩

theorem plus_zero (v : Tri.Result) : outN v = 0 ↔ v = hit := by
  cases v with
  | hit => simp [outN]
  | nextW x => simp [outN]; have := ltB (val x); omega
  | exit x => simp [outN,TriPos.arg]; have := Rays.coreHi (val x); omega

theorem plus (v : Tri.Result) (w : Word) :
    Program push v w ↔ Exec (outN v) (Sister.flip w) := by
  constructor
  · intro p
    induction p with
    | done => exact .done
    | tick h _ ih =>
      obtain ⟨k,g,e⟩ := tick_plus h
      rw [← e] at ih
      exact .one g ih
    | swap _ ih => rw [swap_num] at ih; exact .zero ih
  · induction w generalizing v with
    | nil =>
      change Exec (outN v) [] → _
      generalize h : outN v = n
      intro p
      cases p
      rw [(plus_zero v).mp h]; exact .done
    | cons j w ih =>
      intro p
      rcases bit j with rfl | rfl
      · change Exec (outN v) (I :: Sister.flip w) at p
        generalize a : outN v = n at p
        cases p with
        | one g h =>
          subst n
          obtain ⟨u,g',e⟩ := tick_back g
          rw [e] at h
          exact .tick g' (ih _ h)
      · change Exec (outN v) (O :: Sister.flip w) at p
        generalize a : outN v = n at p
        cases p with
        | zero h => subst n; rw [← swap_num] at h; exact .swap (ih _ h)

theorem m7 (w : Word) : Yes push w ↔ Sister.Accepts w := by
  rw [Yes,plus,← Tiles.sister,← script]
  have h : outN (exit e) = 4 := initial
  have t : liftZ (liftZ 1) = 4 := by
    have d : liftZ 1 = 2 := by rw [liftZ_pos (by decide : 0 < 1),Z,phi_one]
    rw [d,liftZ_pos (by decide : 0 < 2),Z,phi_two]
  rw [h,← t]
  change _ ↔ Exec 1 (O :: O :: Sister.flip w)
  constructor
  · exact fun g => .zero (.zero g)
  · intro g; cases g with
    | zero g => cases g with
      | zero g => exact g

theorem physical (w : Word) :
    Yes push w ↔ HaltsFrom Sister.M 0 (Sister.input w) :=
  (m7 w).trans (Sister.physical w).symm

theorem decided7 {test : Word → Bool} (h : ∀ w, test w = true ↔ Yes push w) :
    MachineDecidedBy Sister.M
      (Sister.decideWith (show Sister.Oracle test from fun w => (h w).trans (m7 w))) :=
  Sister.decided _

theorem decided19 {test : Word → Bool}
    (h : ∀ w, test w = true ↔ ∃ k, Yes shift (w ++ put O k [])) :
    MachineDecidedBy Live.T19Machine
      (Live.decider (show Live.Checks test from fun w => (h w).trans (t19 w).symm)) :=
  Live.decided _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Joint
