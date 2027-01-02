import Decidability.M4N2.Gliders.T19M7.Trits.TriJoint

/-!
# Exact propagation of an arbitrary suffix

If the T19 call returns data, the same computation takes place with
any appended suffix and either endpoint convention. The action on
the suffix is a power of q determined by weighted lengths alone.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Suffix

open W Result Joint

def cat : W → W → W
 | e, x => x
 | o w, x => o (cat w x)
 | i w, x => i (cat w x)
 | t w, x => t (cat w x)

def asc (b : W) : Nat → W → W
 | 0, x => x
 | k+1, x => jump b (asc b k x)

def score : Result → Nat
 | hit => 0
 | nextW u => width u
 | exit u => width u + 1

def add : Result → W → Result
 | hit, _ => hit
 | nextW u, x => nextW (cat u x)
 | exit u, x => exit (cat u x)

variable {a b w x y u z : W} {v r s : Result} {n k m : Nat}

theorem cat_e (w : W) : cat w e = w := by induction w <;> simp_all only [cat]

theorem assoc (w x y : W) : cat (cat w x) y = cat w (cat x y) := by
  induction w <;> simp_all only [cat]

theorem width_cat (w x : W) : width (cat w x) = width w + width x := by
  induction w <;> simp only [cat,width] at * <;> omega

theorem asc_add (b : W) (n k : Nat) (x : W) : asc b (n+k) x = asc b k (asc b n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,asc,ih,asc]

theorem asc_empty (k : Nat) : asc e k e = e := by
  induction k with
  | zero => rfl
  | succ k ih => rw [asc, ih]; rfl

theorem carry (w : W) : ∃ k, width w+1 = width (shift w)+k ∧
    ∀ b x, jump b (cat w x) = cat (shift w) (asc b k x) := by
  induction w with
  | e => exact ⟨1,rfl,fun _ _ => rfl⟩
  | i x | t x => exact ⟨0,rfl,fun _ _ => rfl⟩
  | o w ih =>
    obtain ⟨k,d,g⟩ := ih
    refine ⟨k,?_,fun b x => ?_⟩
    · change width w+2+1 = width (shift w)+2+k
      omega
    · exact congrArg i (g b x)

theorem turn_add (v : Result) (x : W) : turn (add v x) = add (turn v) x := by cases v <;> rfl

def Ext (w : W) (v : Result) := v ≠ hit → ∃ k, width w + 1 = score v + k ∧
    ∀ b x, EvalT (jump b) (cat w x) (add v (asc b k x))

theorem extend (h : H w v) : Ext w v := by
  induction h with
  | endWord | zeroEnd | oneEnd => exact fun g => (g rfl).elim
  | marker x =>
    obtain ⟨k,m,g⟩ := carry x
    refine fun _ => ⟨k,?_,fun b y => ?_⟩
    · simp only [width,score]; omega
    · simp only [add,cat,← g]
      exact .marker _
  | @zeroMore x u _ ih =>
    obtain ⟨k,m,p⟩ := ih (by simp)
    obtain ⟨a,c,g⟩ := carry u
    obtain ⟨d,f,j⟩ := carry (shift u)
    refine fun _ => ⟨k+a+d,?_,fun b y => ?_⟩
    · simp only [width,score] at m ⊢; omega
    · have h := EvalT.zeroMore (p b y)
      simp only [g,j] at h
      rw [asc_add,asc_add]
      exact h
  | @zeroExit x u v _ _ ih ih' =>
    intro h
    obtain ⟨k,m,p⟩ := ih (by simp)
    obtain ⟨a,c,g⟩ := ih' h
    refine ⟨k+a,?_,fun b y => ?_⟩
    · simp only [width,score] at m c ⊢; omega
    · rw [asc_add]
      exact .zeroExit (p b y) (g b _)
  | @oneMore x u v _ _ ih ih' =>
    intro h
    obtain ⟨k,m,p⟩ := ih (by simp)
    obtain ⟨a,c,g⟩ := ih' (by intro eq; subst v; exact h rfl)
    refine ⟨k+a,?_,fun b y => ?_⟩
    · cases v <;> simp only [width,score,turn,ne_eq] at m c h ⊢ <;> first | contradiction | omega
    · rw [asc_add,← turn_add]
      exact .oneMore (p b y) (g b _)
  | @oneExit x u _ ih =>
    obtain ⟨k,m,p⟩ := ih (by simp)
    obtain ⟨a,c,g⟩ := carry u
    refine fun _ => ⟨k+a,?_,fun b y => ?_⟩
    · simp only [width,score] at m ⊢; omega
    · have h := EvalT.oneExit (p b y)
      simp only [g] at h
      rw [asc_add]
      exact h

inductive Reach (b : W) : W → Nat → Prop where
 | final {w : W} : EvalT (jump b) w hit → Reach b w 1
 | more {w u : W} {n : Nat} :
    EvalT (jump b) w (nextW u) → Reach b u n → Reach b w (n+1)

theorem Reach.pos (p : Reach b w n) : 0 < n := by cases p <;> omega

theorem Reach.det (p : Reach b w n) (r : Reach b w k) : n = k := by
  induction p generalizing k with
  | final h =>
    cases r with
    | final => rfl
    | more t => cases h.unique t
  | more h _ ih =>
    cases r with
    | final t => cases h.unique t
    | more t g => cases h.unique t; rw [ih g]

theorem accept_iff (w : W) : Accept w ↔ ∃ k, Reach e w k := by
  constructor
  · intro p
    induction p with
    | done h => exact ⟨_,.final h⟩
    | step h _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.more h p⟩
  · rintro ⟨_,p⟩
    induction p with
    | final h => exact .done h
    | more h _ ih => exact .step h ih

theorem prefix_le (p : Reach b (cat w x) n) : ∃ k, k ≤ n ∧ Reach e w k := by
  generalize e' : cat w x = y at p
  induction p generalizing w x with
  | final p =>
    subst_vars
    obtain ⟨v,g⟩ := solve w
    cases v with
    | hit => exact ⟨1,Nat.le_refl _,.final g⟩
    | nextW u | exit u =>
      obtain ⟨_,_,a⟩ := extend g (by simp)
      cases p.unique (a b x)
  | @more y u n p q ih =>
    subst_vars
    obtain ⟨v,g⟩ := solve w
    cases v with
    | hit => exact ⟨1,by omega,.final g⟩
    | exit u =>
      obtain ⟨_,_,a⟩ := extend g (by simp)
      cases p.unique (a b x)
    | nextW z =>
      obtain ⟨j,_,a⟩ := extend g (by simp)
      have e : cat z (asc b j x) = u := Result.nextW.inj ((a b x).unique p)
      obtain ⟨k,d,l⟩ := ih e
      exact ⟨k+1,by omega,.more g l⟩

theorem prefix_closed (h : Accept (cat w x)) : Accept w := by
  obtain ⟨_,p⟩ := (accept_iff _).mp h
  obtain ⟨_,_,r⟩ := prefix_le p
  exact (accept_iff _).mpr ⟨_,r⟩

inductive Chain : W → W → Nat → Prop where
 | refl (w : W) : Chain w w 0
 | step {w u x : W} {k : Nat} : H w (nextW u) → Chain u x k → Chain w x (k+1)

theorem Chain.tail (p : Chain w u n) (h : Reach e w k) : ∃ j, k = j+n ∧ Reach e u j := by
  induction p generalizing k with
  | refl => exact ⟨_,rfl,h⟩
  | step t _ ih =>
    cases h with
    | final g => cases t.unique g
    | more g f =>
      cases t.unique g
      obtain ⟨j,e,r⟩ := ih f
      exact ⟨j,by omega,r⟩

theorem no_extension (p : Chain w (cat w x) n) (d : 0 < n) :
    ¬ Accept w := by
  intro h
  obtain ⟨k,c⟩ := (accept_iff _).mp h
  obtain ⟨j,e,g⟩ := p.tail c
  obtain ⟨i,l,a⟩ := prefix_le g
  have := a.det c
  omega

inductive Run (q : W → W) : Result → Word → Result → Prop where
 | nil (v : Result) : Run q v [] v
 | zero {v u t : Result} {w : Word} : Tick q v u → Run q u w t → Run q v (O :: w) t
 | one {v r : Result} {w : Word} : Run q (turn v) w r → Run q v (I :: w) r

variable {q : W → W} {p : Word}

theorem run_total (v : Result) (w : Word) : ∃ t, Run shift v w t := by
  induction w generalizing v with
  | nil => exact ⟨_,.nil v⟩
  | cons j w ih =>
    rcases bit j with rfl|rfl
    · obtain ⟨r,h⟩ := tick_total v
      obtain ⟨t,p⟩ := ih r
      exact ⟨_,.zero h p⟩
    · obtain ⟨t,p⟩ := ih (turn v)
      exact ⟨_,.one p⟩

theorem tick_det (g : Tick q v r) (h : Tick q v s) : r = s := by
  cases g with
  | stay | skip => cases h; rfl
  | work t =>
    cases h with
    | work p => exact congrArg turn (t.unique p)

theorem Run.det (g : Run q v p r) (h : Run q v p s) : r = s := by
  induction g with
  | nil => cases h; rfl
  | zero t _ ih =>
    cases h with
    | zero t' h => cases tick_det t t'; exact ih h
  | one _ ih =>
    cases h with
    | one h => exact ih h

theorem Run.hit_iff (g : Run q v p r) : Program q v p ↔ r = hit := by
  induction g with
  | nil v =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .done
  | zero t _ ih =>
    constructor
    · intro h
      cases h with
      | tick t' h => cases tick_det t t'; exact ih.mp h
    · intro h; exact .tick t (ih.mpr h)
  | one _ ih =>
    constructor
    · intro h
      cases h with
      | swap h => exact ih.mp h
    · exact fun h => .swap (ih.mpr h)

theorem Run.start (g : Run q v p r) (d : r ≠ hit) : v ≠ hit := by
  induction g with
  | nil => exact d
  | zero t _ ih => rintro rfl; cases t; exact ih d rfl
  | one _ ih => rintro rfl; exact ih d rfl

theorem tick_extend (g : Tick shift v r) (h : r ≠ hit) :
    ∃ k, score v + 1 = score r + k ∧
    ∀ b x, Tick (jump b) (add v x) (add r (asc b k x)) := by
  cases g with
  | stay => exact (h rfl).elim
  | skip w =>
    obtain ⟨k,d,a⟩ := carry w
    refine ⟨k,d,fun b x => ?_⟩
    simp only [add,← a]
    exact .skip _
  | @work x t g =>
    obtain ⟨k,d,a⟩ := extend g (by rintro rfl; exact h rfl)
    refine ⟨k,?_,fun b y => ?_⟩
    · cases t <;> simp only [turn,score,width] at d h ⊢ <;> first | contradiction | omega
    · rw [← turn_add]; exact .work (a b y)

theorem run_extend (g : Run shift v p r) (h : r ≠ hit) :
    ∃ k, score v + p.length = score r + k ∧
    ∀ b x, Run (jump b) (add v x) p (add r (asc b k x)) := by
  induction g with
  | nil => exact ⟨0,rfl,fun _ _ => .nil _⟩
  | zero t u ih =>
    obtain ⟨k,d,a⟩ := tick_extend t (u.start h)
    obtain ⟨j,f,c⟩ := ih h
    refine ⟨k+j,?_,fun b x => ?_⟩
    · simp only [List.length_cons]; omega
    · rw [asc_add]; exact .zero (a b x) (c b _)
  | @one v r w u ih =>
    obtain ⟨k,d,a⟩ := ih h
    have e := u.start h
    refine ⟨k,?_,fun b x => ?_⟩
    · cases v <;> simp only [List.length_cons,score,turn,width] at d e ⊢ <;> first | contradiction | omega
    · apply Run.one
      rw [turn_add]
      exact a b x

theorem run_pair (g : Run shift (exit e) p r) (d : r ≠ hit) (b : W) :
    Run (jump b) (exit e) p (add r (asc b (p.length+1-score r) e)) := by
  obtain ⟨k,c,a⟩ := run_extend g d
  change 1 + p.length = score r + k at c
  rw [show p.length+1-score r = k by omega]
  exact a b e

theorem finite_imp {b : W} (h : Yes (jump b) p) : Yes shift p := by
  obtain ⟨v,g⟩ := run_total (exit e) p
  apply g.hit_iff.mpr
  cases v with
  | hit => rfl
  | nextW _ | exit _ =>
    have := (run_pair g (by simp) b).hit_iff.mp h
    cases this

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Suffix
