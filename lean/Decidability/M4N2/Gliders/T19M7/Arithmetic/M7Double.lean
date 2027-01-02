import Decidability.M4N2.Gliders.T19M7.Arithmetic.T19DoubleLoop
import Decidability.M4N2.Gliders.T19M7.Shared.T19Sister

/-!
# M7 as an orbit of a total arithmetic recursion

In physical tape coordinates, take the unsigned binary value starting
with the low bit. Each restart replaces the integer by B of it.
The inner return doubles the same number. Zero means no return.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Double.Seven

open Utmost
open Decidability.M4N2.CDScan (Act Op ones)
variable {n m k i j : Nat} {w x y z u v : Word}

def B (n : Nat) : Nat :=
  if n = 0 then 0 else
  if n%2 = 1 then 2*B (n/2) else
  if evenTwos n then
    let x := B (n/4)
    if x < n then 2*B x else 0
  else 2*n-1
termination_by n
decreasing_by all_goals omega

@[simp] theorem zero : B 0 = 0 := by rw [B,if_pos rfl]

theorem odd (n) : B (2*n+1) = 2*B n := by
  rw [B,if_neg (by omega),if_pos (by omega),show (2*n+1)/2=n by omega]

theorem base (e : E n) : B (2*n) = 4*n-1 := by
  have p := e.pos
  rw [B,if_neg (by omega),if_neg (by omega),etDouble p,et e,if_neg (by decide)]
  omega

theorem bound (p : n > 0) : B n < 2*n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases E.full p with e | ⟨i,rfl,e⟩
    · rcases e.split with ⟨i,rfl⟩ | ⟨i,rfl,d⟩
      · rw [odd]
        cases i with
        | zero => rw [zero]; omega
        | succ i => have := ih (i+1) (by omega) (by omega); omega
      · rw [B,if_neg (by omega),if_neg (by omega),if_pos (et e),show 4*i/4 = i by omega]
        have := ih i (by omega) d.pos
        dsimp only
        rw [if_pos (by omega)]
        by_cases f : B i = 0
        · rw [f,zero]; omega
        · have := ih (B i) (by omega) (by omega); omega
    · rw [base e]; omega

theorem nested (e : E n) : B (4*n) = 2*B (B n) := by
  have := e.pos
  have h := bound e.pos
  rw [B,if_neg (by omega),if_neg (by omega),if_pos (et e.four),show 4*n/4=n by omega]
  dsimp only
  rw [if_pos (by omega)]

def value : Word → Nat
 | [] => 0
 | a :: x => if a = I then 2*value x+1 else 2*value x

@[simp] theorem lowI (x) : value (I :: x) = 2*value x+1 := by simp [value]
@[simp] theorem lowO (x) : value (O :: x) = 2*value x := by simp [value,I,O]
@[simp] theorem lowNil : value [] = 0 := rfl

theorem lowPair (x) : value (CDScan.P x) = 4*value x := by
  change value (O :: O :: x) = _
  rw [lowO,lowO]; omega

theorem high (x : Word) (k) : E (value (CDScan.zeros (2*k) (I :: x))) := by
  induction k with
  | zero => change E (value (I :: x)); rw [lowI]; exact .odd _
  | succ k ih =>
    rw [Nat.mul_succ]
    change E (value (CDScan.P _))
    rw [lowPair]
    exact .four ih

theorem carry (x : Word) (j) :
    value (ones (j+2) (O :: x)) + 1 = 4*value (CDScan.zeros j (I :: x)) := by
  induction j with
  | zero =>
    change value (I :: I :: O :: x) + 1 = 4*value (I :: x)
    rw [lowI,lowI,lowO,lowI]; omega
  | succ j ih =>
    change value (I :: ones (j+2) (O :: x))+1 = 4*value (O :: CDScan.zeros j (I :: x))
    rw [lowI,lowO]; omega

def Spec : Op → Word → Word → Prop
 | .wall, x, y => E (value x) ∧ B (value x) > 0 ∧ value y = B (value x)
 | .inner, x, y => B (value x) > 0 ∧ value y = 2*B (value x)

theorem read {o} (a : Act .turn o x y) : Spec o x y := by
  induction a with
  | odd k x =>
    change B (value (O :: CDScan.zeros (2*k) (I :: x))) > 0 ∧
      value (O :: ones (2*k+2) (O :: x)) =
        2*B (value (O :: CDScan.zeros (2*k) (I :: x)))
    rw [lowO,base (high x k),lowO]
    have := carry x (2*k)
    have := (high x k).pos
    constructor <;> omega
  | even p ih =>
    exact ⟨ih.2.1,by rw [lowO,ih.2.2]⟩
  | one p ih =>
    rw [Spec,lowI,odd]
    exact ⟨.odd _,Nat.mul_pos (by decide) ih.1,ih.2⟩
  | pair h a p q =>
    rw [Spec,lowPair,nested p.1,← p.2.2]
    exact ⟨.four p.1,Nat.mul_pos (by decide) q.1,q.2⟩

theorem clearBit (h : value x = 2*n) (p : n > 0) : ∃ t, x = O :: t ∧ value t = n := by
  cases x with
  | nil => rw [lowNil] at h; exfalso; omega
  | cons a t =>
    rcases bit a with rfl | rfl
    · rw [lowO] at h; exact ⟨_,rfl,by omega⟩
    · rw [lowI] at h; exfalso; omega

theorem setBit (h : value x = 2*n+1) : ∃ t, x = I :: t ∧ value t = n := by
  cases x with
  | nil => rw [lowNil] at h; exfalso; omega
  | cons a t =>
    rcases bit a with rfl | rfl
    · rw [lowO] at h; exfalso; omega
    · rw [lowI] at h; exact ⟨_,rfl,by omega⟩

theorem lowPairOf (h : value x = 4*n) (p : n > 0) :
    ∃ t, x = CDScan.P t ∧ value t = n := by
  obtain ⟨x,rfl,g⟩ := clearBit (n := 2*n) (x := x) (by omega) (by omega)
  obtain ⟨v,rfl,d⟩ := clearBit g p
  exact ⟨_,rfl,d⟩

theorem highOf (h : value x = n) (d : E n) :
    ∃ j w, x = CDScan.zeros (2*j) (I :: w) := by
  induction d generalizing x with
  | odd i =>
    obtain ⟨w,rfl,_⟩ := setBit h
    exact ⟨0,w,rfl⟩
  | four d ih =>
    obtain ⟨u,rfl,t⟩ := lowPairOf h d.pos
    obtain ⟨j,w,rfl⟩ := ih t
    exact ⟨j+1,w,by rw [Nat.mul_succ]; rfl⟩

theorem realize (p : B (value x) > 0) :
    (∃ y, Sister.inner x y) ∧ (E (value x) → ∃ y, Sister.outer x y) := by
  generalize e : value x = n at p
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    have h : n > 0 := by
      by_cases r : n = 0
      · rw [r,zero] at p; contradiction
      · omega
    rcases E.full h with d | ⟨m,rfl,d⟩
    · suffices ∃ y, Sister.outer x y by
        obtain ⟨y,a⟩ := this
        exact ⟨⟨_,.even a⟩,fun _ => ⟨y,a⟩⟩
      rcases d.split with ⟨i,rfl⟩ | ⟨i,rfl,g⟩
      · rw [odd] at p
        obtain ⟨v,rfl,t⟩ := setBit e
        obtain ⟨w,r⟩ := (ih i (by omega) t (by omega)).1
        exact ⟨_,.one r⟩
      · rw [nested g] at p
        have a : 0 < B i := by
          by_cases f : B i = 0
          · rw [f,zero] at p; omega
          · omega
        obtain ⟨v,rfl,t⟩ := lowPairOf e g.pos
        obtain ⟨w,r⟩ := (ih i (by omega) t a).2 g
        have u := (read r).2.2
        rw [t] at u
        have := bound g.pos
        obtain ⟨z,f⟩ := (ih (B i) (by omega) u (by omega)).1
        exact ⟨_,.pair r f⟩
    · obtain ⟨v,rfl,t⟩ := clearBit e d.pos
      obtain ⟨i,w,rfl⟩ := highOf t d
      exact ⟨⟨_,.odd i w⟩,fun h => (d.noDouble h).elim⟩

def mask (w : Word) := value (Sister.flip w)
def start (w : Word) := 2*mask w

theorem frame (w) : value (Sister.frame w) = start w := lowO _

@[simp] theorem mo (w) : mask (O :: w) = start w+1 := by
  change value (I :: Sister.flip w) = _
  rw [lowI]; rfl

@[simp] theorem mi (w) : mask (I :: w) = start w := by
  change value (O :: Sister.flip w) = _
  rw [lowO]; rfl

theorem returned (t : Space.probe w 0 = some y) :
    B (start w) = mask y ∧ 0 < B (start w) := by
  have a : Sister.inner (Sister.frame w) (Sister.frame y) :=
    (Sister.bridge _ _).mpr ⟨_,t,rfl⟩
  have p := (read a).1
  have e := (read a).2
  rw [frame] at p
  rw [frame,frame] at e
  change 2*mask y = 2*B (start w) at e
  exact ⟨by omega,p⟩

theorem no_return (w) : B (start w) = 0 ↔ Space.probe w 0 = none := by
  constructor
  · intro h
    cases t : Space.probe w 0 with
    | none => rfl
    | some y =>
      have := (returned t).2
      exfalso; omega
  · intro h
    by_cases g : B (start w) = 0
    · exact g
    have d : 0 < B (value (Sister.frame w)) := by rw [frame]; omega
    obtain ⟨_,a⟩ := (realize d).1
    obtain ⟨_,b,_⟩ := (Sister.bridge _ _).mp a
    rw [h] at b; contradiction

def nth : Nat → Nat → Nat
 | 0, m => m
 | i+1, m => nth i (B m)

def Hits (n : Nat) := ∃ i, nth i n % 2 = 1

@[simp] theorem zero_nth (i) : nth i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [nth,zero,ih]

theorem accept (a : Sister.Accepts w) : Hits (start w) := by
  induction a with
  | halt t =>
    have p := (returned t).1
    rw [mo] at p
    exact ⟨1,by rw [nth,nth,p,start]; omega⟩
  | again t _ ih =>
    obtain ⟨i,e⟩ := ih
    have p := (returned t).1
    rw [mi] at p
    exact ⟨i+1,by rw [nth,p]; exact e⟩

theorem run (i) (a : nth i (start w) % 2 = 1) : Sister.Accepts w := by
  induction i generalizing w with
  | zero => rw [nth,start] at a; exfalso; omega
  | succ i ih =>
    rw [nth] at a
    cases t : Space.probe w 0 with
    | none =>
      rw [(no_return _).mpr t,zero_nth] at a
      contradiction
    | some y =>
      have e := (returned t).1
      cases y with
      | nil =>
        have p := (returned t).2
        rw [e] at p
        exact (Nat.lt_irrefl 0 p).elim
      | cons j y =>
        rcases bit j with rfl | rfl
        · exact .halt t
        · rw [e,mi] at a
          exact .again t (ih a)

theorem iff_hits (w) : Sister.Accepts w ↔ Hits (start w) :=
  ⟨accept,fun ⟨i,h⟩ => run i h⟩

theorem physical (w) :
    HaltsFrom Sister.M 0 (Sister.input w) ↔ Hits (start w) :=
  (Sister.physical _).trans (iff_hits w)

def Oracle (f : Nat → Bool) := ∀ n, f n = true ↔ Hits n

theorem checks {f} (h : Oracle f) : Sister.Oracle (fun w => f (start w)) :=
  fun w => (h _).trans (iff_hits w).symm

theorem decided {f} (h : Oracle f) :
    MachineDecidedBy Sister.M (Sister.decideWith (checks h)) :=
  Sister.decided (checks h)

theorem digits (e : n ≤ k) : value (bits k n) = n := by
  induction k generalizing n with
  | zero => rw [show n=0 by omega]; rfl
  | succ k ih =>
    rw [bits]
    split
    · subst n; rfl
    · split <;> simp only [lowI,lowO,ih (show n/2 ≤ k by omega)] <;> omega

def fromMachine (d : Fin 4 → Tape 2 → Bool) (n : Nat) : Bool :=
  if n%2 = 1 then true else Sister.fromMachine d (Sister.flip (bits (n/2) (n/2)))

theorem of_decided {d} (h : MachineDecidedBy Sister.M d) :
    Oracle (fromMachine d) := by
  intro n
  rw [fromMachine]
  split
  · rename_i e; exact ⟨fun _ => ⟨0,e⟩,fun _ => rfl⟩
  · rw [Sister.oracle_of_decided h,iff_hits,start,mask,Sister.flip_twice,
      digits (Nat.le_refl _),show 2*(n/2) = n by omega]

end Decidability.M4N2.Gliders.Scan.T19.Power.Double.Seven
