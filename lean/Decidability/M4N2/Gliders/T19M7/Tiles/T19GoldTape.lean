import Decidability.M4N2.Gliders.T19M7.Tiles.T19Gold

/-!
# Reading T19 from left to right with one natural number

Code zero represents a left escape, which is an ordinary scan return
in the setup below. Strict left tiles are viewed through the bit swap.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg

open Utmost Tiles Tiles.Val Tiles.Golden

abbrev TM19 := Live.M
abbrev Conf := Config 4 2
variable {n m k i j : Nat} {x y w r l : Word} {u v : Val} {s t a : Conf}

/-- Magnitude of the negative code minus two. Extra R's at the very
end represent explicit left blanks and have no effect. -/
def size : Word → Nat
 | [] => 0
 | i :: x => if i = P then Golden.B (size x)-1 else Golden.A (size x)-1

theorem sizeR (x : Word) : size (R :: x) + 1 = Golden.A (size x) :=
  Nat.sub_add_cancel (posA _)
theorem sizeP (x : Word) : size (P :: x) + 1 = Golden.B (size x) :=
  Nat.sub_add_cancel (Nat.le_of_lt (ltB _))

def num : Val → Nat
 | halt => 0
 | d x => Golden.A (size x)+1
 | c x => Golden.B (size x)+1

theorem num0 (v : Val) : num v = 0 ↔ v = halt := by cases v <;> simp [num]

theorem dR (x : Word) : num (d (R :: x)) = Golden.B (size x) := by
  change phi (size (R :: x)+1)+1 = _
  rw [sizeR,phi_A]

theorem dP (x : Word) : num (d (P :: x)) = Golden.A (Golden.B (size x)) := by
  change phi (size (P :: x)+1)+1 = _
  rw [sizeP,phi_B]

theorem zeroD : num (d []) = 2 := congrArg (· + 1) A0

theorem num_turn (v : Val) : num (Tiles.turn v) = phi (num v) := by
  cases v with
  | halt => exact phi_zero.symm
  | c x =>
    change num (d (P :: x)) = phi (Golden.B (size x)+1)
    rw [dP]; rfl
  | d x =>
    change Golden.B (size x)+1 = phi (Golden.A (size x)+1)
    rw [phi_next,AA]

theorem kept (x : Word) : num (c (R :: x)) = G (num (c x)) := by
  have t := ltB (size x)
  have e : ¬Nested (Golden.B (size x)+1) := by rw [← AA]; exact simpleAA _
  unfold G
  rw [num,num,simple (by omega) e,Nat.add_sub_cancel]
  have h := sizeR x
  have u := phi_A (size x)
  have g : Golden.A (size (R :: x)) + 1 = Golden.B (size x) := dR x
  have p := phi_B (size x)
  rw [AB] at p
  rw [show Golden.B (size (R :: x)) = Golden.A (size (R :: x))+size (R :: x)+1 from rfl]
  omega

def borrow : Word → Val
  | [] => halt
  | i :: x => if i = P then d (R :: x) else Tiles.turn (borrow x)

theorem borrow_num (x : Word) :
    num (borrow x) = if size x = 0 then 0 else size x + 1 := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rcases bitRP i with rfl | rfl
    · change num (Tiles.turn (borrow x)) = _
      rw [num_turn,ih]
      have h := sizeR x
      by_cases e : size x = 0
      · rw [e,A0] at h
        rw [if_pos e,phi_zero,if_pos (by omega)]
      · have d := A_bounds (size x)
        rw [if_neg e,phi_next,if_neg (by omega),h]
    · change num (d (R :: x)) = _
      have h := sizeP x
      have g := ltB (size x)
      rw [dR,if_neg (by omega),h]

theorem finalR (x : Word) :
    num (Tiles.turn (Tiles.turn (borrow x))) = f (num (d (R :: x))) := by
  rw [num_turn,num_turn,borrow_num,dR]
  by_cases e : size x = 0
  · rw [if_pos e,e,phi_zero,phi_zero,stop]
    unfold Golden.B; rw [A0]; decide
  · have l := A_bounds (size x)
    have g : 2 < Golden.B (size x) := by unfold Golden.B; omega
    rw [simple g (simpleB _),if_neg e,phi_next,← phi_A,Nat.add_sub_cancel]

/-- At the left escape. The prefix of ones to the right is immaterial. -/
def Gone (s : Conf) := ∃ w, s = A w []
def Seen (n : Nat) (s : Conf) := Gone (run TM19 n s)
def Esc (s : Conf) := ∃ n, Seen n s

theorem gone (h : Gone s) (n : Nat) : Seen n s := by
  obtain ⟨w,rfl⟩ := h
  induction n generalizing w with
  | zero => exact ⟨w,rfl⟩
  | succ n ih => exact ih (I :: w)

theorem longer (h : Seen n s) (k : Nat) : Seen (n+k) s := by
  rw [Seen,run_add]; exact gone h _

structure Works (s t : Conf) : Prop where
  forward : ∀ {n}, Seen n s → Seen n t
  back : Esc t → Esc s

theorem Works.trans (h : Works s t) (g : Works t a) : Works s a :=
  ⟨fun p => g.forward (h.forward p),fun p => h.back (g.back p)⟩

theorem Works.iff (h : Works s t) : Esc s ↔ Esc t :=
  ⟨fun ⟨_,p⟩ => ⟨_,h.forward p⟩,h.back⟩

theorem works (h : Reaches TM19 s t) : Works s t := by
  obtain ⟨k,rfl⟩ := h
  constructor
  · intro n p
    have d := longer p k
    rw [Seen,Nat.add_comm,run_add] at d
    exact d
  · rintro ⟨n,g⟩
    exact ⟨k+n,by rw [Seen,run_add]; exact g⟩

theorem gone_works (h : Esc s) : Works s (A [] []) :=
  ⟨fun {_} _ => gone ⟨[],rfl⟩ _,fun _ => h⟩

def cells (x : Word) := Sister.flip (bits x)
def enter (x r : Word) : Conf := C r (O :: cells x)
def startBorrow (x r : Word) : Conf := A r (cells x)
def send : Val → Word → Conf
  | halt, _ => A [] []
  | c x,r => .running 0 (Tape.atR (I :: O :: cells x) r)
  | d x,r => B r (O :: cells x)

theorem onI (v : Val) (r : Word) :
    Works (send v (I :: r)) (send (Tiles.turn v) r) := by
  cases v with
  | halt => exact works ⟨0,rfl⟩
  | c x | d x => exact works ⟨1,by cases r <;> rfl⟩

theorem onC (x r : Word) :
    Works (send (c x) (O :: r)) (send (c (R :: x)) r) :=
  works ⟨3,by cases r <;> rfl⟩

theorem onD (x r : Word) : run TM19 1 (send (d x) (O :: r)) = enter x (I :: r) := rfl

theorem onBorrow (x r : Word) : Works (startBorrow x r) (send (borrow x) r) := by
  induction x generalizing r with
  | nil => exact gone_works ⟨0,r,rfl⟩
  | cons i x ih =>
    rcases bitRP i with rfl | rfl
    · have h : run TM19 1 (startBorrow (R :: x) r) = startBorrow x (I :: r) := by
        change run TM19 1 (A r (O :: cells x)) = A _ (cells x)
        cases cells x <;> rfl
      exact (works ⟨1,h⟩).trans ((ih _).trans (onI _ _))
    · exact works ⟨1,by cases r <;> rfl⟩

theorem onLast (x r : Word) :
    Works (enter (R :: x) r) (send (Tiles.turn (Tiles.turn (borrow x))) r) := by
  have h : run TM19 4 (enter (R :: x) r) = startBorrow x (I :: I :: r) := by
    change run TM19 4 (C r (O :: O :: cells x)) = A _ (cells x)
    cases cells x <;> rfl
  exact (works ⟨4,h⟩).trans ((onBorrow _ _).trans ((onI _ _).trans (onI _ _)))

theorem onPair (x r : Word) : run TM19 2 (enter (P :: x) r) = enter x (O :: O :: r) := rfl

theorem onEnd (r : Word) : Works (enter [] r) (send halt r) :=
  gone_works ⟨3,I :: r,rfl⟩

def Computes (x : Word) : Prop :=
  ∃ v, num v = f (num (d x)) ∧ ∀ r, Works (enter x r) (send v r)

def Responds (v : Val) : Prop :=
  ∃ u, num u = G (num v) ∧ ∀ r, Works (send v (O :: r)) (send u r)

theorem respond (h : ∀ x, v = d x → Computes x) : Responds v := by
  cases v with
  | halt =>
    refine ⟨halt,?_,fun _ => works ⟨0,rfl⟩⟩
    change 0 = phi (f 0)
    rw [stop (by decide),phi_zero]
  | c x => exact ⟨_,kept x,onC x⟩
  | d x =>
    obtain ⟨a,p,g⟩ := h x rfl
    refine ⟨Tiles.turn a,by rw [num_turn,p]; rfl,?_⟩
    exact fun r => (works ⟨1,onD x r⟩).trans ((g _).trans (onI a r))

theorem pair_num (x : Word) :
    2 < num (d (P :: x)) ∧ Nested (num (d (P :: x))) ∧
    2 * num (d (P :: x)) - phi (num (d (P :: x))) = num (d x) := by
  rw [dP,num]
  refine ⟨?_,nestAB _,?_⟩
  · have := ltB (size x)
    have := A_bounds (Golden.B (size x))
    omega
  · have g := downAB (size x)
    unfold Z at g
    have := posA (size x)
    omega

theorem computes (x : Word) : Computes x := by
  generalize e : num (d x) = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    cases x with
    | nil => exact ⟨halt,by rw [zeroD,stop (by decide)]; rfl,onEnd⟩
    | cons i x =>
      rcases bitRP i with rfl | rfl
      · exact ⟨_,finalR x,onLast x⟩
      have ⟨p,h,q⟩ := pair_num x
      rw [e] at p h q
      have ⟨a,b⟩ := bounds p h
      rw [q] at a b
      obtain ⟨v,u,g⟩ := ih _ a x rfl
      have c₁ := Nat.lt_of_le_of_lt (f_le (num (d x))) a
      obtain ⟨t,d₁,g₁⟩ := respond (v := v) (fun y z =>
        ih (num v) (u.symm ▸ c₁) y (congrArg num z.symm))
      have c₂ : num t < n := by
        rw [d₁,u,G]
        exact Nat.lt_of_le_of_lt (phi_le (Nat.le_trans (f_le _) (f_le _))) b
      obtain ⟨s,d₂,g₂⟩ := respond (v := t) (fun y z =>
        ih (num t) c₂ y (congrArg num z.symm))
      refine ⟨s,?_,?_⟩
      · rw [e,nested p h,q,d₂,d₁,u]; rfl
      exact fun r => (works ⟨2,onPair x r⟩).trans
        ((g _).trans ((g₁ _).trans (g₂ _)))

theorem responds (v : Val) : Responds v := respond (fun x _ => computes x)

def read : Nat → Word → Nat
 | n, [] => n
 | n, i :: w => read (if i = O then G n else phi n) w

theorem read_all (v : Val) (w : Word) :
    ∃ u, num u = read (num v) w ∧ Works (send v w) (send u []) := by
  induction w generalizing v with
  | nil => exact ⟨v,rfl,works ⟨0,rfl⟩⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · obtain ⟨u,h,s⟩ := responds v
      obtain ⟨t,e,g⟩ := ih u
      rw [read,if_pos rfl,← h]
      exact ⟨t,e,(s _).trans g⟩
    · obtain ⟨t,e,g⟩ := ih (Tiles.turn v)
      rw [read,if_neg (by decide : I ≠ O),← num_turn]
      exact ⟨t,e,(onI _ _).trans g⟩

/-- The state after k additional blank cells. -/
def path : Nat → Nat → Nat
 | n, 0 => n
 | n, k+1 => path (G n) k

def Hits (n : Nat) := ∃ k, path n k = 0

theorem reached : Hits 0 := ⟨0,rfl⟩

theorem add_step (p : Hits (G n)) : Hits n := by
  obtain ⟨k,g⟩ := p
  exact ⟨k+1,g⟩

theorem hit_iff (n : Nat) : Hits n ↔ Hits (G n) := by
  refine ⟨?_,add_step⟩
  rintro ⟨k,g⟩
  cases k with
  | zero =>
    change n = 0 at g
    rw [g,G,stop (by decide),phi_zero]
    exact reached
  | succ k => exact ⟨k,g⟩

theorem consume (p : v ≠ halt) (g : Seen (n+1) (send v [])) :
    ∃ t, num t = G (num v) ∧ Seen n (send t []) := by
  cases v with
  | halt => contradiction
  | c x =>
    refine ⟨_,kept x,?_⟩
    exact (works (s := step TM19 (send (c x) [])) ⟨2,rfl⟩).forward g
  | d x =>
    obtain ⟨t,q,h⟩ := computes x
    exact ⟨Tiles.turn t,by rw [num_turn,q];rfl,
      ((h [I]).trans (onI _ [])).forward g⟩

theorem future (v : Val) : Esc (send v []) ↔ Hits (num v) := by
  constructor
  · rintro ⟨k,h⟩
    induction k generalizing v with
    | zero =>
      obtain ⟨_,e⟩ := h
      cases v with
      | halt => exact reached
      | c | d => simp [run,send,A,B,Tape.atL,Tape.atR] at e
    | succ k ih =>
      by_cases p : v = halt
      · subst v; exact reached
      obtain ⟨t,e,g⟩ := consume p h
      exact add_step (e ▸ ih _ g)
  · rintro ⟨k,h⟩
    induction k generalizing v with
    | zero =>
      rw [(num0 v).mp h]
      exact ⟨0,[],rfl⟩
    | succ k ih =>
      obtain ⟨t,e,g⟩ := responds v
      rw [path,← e] at h
      cases v <;> exact (g []).back (ih t h)

theorem scan (w : Word) : Esc (S w []) ↔ Hits (read 2 w) := by
  obtain ⟨v,e,g⟩ := read_all (d []) w
  rw [zeroD] at e
  rw [← e,← future]
  exact g.iff

theorem scan_pair (w : Word) : Esc (S (chunk 0 w) []) ↔ Hits (read 4 w) := by
  rw [scan]
  change Hits (read (phi (phi 2)) w) ↔ _
  rw [phi_two,phi_three]

theorem notB (w l : Word) : ¬ Gone (B w l) := by
  rintro ⟨_,e⟩
  simp [A,B] at e

theorem smaller (a : Seen n s) (h : run TM19 (m+1) s = S w l) :
    ∃ k < n, Seen k (S w l) := by
  by_cases d : m+1 ≤ n
  · refine ⟨n-(m+1),by omega,?_⟩
    rw [Seen,← h,← run_add,Nat.add_sub_of_le d]
    exact a
  · have g := longer a (m+1-n)
    rw [Seen,show n + (m+1-n) = m+1 by omega,h] at g
    exact (notB _ _ g).elim

theorem no_glide (k : Nat) (l : Word) : ¬Seen k (B [I] l) := by
  induction k using Nat.strongRecOn generalizing l with
  | _ k ih =>
    intro h
    have d := longer h 3
    rw [Seen,Nat.add_comm,run_add] at d
    have e : Seen k (B [I] (O :: l)) := d
    by_cases v : 3 ≤ k
    · rw [show k = 3+(k-3) by omega,Seen,run_add] at h
      exact ih (k-3) (by omega) (O :: l) h
    · have a := longer h (3-k)
      rw [show k+(3-k) = 3 by omega] at a
      exact notB [I] (O :: l) a

theorem necessary_at (n : Nat) (w l : Word) (h : Seen n (S w l)) :
    Live.Returns w := by
  induction n using Nat.strongRecOn generalizing w l with
  | _ n ih =>
    cases w with
    | nil => exact Live.retD .blank
    | cons i w =>
      rcases bit i with rfl | rfl
      · exact Live.retD (.zero _)
      rcases Scan.split w with ⟨k,rfl⟩ | ⟨k,u,rfl⟩
      · exact (no_glide _ _ ((works (glide_over .t19 k [] (O :: l))).forward h)).elim
      obtain ⟨m,e⟩ := Live.enter k u l
      obtain ⟨a,lt,ha⟩ := smaller h e
      obtain ⟨_,q⟩ := ih a lt _ _ ha
      cases q with
      | d g =>
        cases k with
        | zero => exact Live.retD (.back 0 g)
        | succ k => exact Live.retA (.back (k+1) g)
      | @a x g =>
        obtain ⟨b,r⟩ := g.sound (I :: put O k (O :: l))
        have p : run TM19 (b+1) (S u (I :: put O k (O :: l))) = S x (put O k (O :: l)) := by
          rw [run_add,r]
          cases x <;> rfl
        obtain ⟨j,s,t⟩ := smaller ha p
        obtain ⟨_,v⟩ := ih j (Nat.lt_trans s lt) _ _ t
        exact Live.retA (T19.again k g v)

theorem return_iff (w : Word) : Live.Returns w ↔ Esc (S w []) := by
  constructor
  · rintro ⟨_,g⟩
    cases g with
    | a h => exact (works (h.sound [])).back ⟨0,_,rfl⟩
    | d h => exact (works (h.sound [])).back ⟨3,_,rfl⟩
  · rintro ⟨k,h⟩
    exact necessary_at k _ _ h

theorem success (w : Word) : Live.Success w ↔ Hits (read 4 w) :=
  (Live.chunk_returns 0 w).symm.trans ((return_iff _).trans (scan_pair w))

def Oracle (test : Nat → Bool) := ∀ n, test n = true ↔ Hits n

theorem checks {test} (p : Oracle test) : Live.Checks (fun w => test (read 4 w)) :=
  fun w => (p _).trans (success w).symm

theorem decided {test} (p : Oracle test) :
    MachineDecidedBy Live.T19Machine (Live.decider (checks p)) := Live.decided _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg
