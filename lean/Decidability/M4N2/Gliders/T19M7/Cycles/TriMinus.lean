import Decidability.M4N2.Gliders.T19M7.Cycles.TriDual

/-!
# The trit calls on the two sides of a carry

Each loss of width in a clean T19 computation happens at a call
to 2 followed only by zeros. At such a site we can start a new
binary program from D(0).
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem shift_nonzero (h : Nonzero x) : Nonzero (shift x) := by
  intro n
  cases x with
  | e => exact (h 0 rfl).elim
  | i | o | t => cases n <;> intro d <;> contradiction

theorem clean (p : Hop e f g) (h : Clean f.1) : Clean g.1 := by
  cases p with
  | zero | one | tickN => trivial
  | turnN => exact Nonzero.o h
  | turnD => exact h
  | tickD => exact shift_nonzero h
  | marker => exact Nonzero.mark _

theorem extra (d : width (shift x) < width x+1) : ∃ n, x=Block.zeros n e := by
  induction x with
  | e => exact ⟨0,rfl⟩
  | o x ih =>
    change width (shift x)+2 < width x + 2 + 1 at d
    obtain ⟨k,rfl⟩ := ih (by omega)
    exact ⟨k+1,rfl⟩
  | i | t => simp only [shift,jump,width] at d; exfalso; omega

theorem drop (p : Hop e f g) (d : Clean f.1) (h : total g < total f) :
    ∃ n w, f=Lap.Site n w ∧ g=After n w := by
  cases p with
  | marker x w =>
    have t : width (shift x) < width x+1 := by
      simp only [total,mass,score,width] at h; unfold shift; omega
    obtain ⟨j,rfl⟩ := extra t
    exact ⟨_,_,rfl,rfl⟩
  | tickD x w =>
    have t : width (shift x) < width x+1 := by
      simp only [total,mass,score,List.length_cons] at h; unfold shift; omega
    obtain ⟨j,h⟩ := extra t
    exact (d _ h).elim
  | _ => simp only [total,mass,width,score,List.length_cons] at h <;> exfalso <;> omega

theorem measures (n w) : total (Lap.Site n w) = (Body n w).length + 2 ∧
    total (After n w) = (Body n w).length+1 := by
  simp only [total,mass,score,Body,width,width_empty,width_zero,length_put,List.length_cons]
  constructor <;> omega

theorem locate (p : Trace e f g) (d : Clean f.1) (a : total f = k+1)
    (h : total g ≤ k) :
    ∃ n w, Trace e f (Lap.Site n w) ∧ Trace e (After n w) g ∧
      (Body n w).length + 1 = k := by
  induction p with
  | same => exfalso; omega
  | @more c z f r t ih =>
    have l := decrease r.trace
    by_cases q : total z < total c
    · obtain ⟨n,w,rfl,rfl⟩ := drop r d q
      rw [(measures _ _).1] at a
      exact ⟨_,_,.same _,t,by omega⟩
    · obtain ⟨n,w,b,u,i⟩ := ih (clean r d) (by omega) h
      exact ⟨_,_,.more r b,u,i⟩

theorem readBody (n w) : Trace e (D0 (Body n w)) (After n w) := by
  have p := Travel.Trace.eval (b:=e) (u:=exit e)
    (v:=nextW (Down n)) (w:=wrap n []) (by
      change Cross.Start e e (put I (2*n+1) [O,O]) (nextW (Down n))
      rw [Cross.turn_odd,Cross.onD,Cross.onD]; exact .nil _) (by simp) w
  rw [wrap,Control.put_append,put] at p
  cases p with
  | more m t => cases m; exact t

theorem read_after (p : Trace e (D0 (Body n w)) (Lap.Site j s))
    (a : total (Lap.Site j s) ≤ total (After n w)) :
    Trace e (After n w) (Lap.Site j s) := by
  rcases (readBody _ _).aligned p with t|t
  · exact t
  · cases sep (Lap.spill j s) t a

def Cycle (x : W) := H x (nextW x)
def Rel (n : Nat) (w : Word) (x : W) :=
  Trace e (callT x,[]) (Lap.Site n w) ∧ Trace e (After n w) (go (nextW x),[])

theorem Cycle.find (p : Cycle x) : ∃ n w, Rel n w x := by
  obtain ⟨n,w,h,t,_⟩ := locate (Trace.returned (b:=e) p (by simp) [])
    trivial (k:=width x) rfl (Nat.le_refl _)
  exact ⟨n,w,h,t⟩

theorem Rel.loop (p : Rel n w x) : Cycle x := by
  have t := (p.1.join (.more (.marker _ _) p.2)).sameResult
  obtain ⟨r,h,u⟩ := t.run_iff.mpr (Suffix.Run.nil _)
  cases u
  exact h

theorem Rel.width_eq (p : Rel n w x) : width x = (Body n w).length+1 := by
  have a : total (Lap.Site n w) ≤ width x+1 := decrease p.1
  have b : width x ≤ total (After n w) := decrease p.2
  rw [(measures _ _).1] at a
  rw [(measures _ _).2] at b
  omega

theorem Rel.same_data (p : Rel n w x) (q : Rel n w y) : x=y :=
  Result.nextW.inj (p.2.sameResult.finish.det q.2.sameResult.finish)

theorem Rel.same_word (p : Rel n w x) (q : Rel j s x) : n=j ∧ w=s := by
  have l : total (Lap.Site n w) = total (Lap.Site j s) := by
    rw [(measures _ _).1,(measures _ _).1]
    have := p.width_eq; have := q.width_eq; omega
  rcases p.1.aligned q.1 with h|h
  · exact Lap.site_eq (sep (Lap.spill _ _) h (Nat.le_of_eq l))
  · exact Lap.site_eq (sep (Lap.spill _ _) h (Nat.le_of_eq l.symm)).symm

theorem turnEnd (p : Trace e (go v,w++[I]) (go (exit x),[])) :
    Trace e (go v,w) (go (nextW x),[]) := by
  obtain ⟨z,t⟩ := Suffix.run_total v w
  have r := (runsTogether t (s:=[I]) (.one (.nil _))).det p.sameResult.finish
  cases z with
  | hit | exit => contradiction
  | nextW =>
    cases r
    have d := Trace.eval (b:=e) t (by simp) []
    rwa [List.append_nil] at d

def index (n : Nat) (w : Word) : Nat := Double.c (Body n (w++[I]))
def Direct (a : Nat) := Double.Gives a (4*a)

theorem c0 (w) : Double.c (w++[O])=Double.c w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rcases bit j with rfl|rfl <;> simp only [List.cons_append,Double.co,Double.ci,ih]

theorem test (n w) : Direct (index n w) ↔
    Trace e (After n (w++[I]++[O])) (Lap.Site n (w++[I])) := by
  have a := site_iff (w:=Body n (w++[I]++[O])) (n:=n) (s:=w++[I]) (by
    simp only [Body,Form,length_put,List.length_append,List.length_cons,List.length_nil]
    omega)
  have f : Double.c (Form n (w++[I])) = 4*index n w := Double.twiceCode _
  have g : Double.c (Body n (w++[I]++[O])) = index n w := by
    rw [index,Body,Body,←c0 (put I _ (O :: O :: (w++[I]))),Control.put_append]; rfl
  rw [f,g] at a
  refine a.trans ⟨fun d => read_after d ?_,(readBody _ _).join⟩
  rw [(measures _ _).1,(measures _ _).2]
  simp only [Body,length_put,List.length_append,List.length_cons,List.length_nil]
  omega

theorem direct_rel (n w) : Direct (index n w) ↔ ∃ x, Rel n w x := by
  rw [test]
  constructor
  · intro d
    obtain ⟨x,a,b⟩ := Lap.cut (b:=e) (w:=w++[I]) (s:=w) d
    exact ⟨x,Trace.dropTurn (p:=[]) (q:=w) b,turnEnd a⟩
  · rintro ⟨x,h,t⟩
    have u := (t.append [I]).last (.turnD _ _)
    exact (u.append [O]).join (.more (.tickN _ _) (h.append [I]))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
