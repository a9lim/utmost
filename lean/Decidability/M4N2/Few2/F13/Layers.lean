import Decidability.M4N2.Few2.F13.Check
import Decidability.M4N2.Few2.F13.Normalize

/-!
# An exact stack characterization of the #13 restarts

Layer n consists of all residual products obtained from n copies
of the restart. They are built without knowing the input word.
For a fixed word, n restarts are possible exactly when one of the
products in layer n runs on it. In particular its cost is at most
the weight of the word.
-/

namespace Decidability.M4N2.Few2.F13.Requests

open Utmost

inductive Start : Stack → Prop where
  | x : Start [.z,.p,.p,.h,.d]
  | y : Start [.p,.p,.p,.h,.d,.h]

inductive Layer : Nat → Stack → Prop where
  | nil : Layer 0 []
  | next : Layer n s → Start a → Strip (s ++ a) t → Layer (n+1) t

theorem Layer.ready {n s} (h : Layer n s) : Ready s := by
  cases h with
  | nil => exact .nil
  | next _ _ p => exact p.ready

def Jump (w x : Blocks) := Pure (P (P w)) .d x

inductive Chain : Nat → Blocks → Prop where
  | nil : Chain 0 w
  | next : Jump w x → Chain n x → Chain (n+1) w

theorem jump_iff {w x} : Jump w x ↔ ∃ a n, Start a ∧ Exec a w x n := by
  constructor
  · intro j
    obtain ⟨_,f⟩ := counted j
    cases f with
    | once l =>
      cases l with
      | twiceD a b =>
        exact ⟨_,_,.x,.cons .z (.cons .p (.cons .p (.cons (.h b) (.cons (.d a) .nil))))⟩
    | twiceB l r =>
      cases r with
      | twiceD a b =>
        exact ⟨_,_,.y,.cons .p (.cons .p (.cons .p (.cons (.h b)
          (.cons (.d a) (.cons (.h l) .nil)))))⟩
  · rintro ⟨a,n,r,g⟩
    have ra : Rule .h .ten a := by
      cases r
      · exact .hp₁
      · exact .hp₂
    obtain ⟨_,f⟩ := retreat ra g
    cases f with
    | h v => exact v.scan

theorem chain_iff {n w} : Chain n w ↔ ∃ s, Layer n s ∧ Runs s w := by
  constructor
  · intro c
    induction c with
    | nil => exact ⟨_,.nil,_,_,.nil⟩
    | next h _ ih =>
      obtain ⟨a,_,sa,ea⟩ := jump_iff.mp h
      obtain ⟨s,ls,_,_,es⟩ := ih
      obtain ⟨t,p,q⟩ := normalize ⟨_,_,es.join ea⟩
      exact ⟨t,.next ls sa p,q⟩
  · rintro ⟨s,ls,g⟩
    induction ls generalizing w with
    | nil => exact .nil
    | next _ sa p ih =>
      obtain ⟨_,_,f⟩ := p.back g
      obtain ⟨_,_,_,l,r⟩ := f.split
      exact .next (jump_iff.mpr ⟨_,_,sa,r⟩) (ih ⟨_,_,l⟩)

theorem chain_bound {n w} (c : Chain n w) : ∃ s, Layer n s ∧ cost s ≤ weight w := by
  obtain ⟨s,h,g⟩ := chain_iff.mp c
  exact ⟨s,h,g.le h.ready⟩

theorem det {w q x} (f : Pure w q x) {r y} (g : Pure w r y) : q = r ∧ x = y := by
  induction f generalizing r y with
  | base => cases g; exact ⟨rfl,rfl⟩
  | push _ ih =>
    cases g with
    | push p =>
      obtain ⟨rfl,rfl⟩ := ih p
      exact ⟨rfl,rfl⟩
  | once _ ih =>
    cases g with
    | once p =>
      obtain ⟨_,rfl⟩ := ih p
      exact ⟨rfl,rfl⟩
    | twiceB p _ | twiceD p _ => cases (ih p).1
  | twiceB _ _ ih jh =>
    cases g with
    | once p => cases (ih p).1
    | twiceB p t =>
      obtain ⟨_,rfl⟩ := ih p
      obtain ⟨_,rfl⟩ := jh t
      exact ⟨rfl,rfl⟩
    | twiceD p t =>
      obtain ⟨_,rfl⟩ := ih p
      cases (jh t).1
  | twiceD _ _ ih jh =>
    cases g with
    | once p => cases (ih p).1
    | twiceB p t =>
      obtain ⟨_,rfl⟩ := ih p
      cases (jh t).1
    | twiceD p t =>
      obtain ⟨_,rfl⟩ := ih p
      obtain ⟨_,rfl⟩ := jh t
      exact ⟨rfl,rfl⟩

theorem finite_of_gap {n w} (h : ¬ Chain n w) : Finishes (P (P w)) := by
  induction n generalizing w with
  | zero => exact (h .nil).elim
  | succ n ih => exact .intro fun _ p => ih fun c => h (.next p c)

def Missing := ∀ w, ∃ n, ∀ s, Layer n s → ¬ Runs s w

theorem missing_iff : Missing ↔ AllFinish := by
  constructor
  · intro h w
    refine .intro fun x _ => ?_
    obtain ⟨n,j⟩ := h x
    apply finite_of_gap (n := n)
    intro c
    obtain ⟨s,l,g⟩ := chain_iff.mp c
    exact j s l g
  · intro all w
    suffices ∃ n, ¬ Chain n w by
      obtain ⟨n,h⟩ := this
      exact ⟨n,fun s l g => h (chain_iff.mpr ⟨s,l,g⟩)⟩
    have h := all (P (P w))
    generalize he : P (P w) = v at h
    induction h generalizing w with
    | intro f ih =>
      cases he
      rcases test (P (P w)) with fail | ⟨x,r⟩
      · refine ⟨1,fun c => ?_⟩
        cases c with
        | next a _ => exact fail _ a
      obtain ⟨n,k⟩ := ih x r x rfl
      refine ⟨n+1,fun c => ?_⟩
      cases c with
      | next a p =>
        obtain ⟨_,rfl⟩ := det r a
        exact k p

def Escapes := ∀ m, ∃ n, ∀ s, Layer n s → m < cost s

theorem missing_of_escape (a : Escapes) : Missing := by
  intro w
  obtain ⟨n,h⟩ := a (weight w)
  exact ⟨n,fun _ l g => Nat.not_lt_of_ge (g.le l.ready) (h _ l)⟩

theorem code_decided_of_escape (a : Escapes) :
    MachineDecidedBy (TM.ofCode 4 2 258390146)
      (decider (missing_iff.mp (missing_of_escape a))) :=
  code_decided_of_blocks _

end Decidability.M4N2.Few2.F13.Requests
