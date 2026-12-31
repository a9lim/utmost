import Decidability.M4N2.Few2.F13.Requests

/-!
# Passing a block across one request

The h request is D on p followed by its argument. Both alternatives
at h are essential. A choice is valid exactly when the resulting
product can run on the suffix.
-/

namespace Decidability.M4N2.Few2.F13.Requests

def raw : Block → Op
  | .zero => .z
  | .ten => .p

inductive Rule : Op → Block → Stack → Prop where
  | bz : Rule .b .zero [.i]
  | bp : Rule .b .ten [.p,.p,.h,.d]
  | dz : Rule .d .zero [.j]
  | dp : Rule .d .ten [.h]
  | hz₁ : Rule .h .zero [.z,.i]
  | hz₂ : Rule .h .zero [.p,.p,.p,.h,.d,.j]
  | hp₁ : Rule .h .ten [.z,.p,.p,.h,.d]
  | hp₂ : Rule .h .ten [.p,.p,.p,.h,.d,.h]
  | iz : Rule .i .zero [.u]
  | ip : Rule .i .ten [.z]
  | jz : Rule .j .zero [.v]
  | up : Rule .u .ten [.p,.p,.b]
  | vp : Rule .v .ten [.p,.p,.d]

theorem advance {a c w x n} (s : Pending a) (g : Act a (c :: w) x n) :
    ∃ t m, Rule a c t ∧ Exec t w x m ∧ m < n+1 := by
  cases g with
  | z | p => cases s
  | b f =>
    cases c with
    | zero => exact ⟨_,_,.bz,.cons (.i f) .nil,by omega⟩
    | ten =>
      cases f with
      | twiceD l r =>
        exact ⟨_,_,.bp,.cons .p (.cons .p (.cons (.h r) (.cons (.d l) .nil))),by omega⟩
  | d f =>
    cases c with
    | zero => exact ⟨_,_,.dz,.cons (.j f) .nil,by omega⟩
    | ten => exact ⟨_,_,.dp,.cons (.h f) .nil,by omega⟩
  | h f =>
    cases f with
    | once l =>
      cases c with
      | zero => exact ⟨_,_,.hz₁,.cons .z (.cons (.i l) .nil),by omega⟩
      | ten =>
        cases l with
        | twiceD u v =>
          exact ⟨_,_,.hp₁,.cons .z (.cons .p (.cons .p (.cons (.h v)
            (.cons (.d u) .nil)))),by omega⟩
    | twiceB l r =>
      cases r with
      | twiceD u v =>
        cases c with
        | zero =>
          exact ⟨_,_,.hz₂,.cons .p (.cons .p (.cons .p (.cons (.h v)
            (.cons (.d u) (.cons (.j l) .nil))))),by omega⟩
        | ten =>
          exact ⟨_,_,.hp₂,.cons .p (.cons .p (.cons .p (.cons (.h v)
            (.cons (.d u) (.cons (.h l) .nil))))),by omega⟩
  | i f =>
    cases c with
    | zero => exact ⟨_,_,.iz,.cons (.u f) .nil,by omega⟩
    | ten => cases f; exact ⟨_,_,.ip,.cons .z .nil,by omega⟩
  | j f =>
    cases c with
    | zero => exact ⟨_,_,.jz,.cons (.v f) .nil,by omega⟩
    | ten => cases f
  | u f =>
    cases c <;> cases f
    exact ⟨_,_,.up,.cons .p (.cons .p (.cons (.b ‹_›) .nil)),by omega⟩
  | v f =>
    cases c <;> cases f
    exact ⟨_,_,.vp,.cons .p (.cons .p (.cons (.d ‹_›) .nil)),by omega⟩

theorem Exec.uncons {a s w x n} (g : Exec (a :: s) w x n) :
    ∃ y m k, Act a y x m ∧ Exec s w y k ∧ n = m+k := by
  cases g with
  | cons ha t => exact ⟨_,_,_,ha,t,rfl⟩

theorem retreat {a c t w x n} (r : Rule a c t) (g : Exec t w x n) :
    ∃ m, Act a (c :: w) x m := by
  revert g
  cases r <;> intro g
  -- The longest right-hand side has six operations.
  all_goals
    iterate 6
      try
        obtain ⟨_,_,_,ha,gt,_⟩ := Exec.uncons g
        clear g
        have g := gt
        clear gt
        cases ha
    cases g
  · exact ⟨_,.b ‹_›⟩
  · exact ⟨_,.b (.twiceD ‹_› ‹_›)⟩
  · exact ⟨_,.d ‹_›⟩
  · exact ⟨_,.d ‹_›⟩
  · exact ⟨_,.h (.once ‹_›)⟩
  · exact ⟨_,.h (.twiceB ‹_› (.twiceD ‹_› ‹_›))⟩
  · exact ⟨_,.h (.once (.twiceD ‹_› ‹_›))⟩
  · exact ⟨_,.h (.twiceB ‹_› (.twiceD ‹_› ‹_›))⟩
  · exact ⟨_,.i ‹_›⟩
  · exact ⟨_,.i .base⟩
  · exact ⟨_,.j ‹_›⟩
  · exact ⟨_,.u (.push ‹_›)⟩
  · exact ⟨_,.v (.push ‹_›)⟩

end Decidability.M4N2.Few2.F13.Requests
