import Upstream.Parity.Stacks

/-!
# Explicit finite alphabets for the compiler

The source machine supplies lists of states and tape records. Close
these under the constructors of the scan, stack and packet controllers.
This fixes the order of the addresses without choosing a bijection.
-/

namespace Upstream.Parity

open UTMs.Binary13 (Controller Job)
open UTMs.Binary13.Plan (Role Pulse)
open Board (Stage Label)

deriving instance DecidableEq for Controller.State, Job, Role, Pulse, Stage, Label

namespace Listing

variable {T U : Type} [Listing T] [Listing U]

instance : Listing Bool := ⟨[false,true], by intro b; cases b <;> decide⟩

instance : Listing (Option T) where
  elems := none :: elems.map some
  mem x := by cases x <;> simp [mem]

instance : Listing (T × U) where
  elems := List.product elems elems
  mem x := by cases x; simp [mem]

instance : Listing (T ⊕ U) where
  elems := elems.map Sum.inl ++ elems.map Sum.inr
  mem x := by cases x <;> simp [mem]

instance : Listing (Job T) where
  elems := elems.map .add ++ elems.map .seal
  mem x := by cases x <;> simp [mem]

instance : Listing (Role T) where
  elems := [.head,.corner,.gate,.endcap,.tail] ++ elems.map .left ++ elems.map .right
  mem x := by cases x <;> simp [mem]

instance : Listing (Pulse T U) where
  elems := .boost :: .stop :: elems.flatMap fun j => elems.map (.make j)
  mem x := by cases x <;> simp [List.mem_flatMap,mem]

instance : Listing (Controller.State T U) where
  elems := elems.flatMap fun s => [.run s,.wait s] ++
    elems.flatMap fun x => [.count s x,.close s x,.emit s x false,.emit s x true]
  mem x := by cases x <;> simp [List.mem_flatMap,mem]; rename_i b; cases b <;> simp

instance : Listing (Stage T U) where
  elems := .stop :: elems.flatMap fun s =>
    [.ready s] ++ (elems.flatMap fun p =>
      [.arm s p] ++ elems.flatMap fun a =>
        [.sense s p a] ++ elems.map (.edit s p a)) ++
      elems.flatMap fun j => [.charge j s,.release j s,.name j s]
  mem x := by cases x <;> simp [List.mem_flatMap,mem]

instance : Listing (Label T U) where
  elems := .waiting true :: .waiting false :: elems.flatMap fun s => elems.map (.endpt s)
  mem x := by cases x <;> simp [List.mem_flatMap,mem]

end Listing
end Upstream.Parity
