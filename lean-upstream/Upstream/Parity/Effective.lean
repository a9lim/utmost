import Upstream.Parity.Universal

/-!
# Effective input translation

After the source machine and start state have been fixed, the two
possible head bits select two constant headers. A split of the remaining
bits at the size of the stack clock tells us which two word substitutions
to use. Thus even a fixed choice of layout gives a primitive recursive
translation of the varying finite input.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Stacks

variable [fmt : Mode]

open List UTMs Primrec Board
open UTMs.Binary13 (Controller)
open UTMs.Binary14
open UTMs.Binary14.Solo (Control Item)

variable {Q : Type} {M : Binary.Machine Q} (D : Kit M) (q : Q)

def encodeItem (s : Control Q) (x : Controller.Item (Item × Bool)) :=
  D.write (record D.r (stage s) x 0)

def front (s : Control Q) := D.write
  ([put (stage s) .gate] ++ train D.r ++ [put (stage s) .endcap])

def back (s : Control Q) := ((Controller.clock D.r).map Sum.inr).flatMap (encodeItem D s) ++
  D.word (put (stage s) .tail)

def cell (s : Control Q) (x : Item) := encodeItem D s (.inl (x,false))

theorem split (c : Binary.Config Q) :
    payload D c = front D (Solo.control c) ++
      (Binary13.Stack.records M c (Solo.load c)).flatMap (cell D (Solo.control c)) ++
      back D (Solo.control c) := by
  simp only [payload,front,back,row,buffer,rack,items,Controller.data,Hardware.write,
    encodeItem,map_append,map_nil,append_nil,flatMap_append,flatMap_map,flatMap_assoc,
    flatMap_cons,flatMap_nil,append_assoc]
  rfl

/-- Substitution on the initial portion of the right-hand stack, and on
the remaining portion. The empty initial stack has one spent record. -/
def substitute (b : Bool) (x : Poly.Value) (a : Bool) :=
  cell D ⟨q,b,.pick⟩ (Solo.init (Poly.direction M q b) (x,a))

def layout (b : Bool) (xs : Word) :=
  let s := Solo.Control.mk q b .pick
  let emit := substitute D q b
  let mid := if xs = [] then emit .spent true
    else (xs.take (Solo.base xs.length)).flatMap (fun x => emit (.bit .right x) true) ++
      (xs.drop (Solo.base xs.length)).flatMap (fun x => emit (.bit .right x) false)
  front D s ++ mid ++ back D s

theorem layout_eq (w : Word) :
    payload D (Binary.input q w) = layout D q (w.headD false) w.tail := by
  rw [split]
  have he : Solo.load (Binary.input q w) =
      Solo.mark (Solo.seed (w.tail.map (Poly.Value.bit .right))) := rfl
  rw [he]
  simp only [Binary13.Stack.records, layout, flatMap_map, Solo.control, Binary.input,
    Tape.atRight, substitute]
  by_cases hn : w.tail = []
  · rw [hn]
    have hs : Solo.mark (Solo.seed []) = [(.spent,true)] := rfl
    simp only [map_nil, hs, flatMap_cons, flatMap_nil, append_nil, ↓reduceIte]
  · have h : (w.tail.map (Poly.Value.bit .right)).isEmpty = false := by
      rw [isEmpty_map,isEmpty_eq_false_iff]; exact hn
    simp only [Solo.seed,h,Bool.false_eq_true,↓reduceIte,hn,Solo.mark,length_map,← map_take,
      ← map_drop,flatMap_append,flatMap_map]

theorem layout_primrec (b : Bool) : Primrec (layout D q b) := by
  have hc := Solo.base_primrec.comp (list_length (α := Bool))
  let emit := substitute D q b
  have hs (a : Bool) := dom_bool (fun x => emit (.bit .right x) a)
  exact list_append.comp (list_append.comp (const _)
    (Primrec.ite (Primrec.eq.comp .id (const [])) (const (emit .spent true))
      (list_append.comp (list_flatMap (list_take.comp hc .id) ((hs true).comp snd).to₂)
        (list_flatMap (list_drop.comp hc .id) ((hs false).comp snd).to₂)))) (const _)

theorem payload_primrec : Primrec fun w => payload D (Binary.input q w) := by
  have h : Primrec fun w : Word => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  apply (Primrec.cond h ((layout_primrec D q true).comp list_tail)
    ((layout_primrec D q false).comp list_tail)).of_eq
  intro w
  rw [layout_eq]
  cases w.headD false <;> rfl

end Upstream.Parity.Stacks
