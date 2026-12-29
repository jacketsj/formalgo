import Engine.Recode
import MachineKit.Domain

/-! A representation change can occur at both public boundaries. Recoding
transfers the mathematical proof on encoded inputs, while the domain codes
retain the original public input and output types. -/
namespace Engine.Kernel.Recode
variable {A B X Y D : Type} {p : Kernel A B} {q : Kernel X Y}

/-- A total mathematical specification supplies a specification on the
input domain and the image of the output encoding. -/
theorem represent (a : Domain A X) (b : Domain B Y) (h : Recode a.encode b.encode p q)
    {spec : A → B → Prop} {time : A → Nat} (s : p.Solves spec time) :
    q.SolvesOn a (fun x y => ∃ r, y = b.encode r ∧ spec x r) (fun x => time (a.decode x)) := by
  intro x
  change q.Meets (a.encode x) (fun y => ∃ r, y = b.encode r ∧ spec x r)
    (time (a.decode (a.encode x)))
  rw [a.left]
  exact h.meets (s x) (fun r hr => ⟨r, rfl, hr⟩)

/-- A further representation change of an already restricted input
composes the two input domains. -/
theorem representOn (a : Domain A X) (b : Domain B Y) (h : Recode a.encode b.encode p q)
    {d : Domain D A} {spec : D → B → Prop} {time : A → Nat} (s : p.SolvesOn d spec time) :
    q.SolvesOn (d.comp a) (fun x y => ∃ r, y = b.encode r ∧ spec x r)
      (fun x => time (a.decode x)) := by
  intro x
  change q.Meets (a.encode (d.encode x)) (fun y => ∃ r, y = b.encode r ∧ spec x r)
    (time (a.decode (a.encode (d.encode x))))
  rw [a.left]
  exact h.meets (s x) (fun r hr => ⟨r, rfl, hr⟩)

/-- Internal recoding with identical public values preserves the whole
specification and its budget. -/
theorem inside {q : Kernel A B} (h : Recode id id p q) {spec : A → B → Prop} {time : A → Nat}
    (s : p.Solves spec time) : q.Solves spec time :=
  h.solves_id s (fun _ _ hr => hr)

theorem insideOn {q : Kernel A B} (h : Recode id id p q) {d : Domain D A}
    {spec : D → B → Prop} {time : A → Nat} (s : p.SolvesOn d spec time) :
    q.SolvesOn d spec time :=
  fun x => h.meets (s x) (fun _ hr => hr)

end Engine.Kernel.Recode

namespace MachineKit.Portable
open Engine Formalgo Formalgo.Lib.IR
variable {A B X Y : Type} [Code X Nat] [Code Y Nat]

/-- The encoded output of the certificate is known to correspond to a
mathematical result. With the output domain code, the very same stream
encodes that result and the input metric and work bound stay identical. -/
theorem Certificate.represented (a : Domain A X) (b : Domain B Y)
    {p : Prog} {spec : A → B → Prop} {budget : A → Nat}
    (cert : @Certificate A Y (a.code Nat) _ p ⟨fun x y => ∃ r, y = b.encode r ∧ spec x r⟩ budget) :
    @Certificate A B (a.code Nat) (b.code Nat) p ⟨spec⟩ budget := by
  letI : Code A Nat := a.code Nat
  letI : Code B Nat := b.code Nat
  obtain ⟨W, T, factor, pos, growth, run, le⟩ := cert.proof
  refine ⟨cert.formed, W, T, factor, pos, growth, ?_, le⟩
  intro x
  obtain ⟨y, st, k, hr, hk, hi, ho, valid⟩ := run x
  obtain ⟨r, rfl, hs⟩ := valid
  exact ⟨r, st, k, hr, hk, hi, ho, hs⟩

/-- Recover the mathematical time bound after recoding the input. The
encoded input length is precisely the length of the new domain code. -/
theorem Certificate.representedTime (a : Domain A X) (b : Domain B Y) (time : A → Nat)
    {p : Prog} {spec : A → B → Prop}
    (cert : @Certificate A Y (a.code Nat) _ p ⟨fun x y => ∃ r, y = b.encode r ∧ spec x r⟩
      (fun x => Control.total (fun z => time (a.decode z)) (a.encode x))) :
    @Certificate A B (a.code Nat) (b.code Nat) p ⟨spec⟩ (@Control.total A (a.code Nat) time) := by
  have eq : (fun x => Control.total (fun z => time (a.decode z)) (a.encode x)) =
      @Control.total A (a.code Nat) time := by
    funext x
    change time (a.decode (a.encode x)) + (Code.encode (Value := Nat) (a.encode x)).length + 1 =
      time x + (Code.encode (Value := Nat) (a.encode x)).length + 1
    rw [a.left]
  rw [← eq]
  exact Certificate.represented a b cert

/-- Recover the time on the public domain before the additional recoding. -/
theorem Certificate.representedTimeOn {D : Type} (d : Domain D A) (a : Domain A X)
    (b : Domain B Y) (time : A → Nat) {p : Prog} {spec : D → B → Prop}
    (cert : @Certificate D Y ((d.comp a).code Nat) _ p ⟨fun x y => ∃ r, y = b.encode r ∧ spec x r⟩
      (fun x => Control.total (fun z => time (a.decode z)) ((d.comp a).encode x))) :
    @Certificate D B ((d.comp a).code Nat) (b.code Nat) p ⟨spec⟩
      (fun x => @Control.total A (a.code Nat) time (d.encode x)) := by
  have eq : (fun x => Control.total (fun z => time (a.decode z)) ((d.comp a).encode x)) =
      (fun x => @Control.total A (a.code Nat) time (d.encode x)) := by
    funext x
    change time (a.decode (a.encode (d.encode x))) +
        (Code.encode (Value := Nat) (a.encode (d.encode x))).length + 1 =
      time (d.encode x) + (Code.encode (Value := Nat) (a.encode (d.encode x))).length + 1
    rw [a.left]
  rw [← eq]
  exact Certificate.represented (d.comp a) b cert

end MachineKit.Portable

namespace Engine.Domain
open Formalgo Formalgo.Lib.IR
variable {A B X Y : Type} [Code X Nat] [Code Y Nat]
    [∀ w, Code X (BitVec w)] [∀ w, Code Y (BitVec w)] [WordCodeCompat X] [WordCodeCompat Y]
    [MachineKit.Framed.Decodes X] [MachineKit.Framed.Decodes Y]

/-- Use the chosen input and output domain codes explicitly at every target,
without requiring any global coding instance for the public types. -/
theorem representedAll (a : Domain A X) (b : Domain B Y)
    {p : Prog} {spec : IOSpec A B} {budget : A → Nat}
    (cert : @MachineKit.Portable.Certificate A B (a.code Nat) (b.code Nat) p spec budget)
    (exactOps : ∀ d l r, NatInstr.bin .div d l r ∉ MachineKit.Portable.flat p) :
    @MachineKit.Portable.Solves A B (a.code Nat) (b.code Nat)
      (fun w => a.code (BitVec w)) (fun w => b.code (BitVec w)) spec budget := by
  letI : Code A Nat := a.code Nat
  letI : Code B Nat := b.code Nat
  letI : ∀ w, Code A (BitVec w) := fun w => a.code (BitVec w)
  letI : ∀ w, Code B (BitVec w) := fun w => b.code (BitVec w)
  letI : WordCodeCompat A := a.wordCompat
  letI : WordCodeCompat B := b.wordCompat
  letI : MachineKit.Framed.Decodes A := a.decodes
  letI : MachineKit.Framed.Decodes B := b.decodes
  exact cert.all exactOps

end Engine.Domain
