import Engine.Domain
import MachineKit.Entry
import MachineKit.Recode

/-! A domain encoding supplies a loader and a public tape code on the
mathematical input type. Only those encoded inputs for which the source
proof is stated need to be handled by the compiled kernel. -/
namespace Engine.Domain
open Formalgo Formalgo.Lib.IR MachineKit.Control
variable {A X : Type}

/-- Use the representation's encoding and recover the mathematical input
with the chosen left inverse. -/
@[implicit_reducible] def code (d : Domain A X) (V : Type) [Code X V] : Code A V where
  encode x := Code.encode (d.encode x)
  decode stream :=
    let x := Code.decode (α := X) stream
    (d.decode x.1, x.2)

@[implicit_reducible] def layout (d : Domain A X) [Layout X] : Layout A := Layout.via d.encode

/-- A domain loader reads exactly the underlying representation's words
and establishes the mathematical state's layout through the input view. -/
@[implicit_reducible] def loader (d : Domain A X) [Layout X] [Code X Nat] [r : Loader X] :
    @Loader A d.layout (d.code Nat) := by
  letI : Layout A := d.layout
  letI : Code A Nat := d.code Nat
  exact
    { read := r.read
      formed := r.formed
      factor := r.factor
      reserve := r.reserve
      sound := by
        intro W b x st rest hw hreserve hs hp hi hf
        exact r.sound (x := d.encode x) hw hreserve hs hp hi hf }

/-- Prefix decoding by the representation recovers the mathematical input
and the same untouched stream tail. -/
theorem roundTrip (d : Domain A X) [Code X Nat] [MachineKit.Framed.RoundTrip X] :
    @MachineKit.Framed.RoundTrip A (d.code Nat) := by
  letI : Code A Nat := d.code Nat
  constructor
  intro x rest
  have hr := MachineKit.Framed.RoundTrip.decode_prepend (A := X) (d.encode x) rest
  change (d.decode (Code.decode (α := X) (prependStream (Code.encode (d.encode x)) rest)).1,
    (Code.decode (α := X) (prependStream (Code.encode (d.encode x)) rest)).2) = (x, rest)
  rw [hr, d.left]

theorem decodes (d : Domain A X) [Code X Nat] [MachineKit.Framed.Decodes X] :
    @MachineKit.Framed.Decodes A (d.code Nat) := by
  letI : Code A Nat := d.code Nat
  constructor
  intro x stream hprefix
  have hr := MachineKit.Framed.Decodes.decode_prefix (A := X) (d.encode x) stream hprefix
  change d.decode (Code.decode (α := X) stream).1 = x
  rw [hr, d.left]

/-- Compatibility with the word code is inherited from the representation
at every word width; the same left inverse handles decoding. -/
theorem wordCompat (d : Domain A X) [Code X Nat] [∀ w, Code X (BitVec w)] [WordCodeCompat X] :
    @WordCodeCompat A (d.code Nat) (fun w => d.code (BitVec w)) := by
  letI : Code A Nat := d.code Nat
  letI : ∀ w, Code A (BitVec w) := fun w => d.code (BitVec w)
  constructor
  · intro w x hw hf
    exact WordCodeCompat.encode_eq (α := X) w (d.encode x) hw hf
  · intro w x rest hw hf
    have hr := WordCodeCompat.decode_prepend (α := X) w (d.encode x) rest hw hf
    change (d.decode (Code.decode (α := X) (prependStream (Code.encode (d.encode x)) rest)).1,
      (Code.decode (α := X) (prependStream (Code.encode (d.encode x)) rest)).2) = (x, rest)
    rw [hr, d.left]

/-- The encoding uses the identical input metric on the domain and its
representation, so growth transfers along the encoding. -/
theorem growth (d : Domain A X) [Code X Nat] (budget : X → Nat) [Growth budget] :
    @Growth A (d.code Nat) (fun x => budget (d.encode x)) := by
  letI : Code A Nat := d.code Nat
  exact Growth.comp budget d.encode (fun _ => le_rfl)

/-- Publish a domain certificate at the three portable targets with its
explicit input codes. No global typeclass instance for the domain is needed. -/
theorem certificateAll {B : Type} [Code X Nat] [Code B Nat]
    [∀ w, Code X (BitVec w)] [∀ w, Code B (BitVec w)] [WordCodeCompat X] [WordCodeCompat B]
    [MachineKit.Framed.Decodes X] [MachineKit.Framed.Decodes B]
    {p : Prog} {spec : IOSpec A B} {budget : A → Nat} (d : Domain A X)
    (cert : @MachineKit.Portable.Certificate A B (d.code Nat) _ p spec budget)
    (exactOps : ∀ a b c, NatInstr.bin .div a b c ∉ MachineKit.Portable.flat p) :
    @MachineKit.Portable.Solves A B (d.code Nat) _ (fun w => d.code (BitVec w)) _ spec budget := by
  letI : Code A Nat := d.code Nat
  letI : ∀ w, Code A (BitVec w) := fun w => d.code (BitVec w)
  letI : WordCodeCompat A := d.wordCompat
  letI : MachineKit.Framed.Decodes A := d.decodes
  exact cert.all exactOps

end Engine.Domain

namespace MachineKit.Control
open Engine Formalgo Formalgo.Lib.IR

variable {A X B C : Type} [Layout X] [Layout B] {p : Kernel X B} {limit : Nat}

/-- A pass on the encoded input is a pass on the mathematical input with
exactly the same statement, work factor, and growth envelope. -/
def Pass.onDomain (c : Pass p limit) (d : Domain A X) :
    @Pass A B d.layout _ (p.onDomain d) limit := by
  letI : Layout A := d.layout
  exact
    { stmt := c.stmt
      formed := c.formed
      factor := c.factor
      range := c.range
      sound := by
        intro W x y k st hr hs
        exact c.sound hr ((Layout.Agrees.via d.encode).resident_iff.mpr hs) }

/-- An observation of a represented value can be used directly on its
domain view, preserving the mathematical resident state. -/
def Output.onDomain {f : X → C} [Formalgo.Code C Nat] (w : Output limit f) (d : Domain A X) :
    @Output A C d.layout _ limit (fun x => f (d.encode x)) := by
  letI : Layout A := d.layout
  exact
    { stmt := w.stmt
      formed := w.formed
      factor := w.factor
      sound := by
        intro W x st hr
        have hview := Layout.Agrees.via d.encode
        obtain ⟨out, k, he, hc, hi, ho, hs⟩ := w.sound (hview.resident_iff.mpr hr)
        exact ⟨out, k, he, hc, hi, ho, hview.resident_iff.mp hs⟩ }

variable [Formalgo.Code X Nat] [Loader X] [Formalgo.Code C Nat] {f : B → C}
  {goal : A → C → Prop} {budget : X → Nat} [Growth budget]

/-- The ordinary entry theorem proves exactly the domain specification.
The loader, program and budget use the same underlying encoding. -/
theorem Pass.observeDomain (c : Pass p limit) (d : Domain A X) (w : Output limit f)
    (h : p.SolvesOn d (fun x y => goal x (f y)) budget) :
    @MachineKit.Portable.Certificate A C (d.code Nat) _ (c.emit w) ⟨goal⟩
      (fun x => total budget (d.encode x)) := by
  letI : Layout A := d.layout
  letI : Formalgo.Code A Nat := d.code Nat
  letI : Loader A := d.loader
  letI : Growth (fun x : A => budget (d.encode x)) := d.growth budget
  exact (c.onDomain d).observe w h.solves

/-- Observe the final public projection, retaining the restricted input
domain rather than requiring a proof for every encoded value. -/
theorem Pass.mapDomainCertificate (c : Pass p limit) (d : Domain A X) (w : Output limit f)
    (h : (p.map f).SolvesOn d goal budget) :
    @MachineKit.Portable.Certificate A C (d.code Nat) _ (c.emit w) ⟨goal⟩
      (fun x => total budget (d.encode x)) := by
  have hs : ((p.onDomain d).map f).Solves goal (fun x => budget (d.encode x)) := h.solves
  exact c.observeDomain d w hs.beforeMap

/-- Compute a final value while the working storage is still available,
then write that value alone. -/
theorem Pass.returningDomain [Layout C] [Writer C] (d : Domain A X)
    (h : (p.map f).SolvesOn d goal budget)
    (c : Pass (p.thenDo (.act (fun x => (x, f x)))) limit) :
    @MachineKit.Portable.Certificate A C (d.code Nat) _
      (c.emit (Field.root (B × C) limit).snd.output) ⟨goal⟩
      (fun x => total budget (d.encode x)) := by
  letI : Layout A := d.layout
  letI : Formalgo.Code A Nat := d.code Nat
  letI : Loader A := d.loader
  letI : Growth (fun x : A => budget (d.encode x)) := d.growth budget
  have hs : ((p.onDomain d).map f).Solves goal (fun x => budget (d.encode x)) := h.solves
  let impl : Pass ((p.onDomain d).thenDo (.act (fun x => (x, f x)))) limit := c.onDomain d
  exact Pass.returning hs impl

variable [Formalgo.Code B Nat] [Writer B] {spec : A → B → Prop}

/-- When the implementation's final state is itself the public output,
use the ordinary result writer. -/
theorem Pass.domainCertificate (c : Pass p limit) (d : Domain A X)
    (h : p.SolvesOn d spec budget) :
    @MachineKit.Portable.Certificate A B (d.code Nat) _ c.program ⟨spec⟩
      (fun x => total budget (d.encode x)) :=
  c.observeDomain d (Field.root B limit).output h

end MachineKit.Control
