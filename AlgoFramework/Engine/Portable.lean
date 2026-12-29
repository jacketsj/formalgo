import MachineKit.Dispatch
import Engine.Automatic
import Engine.ProtocolCompiler
import Engine.StateCertificate
import Engine.AccessMap
import Engine.TraverseCompiler

/-! Select a source frontend once and publish the same public guarantee
on each exact target. No problem-specific registrations are needed. -/
namespace Engine
open Formalgo Formalgo.Lib.IR MachineKit.Portable

certificate_for Access.Tree.linear use Access.Tree.certificate
certificate_for Access.Tree.linearAs use Access.Tree.certificateAs
certificate_for Access.View.linear use Access.View.certificate
certificate_for Access.Traversal.compileAs use Access.Traversal.certificateAs
certificate_for Access.Traversal.compileLinear use Access.Traversal.certificateLinear
certificate_for Access.Traversal.inferred use Access.Traversal.certificateInferred
certificate_for Access.Offline.compiled use Access.Offline.certificate
certificate_for ruleCompiled use ruleCertificate
certificate_for sweepCompiled use sweepCertificate
certificate_for compileStream use streamCertificate

@[certificate_lift] theorem Source.certificate {I O : Type} [Code I Nat] [Code O Nat]
    {src : Source} {goal : IOSpec I O} {budget : I → Nat} (h : src.Solves goal budget) :
    Certificate src.code goal budget := by
  obtain ⟨d, run⟩ := h
  let cap := fun x : I => (inputMetric x + 2) ^ d
  refine ⟨src.formed, cap, fun x => min (budget x) (cap x), 1,
    fun _ => Nat.one_le_pow d _ (by omega), ⟨2, d, ?_⟩, ?_, ?_⟩
  · intro x
    change cap x + min (budget x) (cap x) ≤ 2 * cap x
    omega
  · intro x
    obtain ⟨y, k, _, hr, hk, hy⟩ := run x
    obtain ⟨st, he, hi, ho⟩ := execute_sound hr
    exact ⟨y, st, k, he, hk, hi, ho, hy⟩
  · intro x
    rw [Nat.one_mul]
    exact min_le_left _ _

namespace Registers
variable {a : Iteration Pair Nat}
    [Scalar a.test] [Scalar (fun x => (a.next x).1)] [Scalar (fun x => (a.next x).2)]
    [Scalar a.result] {goal : IOSpec Pair Nat} {budget : Pair → Nat} [Small budget]

@[certificate_lift] theorem certificate (h : a.Solves goal budget) :
    Certificate (code a) goal (fun x => budget x + 1) :=
  ⟨wf a, _, _, 4, fun _ => by omega, bounded budget, realizes a h, fun _ => le_rfl⟩

@[certificate_lift] theorem batchCertificate (h : Batched a goal budget) :
    Certificate (Batch.code a) (Batch.each goal) (Batch.cost budget) :=
  ⟨Batch.wf a, _, _, 6, fun _ => by omega, Batch.bounded budget,
    Batch.realizes a h.single, fun _ => le_rfl⟩

end Registers
end Engine

namespace MachineKit
open Formalgo Formalgo.Lib.IR Portable

theorem Rule.certificate (r : Rule) (f : Update) (h : r.eval = f) :
    Certificate r.program (spec f) length := by
  subst f
  exact ⟨r.wellFormed, cap r.degree, time r.cost, r.cost + 10,
    fun _ => by unfold cap; omega, polynomial r.degree r.cost, r.realizes, fun _ => le_rfl⟩

theorem rowCertificate (e : CompilerLab.Term CompilerLab.Arith) :
    Certificate (CompilerLab.NatStream.prog (CompilerLab.Word.lower e))
      (CompilerLab.Word.spec e) (fun xs => xs.length + 1) :=
  ⟨CompilerLab.NatStream.wf _ (CompilerLab.Word.slots e),
    CompilerLab.Word.cap e, CompilerLab.Word.time, 5,
    fun _ => by unfold CompilerLab.Word.cap; omega, CompilerLab.Word.polynomial e,
    CompilerLab.Word.realizes e, fun _ => le_rfl⟩

theorem sparseCertificate (e : CompilerLab.Term CompilerLab.Arith) :
    Certificate (CompilerLab.NatStream.prog (CompilerLab.Word.lower e))
      (CompilerLab.Sparse.spec (CompilerLab.Word.value e)) (fun xs => xs.length + 1) :=
  (rowCertificate e).refine fun _ _ => CompilerLab.Sparse.refines e

open Lean Meta

@[certificate_frontend MachineKit.spec]
def compileUpdate : Frontend := fun s => do
  let (r, eq) ← reflectProvedUpdate s.appArg!
  return mkApp3 (mkConst ``Rule.certificate) r s.appArg! eq

private def rowProof (name : Name) : Frontend := fun s => do
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let e ← quotePair x y (mkApp2 s.appArg! x y)
    return mkApp (mkConst name) e

@[certificate_frontend MachineKit.rows]
def compileRows : Frontend := rowProof ``rowCertificate

@[certificate_frontend CompilerLab.Sparse.spec]
def compileSparse : Frontend := rowProof ``sparseCertificate

end MachineKit

macro "build_all " n:ident " from " h:term " using " d:term : command =>
  `(build_all $n from apply_method% $h using $d)
