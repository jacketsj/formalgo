import CompilerLab.Word
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Validation of sparse reductions

LLM-generated; not checked by a human.

The input is already packed as a list of stored pairs. A packing witness identifies the
distinct coordinates represented by those pairs and certifies that all omitted coordinates
contribute zero. The running time counts the stored records. Constructing the packing from
dense vectors is a separate computation.
-/

namespace CompilerLab.Sparse

open Formalgo
open scoped BigOperators

/-- A result agrees with the finite reduction for every valid sparse layout of the input. -/
def spec (value : ℕ → ℕ → ℕ) : IOSpec Word.Rows ℕ :=
  ⟨fun xs y => ∀ (ι : Type) [Fintype ι] (a b : ι → ℕ) (ids : List ι),
    ids.Nodup → (∀ i, i ∉ ids → value (a i) (b i) = 0) →
    xs = ids.map (fun i => (a i, b i)) → y = ∑ i, value (a i) (b i)⟩

private theorem reduce_packed {ι : Type} [DecidableEq ι] (e : Term Arith)
    (a b : ι → ℕ) (ids : List ι) (hids : ids.Nodup) (z : ℕ) :
    reduce e Arith.eval (· + ·) z (ids.map (fun i => (a i, b i))) =
      z + ∑ i ∈ ids.toFinset, Word.value e (a i) (b i) := by
  induction ids generalizing z with
  | nil => simp [reduce]
  | cons i rest ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hids
    have hfin : i ∉ rest.toFinset := by simpa using hnot
    change reduce e Arith.eval (· + ·) (z + Word.value e (a i) (b i))
      (rest.map (fun i => (a i, b i))) = _
    simp only [ih hrest, List.toFinset_cons, Finset.sum_insert hfin, Nat.add_assoc]

/-- The row-reduction specification implies the finite reduction for a sparse layout. -/
theorem refines (e : Term Arith) {xs : Word.Rows} {y : ℕ} (h : (Word.spec e).valid xs y) :
    (spec (Word.value e)).valid xs y := by
  intro ι _ a b ids hids hzero hpacked
  classical
  change y = reduce e Arith.eval (· + ·) 0 xs at h
  rw [h, hpacked, reduce_packed e a b ids hids, Nat.zero_add]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i (by simpa using hi))

/-- A consequence of the output specification preserves the same program and time bound. -/
theorem solvableWithin_consequence {Instruction Memory Address Value : ℕ → Type*}
    {Input Output : Type*}
    [Code Input ℕ] [∀ w, TapeMemory (Memory w) (Address w) (Value w)]
    [∀ w, NatCast (Address w)] [∀ w, DecidableEq (Address w)]
    [∀ w, Inhabited (Value w)] [∀ w, Code ℕ (Value w)] [∀ w, Code Input (Value w)]
    [∀ w, Code Output (Value w)] {machine : TDMachine Instruction Memory}
    {source target : IOSpec Input Output} {time : Input → ℕ}
    (h : machine.SolvableWithin source time)
    (hvalid : ∀ input output, source.valid input output → target.valid input output) :
    machine.SolvableWithin target time := by
  obtain ⟨PC, hPC, width, program, scale, hsolves, htime⟩ := h
  refine ⟨PC, hPC, width, program, scale, ?_, htime⟩
  intro input
  obtain ⟨output, hout, hsource⟩ := hsolves input
  exact ⟨output, hout, hvalid input output hsource⟩

/-- A supported sparse reduction is linear in the number of stored records. -/
theorem linear (e : Term Arith) :
    ∃ C : ℕ, (tdWordRAM (Word.target e)).SolvableWithin (spec (Word.value e))
      (fun xs => C * (xs.length + 1)) := by
  obtain ⟨C, hC⟩ := Word.linear e
  exact ⟨C, solvableWithin_consequence hC (fun _ _ h => refines e h)⟩

/-- Sparse packing with all omitted products zero represents the full dot product. -/
abbrev dotSpec : IOSpec Word.Rows ℕ := spec (· * ·)

theorem dot_refines {xs : Word.Rows} {y : ℕ} (h : (Word.spec dot).valid xs y) :
    dotSpec.valid xs y :=
  refines dot h

/-- Dot product on packed rows takes time linear in their length. -/
theorem linear_dot :
    ∃ C : ℕ, (tdWordRAM (Word.target dot)).SolvableWithin dotSpec
      (fun xs => C * (xs.length + 1)) :=
  linear dot

end CompilerLab.Sparse
