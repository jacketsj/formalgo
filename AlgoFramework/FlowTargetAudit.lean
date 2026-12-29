import Formalgo.Lib.IR.Compile
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Order.Lattice.Nat

/-!
# Can Layer 1 deliver the time bound used by the max flow branch?

LLM-generated; not checked by a human.

This standalone test uses that branch's graph types and quantifiers, with the problem
relation left arbitrary. It does not assume a max flow implementation exists.
-/

open Formalgo Formalgo.Lib.IR Filter

namespace FlowTargetAudit

def arcs {n : ℕ} (G : Digraph (Fin n)) : Set (Fin n × Fin n) := {a | G.Adj a.1 a.2}

abbrev FlowIn := Σ n, Σ G : Digraph (Fin n), (arcs G → ℕ) × ℕ × ℕ
abbrev FlowOut := Σ n, Σ G : Digraph (Fin n), arcs G → ℕ

-- Use the ordered-pair convention in min-cost-flow's Core/Code.lean, locally only.
section
variable {α β V : Type*}

noncomputable local instance arcLabels [Finite α] [LinearOrder α] {s : Set (α × α)}
    [Inhabited β] [Code (List β) V] : Code (s → β) V :=
  letI : LinearOrder (α × α) := LinearOrder.lift' toLex toLex.injective
  Code.labels

local instance arcCompat [Finite α] [LinearOrder α] {s : Set (α × α)} [Inhabited β]
    [Code (List β) ℕ] [∀ w, Code (List β) (BitVec w)] [WordCodeCompat (List β)] :
    WordCodeCompat (s → β) :=
  letI : LinearOrder (α × α) := LinearOrder.lift' toLex toLex.injective
  WordCodeCompat.labels

private theorem absorb (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ k : ℕ, ∀ᶠ N in atTop, f N ^ k ≤ N) :
    ∀ k : ℕ, ∀ᶠ N in atTop, (C * f N) ^ k ≤ N := by
  intro k
  filter_upwards [hf (k * 2), eventually_ge_atTop (C ^ (k * 2))] with N h1 h2
  have h := Nat.mul_le_mul h2 h1
  rw [← mul_pow, pow_mul, pow_two] at h
  by_contra! he
  exact (Nat.mul_lt_mul_of_lt_of_lt he he).not_ge h

noncomputable def time (f : ℕ → ℕ) : FlowIn → ℕ :=
  fun ⟨n, G, cap, _, _⟩ =>
    (n + (arcs G).ncard + 1) * f (n + (arcs G).ncard + 1) *
      (Nat.log 2 (sSup (Set.range cap)) + 1)

/-- Any source implementation meeting the indicated budgets gives the desired shape
of machine bound, including one logarithm of capacity and a graph-only factor. -/
theorem target_of_source (spec : IOSpec FlowIn FlowOut) (prog : Prog) (hwf : prog.wf)
    (W T : FlowIn → ℕ) (hW : ∀ x, 1 ≤ W x)
    (hp : ∃ C d : ℕ, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d)
    (hex : AlgoIR.Realizes prog spec W T) (f : ℕ → ℕ)
    (hf : ∀ k : ℕ, ∀ᶠ N in atTop, f N ^ k ≤ N) (ht : ∀ x, T x ≤ time f x) :
    ∃ g : ℕ → ℕ, (∀ k : ℕ, ∀ᶠ N in atTop, g N ^ k ≤ N) ∧
      (tdWordRAM [.less, .add, .sub, .mul, .div]).SolvableWithin spec (time g) := by
  let ops : List WordRAM.Operation := [.less, .add, .sub, .mul, .div]
  have hsup := compileNat_supported (compileBlock prog) ops
    (by simp [ops]) (by simp [ops]) (by simp [ops]) (.inr (by simp [ops]))
  obtain ⟨C, hc⟩ := AlgoIR.solvableWithin_of_supported ops prog hsup hwf spec W T
    hW hp hex (time f) ht
  refine ⟨fun N => C * f N, absorb f C hf, ?_⟩
  have he : time (fun N => C * f N) = (fun x => C * time f x) := by
    funext ⟨n, G, cap, a, b⟩
    unfold time
    ring
  rw [he]
  exact hc

end
end FlowTargetAudit
