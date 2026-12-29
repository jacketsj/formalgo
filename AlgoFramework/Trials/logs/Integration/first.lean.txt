import Staging.Jobs
import Staging.Compile
import Staging.Composition
import CompilerLab.Work

open CompilerLab Formalgo Formalgo.Lib.IR

namespace Staging

/-- The source budget counts charged job work. The pass contracts convert it,
together with initial credits, into AlgoIR steps. The conclusion bounds word RAM steps. -/
theorem loop_solvable {O G S P H M Input Output : Type}
    [Code Input ℕ] [Code Output ℕ]
    [∀ w, Code Input (BitVec w)] [∀ w, Code Output (BitVec w)]
    [WordCodeCompat Input] [WordCodeCompat Output]
    (op : O → S → Job S) (test : G → S → Bool) (o : O) (g : G)
    (init : Input → S) (post : Input → S → Prop)
    (fuel work setup W : Input → Nat)
    (spec : IOSpec Input Output) (middle : Input → Model P H M)
    (first : Pass O G P H) (second : Pass P H Stmt Expr) (ps : List Proc)
    (R₁ : Input → S → M → Nat → Prop) (R₂ : Input → M → State → Nat → Prop)
    (k₁ k₂ : Nat)
    (loopProof : ∀ x, (Job.loop (test g) (op o) (fuel x) (init x)).Meets
      (fun u => post x u ∧ test g u = false) (work x))
    (valid₁ : ∀ x, Valid (jobs op test) (middle x) first (R₁ x) k₁)
    (valid₂ : ∀ x, Valid (middle x) (ir ps (W x)) second (R₂ x) k₂)
    (start : ∀ x, composeRelation (R₁ x) (R₂ x) k₂ (init x)
      ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ (setup x))
    (finish : ∀ x u v d, post x u → composeRelation (R₁ x) (R₂ x) k₂ u v d →
      ∃ y, v.inStream = [] ∧ v.outStream = Code.encode (Value := ℕ) y ∧ spec.valid x y)
    (hwf : (assemble ps ((second.comp first).lower (.loop g (.act o)))).wf)
    (hW : ∀ x, 1 ≤ W x)
    (hp : ∃ C d : Nat, ∀ x,
      W x + (k₂ * k₁ * work x + setup x) ≤ C * (inputMetric x + 2) ^ d) :
    ∃ C : Nat, (tdWordRAM (requiredOps
      (assemble ps ((second.comp first).lower (.loop g (.act o)))))).SolvableWithin
      spec (fun x => C * (k₂ * k₁ * work x + setup x)) := by
  refine compile (p := second.comp first) (R := fun x => composeRelation (R₁ x) (R₂ x) k₂)
    ?_ (fun x => (valid₂ x).comp (valid₁ x)) hwf hW hp
  intro x
  obtain ⟨u, n, hr, hu, hn⟩ := lift_loop op test o g (init x) (fuel x) (work x)
    (post x) (loopProof x)
  exact ⟨init x, u, n, setup x, start x, hr,
    Nat.add_le_add_right (Nat.mul_le_mul_left (k₂ * k₁) hn) _, fun v d => finish x u v d hu⟩

end Staging
