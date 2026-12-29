import BlockFlow.Algo.ScalarFlow
import BlockFlow.MaxFlow.Bridge.FullMeasureBounds

/-!
# Fully measured scalar maximum flow

Every hierarchy, settings, generated ticket, live numerical
refinement, rounded-grid boundary and adaptive stage/search wrapper
retains its full recorded structural allowance along the executed
reply path. The compiled front, seed and final-return kernels are
the same certified entry points. Erasing the meter recovers the
existing scalar and binary method and its success law.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver
open scoped ENNReal

variable (P : Input)

/-- Public scalar and binary method that retains the complete
structural meter. -/
def fullMeasuredScalarM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    Method (Services.Reply V) (Charged Return.Output) :=
  fullMeasuredInstalledM stages a hCost k g

/-- Public scalar and binary method with the same fully measured
implementation and its final structural meter erased. -/
def fullScalarM {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    Method (Services.Reply V) Return.Output :=
  Charged.value <$> fullMeasuredScalarM a hCost k g

-- Sketch: Equality of the installed method is obtained by erasing
-- the full recorded charge and the eager graph implementation.
theorem fullScalarM_eq {V : Type} [Inhabited V] (a hCost k : ℕ) (g : Check.Graph) :
    fullScalarM (V := V) a hCost k g = scalarM a hCost k g := by
  unfold fullScalarM fullMeasuredScalarM scalarM hierarchyM
  rw [fullMeasuredInstalledM_value, withEagerHierarchy_eq]

/-- Exact scalar and binary law of the complete measured implementation. -/
noncomputable def fullScalarLaw (a hCost k : ℕ) :=
  ((fullScalarM a hCost k (Check.graph P)).interpret Services.exactService).map (Return.result P)

-- Sketch: The methods' request trees and returned values coincide.
theorem fullScalarLaw_eq (a hCost k : ℕ) :
    P.fullScalarLaw a hCost k = P.scalarLaw a hCost k := by
  unfold fullScalarLaw scalarLaw
  rw [fullScalarM_eq]

-- Sketch: Every terminal proposal passes the original sound return
-- gate, independently of the scalar and binary replies.
theorem fullScalarM_sound {V : Type} [Inhabited V] (a hCost k : ℕ) :
    (fullScalarM (V := V) a hCost k (Check.graph P)).Ensures fun y =>
      ∀ o, Return.result P y = some o → P.MaxFlowSolved o := by
  rw [fullScalarM_eq]
  exact P.scalarM_sound a hCost k

-- Sketch: The actual measured driver uses the verified stages.
-- Specialize its complete structural bound to those functions.
theorem fullMeasuredScalarM_work (a k : ℕ) :
    ∃ C d : ℕ, ∀ {V : Type} [Inhabited V] (hCost : ℕ) (hc : 1 ≤ hCost) (P : Input),
      (fullMeasuredScalarM (V := V) a hCost k (Check.graph P)).Ensures (fun out =>
        out.cost ≤ C * (P.m + 1) * P.inputBits ^ d) := by
  obtain ⟨C, d, h⟩ := fullMeasuredInstalledM_bound a k
  exact ⟨C, d, fun hCost hc P => h hCost hc stages stages_valid P⟩

-- Sketch: Use the already certified choice of k and its scalar
-- bound. Enlarge the scalar and structural monomials to a common
-- degree and coefficient, preserving the exact success law.
theorem full_scalar_flow (a hCost : ℕ) (hc : 1 ≤ hCost) :
    ∃ k C d : ℕ, ∀ P : Input,
      (∀ {V : Type} [Inhabited V],
        (fullScalarM (V := V) a hCost k (Check.graph P)).Ensures fun y =>
          ∀ o, Return.result P y = some o → P.MaxFlowSolved o) ∧
      (∀ {V : Type} [Inhabited V],
        (fullMeasuredScalarM (V := V) a hCost k (Check.graph P)).Within (Services.fee hCost)
          (C * (P.m + 1) * P.inputBits ^ d)) ∧
      (∀ {V : Type} [Inhabited V],
        (fullMeasuredScalarM (V := V) a hCost k (Check.graph P)).Ensures fun out =>
          out.cost ≤ C * (P.m + 1) * P.inputBits ^ d) ∧
      Almost (P.fullScalarLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  obtain ⟨k, C₁, d₁, hs⟩ := scalar_flow a hCost
  obtain ⟨C₂, d₂, hw⟩ := fullMeasuredScalarM_work a k
  refine ⟨k, C₁ + C₂, max d₁ d₂, ?_⟩
  intro P
  have he : 1 ≤ P.inputBits := by unfold inputBits; omega
  have hm₁ : C₁ * (P.m + 1) * P.inputBits ^ d₁ ≤
      (C₁ + C₂) * (P.m + 1) * P.inputBits ^ max d₁ d₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (Nat.pow_le_pow_right he (le_max_left _ _))
  have hm₂ : C₂ * (P.m + 1) * P.inputBits ^ d₂ ≤
      (C₁ + C₂) * (P.m + 1) * P.inputBits ^ max d₁ d₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (Nat.pow_le_pow_right he (le_max_right _ _))
  refine ⟨P.fullScalarM_sound a hCost k, ?_, ?_, ?_⟩
  · intro V _
    rw [← Method.within_map_iff _ Charged.value]
    change (fullScalarM (V := V) a hCost k (Check.graph P)).Within _ _
    rw [fullScalarM_eq]
    exact (hs P).2.1.mono hm₁
  · exact (hw hCost hc P).weaken fun _ h => h.trans hm₂
  · rw [fullScalarLaw_eq]
    exact (hs P).2.2

end BlockFlow.MaxFlow.Input
