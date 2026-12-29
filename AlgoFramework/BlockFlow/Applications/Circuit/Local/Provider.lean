import BlockFlow.Applications.Circuit.Local.Table
import BlockFlow.Applications.Circuit.Reverse.Service
import BlockFlow.Applications.Circuit.Flow
import BlockFlow.Ipm.Nonlinear.CostTable.Service

/-! # Local circuit value and gradient providers

The actual reverse pass is applied to each stored localized
circuit. Its input and input-adjoint arrays have the row's true
width. These local callbacks compose with the sparse full cost
table and also serve as single-block gradient providers. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding Gen.Curvature
open BlockFlow.Ipm.Nonlinear.CostTable

variable {J K : Nat} {L : Layout J K} {key : Fin J→Fin K} {V : Type}

/-- One local value-gradient call on the already prepared circuit. -/
def calls (T : Table L) (literal : ℝ→V) : Calls L V :=
  fun B u=>Reverse.valueGradientCountedM (T.get B) literal u

/-- The same local callback projected to the gradient requested
by the single-block saddle oracle; its width remains local. -/
def gradientCall (T : Table L) (B : Fin K) (literal : ℝ→V)
    (u : Fin (width L B)→V) : Method (OpRet V) (Fin (width L B)→V) :=
  (fun z=>vectorFn z.2) <$> Reverse.valueGradientM (T.get B) literal u

theorem gradientCall_within (T : Table L) (B : Fin K) (literal : ℝ→V)
    (u : Fin (width L B)→V) (hCost : Nat) :
    (gradientCall T B literal u).Within (opFee hCost) (6*(T.get B).size+2) :=
  (Reverse.valueGradientM_work (T.get B) literal u hCost).map _

-- Sketch: The actual reverse provider charges its local
-- input-gradient table, so the bound uses width B instead of J.
theorem calls_accounts (T : Table L) (literal : ℝ→V) (B : Fin K) (u : Fin (width L B)→V) (hCost : Nat) :
    (calls T literal B u).Accounts (opFee hCost)
      (fun r t=>r.cost+t ≤ 26*(T.get B).size+width L B+8) :=
  Reverse.valueGradientCounted_work (T.get B) literal u hCost

variable {n m : Nat} (P : Partition m J K) (N : Network n m) (C : ∀ B,BlockCost P.block B)
    (h : Valid L P.block) (ranks : Vector Nat J) (hr : RankRep L ranks)

-- Sketch: Localization preserves the original value function
-- on the local dummy extension. Safety and reverse-mode exactness
-- give its exact local gradient on positive local loads.
theorem calls_spec :
    LocalSpec (problem P N C) h ranks hr (calls (tablePlan h ranks hr C).value id) := by
  intro B u hu
  let c := (tablePlan h ranks hr C).value.get B
  have he := tablePlan_get h ranks hr C B
  have hs : c.SafeAtZero := by
    change ((tablePlan h ranks hr C).value.get B).SafeAtZero
    rw [he]
    exact localize_safe h ranks hr B (C B)
  have hfun : c.cost=localCost (problem P N C) h ranks hr B := by
    funext z
    change ((tablePlan h ranks hr C).value.get B).cost z = _
    rw [he,localize_value]
    rfl
  have hc := Reverse.valueGradientM_correct c hs hu
  change let out := (evalExact (Reverse.valueGradientCountedM c id u)).value
    out.1=localCost (problem P N C) h ranks hr B u ∧
      ∀ l,vectorFn out.2 l=costGrad (localCost (problem P N C) h ranks hr B) u l
  rw [Reverse.valueGradientCounted_exact]
  exact ⟨hc.1.trans (congrFun hfun u),fun l=>(hc.2 l).trans (congrArg (fun f=>costGrad f u l) hfun)⟩

-- Sketch: Each original block's verified local reverse call has
-- exact semantics. The full sparse provider sums the value and
-- disjointly scatters its local gradient at the positive point.
theorem fullM_correct_circuit (x : Fin J→ℝ) (hx : ∀ j,0 < x j) :
    evalExact (fullM L (calls (tablePlan h ranks hr C).value id) x)=
      ((problem P N C).totalCost x,costGrad (problem P N C).totalCost x) := by
  exact fullM_correct (problem P N C) h ranks hr _ (calls_spec P N C h ranks hr) x hx
    ((has_gradient P N C x hx).differentiableAt)

end BlockFlow.Applications.Circuit.Local
