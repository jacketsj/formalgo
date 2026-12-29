import BlockFlow.Applications.Circuit.Local.Prepared
import BlockFlow.Ipm.Nonlinear.CostTable.SaddleProvider
import BlockFlow.Ipm.Nonlinear.CostTable.ExitTest
import BlockFlow.Ipm.Nonlinear.OracleWork.Reference

/-! # Use prepared local circuits in both nonlinear IPM services

For a load-block response, the saddle fiber and the prepared
local circuit share exactly the same coordinate order. The same
measured local reverse pass inhabits the full value-gradient
provider and the single-block saddle gradient oracle. Its charge
is controlled by the original gate count and local arity. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding Gen.Curvature
open BlockFlow.Ipm.Nonlinear Rbcd Rbcd.BlockSolver Ipm.Saddle
open BlockFlow.Ipm.Nonlinear.CostTable

variable {n m J K : Nat} (P : Partition m J K) (N : Network n m) (C : ∀ B,BlockCost P.block B)
    (p : Prepared P.block C)

variable {X : (problem P N C).Coord→ℝ} {y : (problem P N C).Row→ℝ} {st : (problem P N C).Stage}
    {cuts : List (Finset (Fin (n+m)))} {h α mu : ℝ}
    {gC : (Fin J→ℝ)→Fin J→ℝ}
    (hyp : Hyp (problem P N C) X cuts gC h α mu) (hτ : 0 ≤ st.tau)

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
variable {eC : CoordNum (problem P N C)} {eP : CutNum (problem P N C) cuts.length} {eB : BlockNum (problem P N C)}

local notation "sys" => systemWith (I:=problem P N C) X y st gC cuts eC eP eB hyp hτ

/-- The concrete saddle block callback instantiated with the
measured local circuit at that original cost block. -/
noncomputable def circuitBlockMap (B : Fin K) :=
  loadBlockMap (I:=problem P N C) (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ p.valid p.ranks
    p.rank_valid (p.calls id) B

-- Sketch: The local circuit providers satisfy the original
-- LocalSpec. The load-fiber coordinate equivalence then gives
-- the saddle block-map contract for this exact method.
theorem circuitBlockMap_spec {D : ℝ} (hcurv : CurvatureBound D (problem P N C).totalCost) (hg : gC=costGrad (problem P N C).totalCost) (B : Fin K) :
    Arithmetic.FSpec sys (loadBlock (eC := eC) (eP := eP) (eB := eB) (I:=problem P N C) (y:=y) hyp hτ B)
      (circuitBlockMap (eC := eC) (eP := eP) (eB := eB) (y:=y) P N C p hyp hτ B) :=
  loadBlockMap_spec (eC := eC) (eP := eP) (eB := eB) (I:=problem P N C) (y:=y) hyp hτ p.valid p.ranks p.rank_valid _ hcurv hg (Prepared.localSpec P N C p) B

-- Sketch: The shared reverse call's combined fee is controlled
-- by its local width. Substitute that allowance into the actual
-- scaled residual arithmetic for exactly that many coordinates.
theorem circuitBlockMap_within (B : Fin K) (u : Fiber sys (loadBlock (eC := eC) (eP := eP) (eB := eB) (I:=problem P N C) (y:=y) hyp hτ B)→ℝ) (hCost : Nat) :
    (circuitBlockMap (eC := eC) (eP := eP) (eB := eB) (y:=y) P N C p hyp hτ B u).Within (opFee hCost)
      (Oracle.blockFee (width p.layout B) (26*(C B).circuit.size+width p.layout B+8)) :=
  loadBlockMap_within (eC := eC) (eP := eP) (eB := eB) (I:=problem P N C) (y:=y) hyp hτ p.valid p.ranks p.rank_valid _ B u hCost _
    (fun z=>p.calls_accounts id B z hCost)

-- Sketch: The represented block width is its original arity.
-- Therefore the single-block arithmetic uses a price in the
-- original local k bound, independently of the number of groups.
theorem circuitBlockMap_arity (B : Fin K) (u : Fiber sys (loadBlock (eC := eC) (eP := eP) (eB := eB) (I:=problem P N C) (y:=y) hyp hτ B)→ℝ) (hCost k s : Nat)
    (hk : (problem P N C).arity ≤ k) (hs : (C B).circuit.size ≤ s) :
    (circuitBlockMap (eC := eC) (eP := eP) (eB := eB) (y:=y) P N C p hyp hτ B u).Within (opFee hCost)
      (Oracle.blockFee k (26*s+k+8)) := by
  refine (circuitBlockMap_within (y:=y) P N C p hyp hτ B u hCost).mono ?_
  let w := width p.layout B
  have hn : w ≤ k := (width_le_arity (problem P N C) p.valid B).trans hk
  change Oracle.blockFee w (26*(C B).circuit.size+w+8) ≤ _
  unfold Oracle.blockFee
  omega

end BlockFlow.Applications.Circuit.Local
