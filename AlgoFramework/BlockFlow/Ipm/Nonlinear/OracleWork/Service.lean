import BlockFlow.Ipm.Nonlinear.OracleWork.Bounds

/-! # Actual priced block-response service

Compose the prepared block map with the rounded ellipsoid service.
The result exposes just the selected fiber (or exhaustion), so the
operation count concerns a local response. A full original vector
is obtained by the usual local replacement of its fiber. -/
namespace BlockFlow.Ipm.Nonlinear.OracleWork
open Engine BlockFlow.Spec Oracle Rbcd Rbcd.BlockSolver
open Rbcd.BlockSolver.Arithmetic Rbcd.Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {k' : Nat} {V : Type}

/-- A response is returned in local fiber coordinates. The old
vector is preserved by the caller off that fiber. -/
def responseM [Inhabited V] (axis : Layout S i) (index : Fiber S i≃Fin k')
    (lo : Fiber S i→V) (d : Data V k') (cost : CostCall V k') (rate : V) (rhs : Fiber S i→V)
    (R ω : V) (B : Nat) : Method (OpRet V) (Option (Fiber S i→V)) := do
  let out ← serviceM axis lo (blockMapM index d cost) rate rhs R ω B (B+B)
  pure (out.1.map (fun a c=>a (axis (.inr c))))

-- Sketch: The solver axes include exactly the two padding
-- coordinates in addition to the selected fiber.
theorem layout_dim (index : Fiber S i≃Fin k') : dim S i=k'+2 := by
  have hc : Fintype.card (Fiber S i)=k' := by simpa using Fintype.card_congr index
  simp [dim,Axis,hc,Nat.add_comm]

-- Sketch: Substitute the actual block-map work into the complete
-- rounded solver work, then bound its padded dimension and dyadic
-- schedule by the common arity and bit allowances. Extracting the
-- selected fiber of the returned vector makes no scalar requests.
theorem responseM_within [Inhabited V] (axis : Layout S i) (index : Fiber S i≃Fin k')
    (lo : Fiber S i→V) (d : Data V k') (cost : CostCall V k') (rate : V) (rhs : Fiber S i→V)
    (R ω : V) (B k b₀ hCost T : Nat) (hk : 1 ≤ k) (hlocal : k' ≤ k)
    (hb : 1 ≤ b₀) (hB : B ≤ b₀) (hH : hCost ≤ b₀)
    (hc : ∀ z,(cost z).Within (opFee hCost) T) :
    (responseM axis index lo d cost rate rhs R ω B).Within (opFee hCost) (responseFee k b₀ T) := by
  unfold responseM
  have hbase := serviceM_within axis lo (blockMapM index d cost) rate rhs R ω B (B+B) hCost (blockFee k' T)
    (fun r=>blockMapM_within index d cost r hCost T hc)
  refine (hbase.bind (m:=0) fun _=>Method.within_pure _ _).mono ?_
  have hn : dim S i ≤ k+2 := by rw [layout_dim index]; omega
  simpa using serviceFee_le (dim S i) k' k B b₀ hCost T hk hn hlocal hb hB hH

/-- Read the represented response as a complete original vector.
This is a functional observation of the local update. -/
def decodeResponse (r : Fin S.N→V) (out : Option (Fiber S i→V)) : Fin S.N→V :=
  match out with
  | none => r
  | some a => fun c=>if hc : S.blk c=i then a ⟨c,hc⟩ else r c

-- Sketch: Reindexing the inverse basis representation recovers
-- each original axis, so reading just the fiber and restoring the
-- other entries equals the reference implementation's put.
theorem decode_basis (r : Fin S.N→ℝ) (a : Ellipsoid.Solver.Dense.Vec ℝ (dim S i)) :
    decodeResponse r (some (fun c=>a (axisIndex S i (.inr c))))=
      put S i r ((basis S i).repr.symm (WithLp.toLp 2 a)) := by
  let x := (basis S i).repr.symm (WithLp.toLp 2 a)
  have hx : coordinates (basis S i) x=a := by
    unfold coordinates x
    rw [LinearIsometryEquiv.apply_symm_apply]
  funext c
  change (if hc : S.blk c=i then a (axisIndex S i (.inr ⟨c,hc⟩)) else r c)=
    (if hc : S.blk c=i then x (.inr ⟨c,hc⟩) else r c)
  by_cases hc : S.blk c=i
  · rw [dif_pos hc,dif_pos hc,← basis_at_axis S i x,hx]
  · rw [dif_neg hc,dif_neg hc]

-- Sketch: serviceM_eval identifies the solver output with the
-- exact reference implementation at its chosen public budget.
-- This equality is independent of the semantic success proof and
-- covers both success and the exhausted fallback.
theorem responseM_eval (index : Fiber S i≃Fin k') (d : Data ℝ k') (cost : CostCall ℝ k')
    (hF : FSpec S i (blockMapM index d cost)) (r : Fin S.N→ℝ) (v : Fin S.p→ℝ)
    (R ω ρ L : ℝ) :
    let m := implementation S i r v (blockMapM index d cost) hF
    let B := bits S i R ω ρ L
    decodeResponse r (evalExact (responseM (axisIndex S i) index (fun c=>S.lo c.val) d cost
      (S.blockRate r v i) (fun c=>BlockSolver.rhs S i r v c.val) R ω B))=m.response R ω ρ L := by
  unfold responseM
  dsimp only
  rw [evalExact_bind]
  simp only [evalExact_pure]
  rw [serviceM_eval S i r v (blockMapM index d cost) hF]
  unfold Implementation.response
  dsimp only
  simp only [implementation]
  generalize he : (evalExact
    (roundedSolveM (domainM (axisIndex S i) (fun c=>S.lo c.val))
      (gradientM (axisIndex S i) (blockMapM index d cost) (S.blockRate r v i) (fun c=>BlockSolver.rhs S i r v c.val))
      (coordinates (basis S i) (0:Space S i)) R ω (bits S i R ω ρ L) (bits S i R ω ρ L+bits S i R ω ρ L))).1=out
  cases out with
  | none => rfl
  | some z => exact decode_basis (i:=i) r z

end BlockFlow.Ipm.Nonlinear.OracleWork
