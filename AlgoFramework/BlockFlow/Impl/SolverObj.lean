import BlockFlow.Impl.SolverObj.PriceCompat
import BlockFlow.Impl.SolverOpt
import BlockFlow.Impl.SolverBlock

/-!
# L2g: the solver-state object (task L2g)

Assembles the per-operation methods (L2a/b/c/f) into one `Object` over the services `LRet`,
generic over the opaque scalar type (D12). At `ℝ`, linked with the exact services, it realizes
`solverSpec` with the paper's two-level sampler `sel2` and the bisection response `respFun`,
started from any state representing the zero iterate (`buildM` produces one, at its own
price). Per request it costs at most `solverFee`.

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd

/-- The solver-state object. -/
def solverObj {V : Type} [Inhabited V] (S : SaddleSystem) (d : SysData V S.N S.p S.q)
    (B' Bcut : V) (D nUp nDown nBis : ℕ) (st0 : SolverSt V S.N S.p S.q) :
    Object (LRet V S.N) (Req S (Fin D × Fin D)) (Resp V S) (SolverSt V S.N S.p S.q) where
  initial := st0
  update q st :=
    match q with
    | .stop => do let b ← stopM d Bcut st; pure (Resp.flag b, st)
    | .opt x => do let k ← optM d B' D st x; pure (Resp.choice k, st)
    | .price j => do let st' ← priceM d st j; pure (Resp.ack, st')
    | .block i => do let st' ← blockM d nUp nDown nBis st i; pure (Resp.ack, st')
    | .read => do let x ← readM d st; pure (Resp.state x.1 x.2, st)

/-- Fee per request. -/
def solverFee {V : Type} (S : SaddleSystem) (d : SysData V S.N S.p S.q) (D nUp nDown nBis : ℕ)
    (hCost fCost colMax : ℕ) : Req S (Fin D × Fin D) → ℕ
  | .stop => 4
  | .opt _ => 2 * sFee S.p S.q + 4 * (Nat.log 2 (colMax + 1) + 2) + 20
  | .price _ => 4 * hCost + 4 * sFee S.p S.q + 40
  | .block i => (d.rowLen (d.coord i) + 1) * (4 * hCost + 4 * sFee S.p S.q + 40) + 2 +
      (nUp + nDown + nBis) * (hCost + fCost + 8)
  | .read => 1

-- Sketch: `Object.via` with rep := fun st s => RepSt S d st s; initial: `hst0`; each request:
-- unfold `solverObj`, `Object.link` (`Method.link_bind`, `Method.ensures_bind`), use the
-- per-operation spec (`stopM_spec`, `optM_spec`, `priceM_spec`, `blockM_spec`, `readM_spec`)
-- and `Protocol.function` (the successor and reply of `solverSpec`; `genProcess.stop` is the
-- same decide as `stopM_spec`).
/-- **Correctness at `ℝ`.** -/
theorem solverObj_realizes (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    {B' : ℝ} (hB' : 0 < B') (Bcut : ℝ) (D : ℕ) [NeZero D] (nUp nDown nBis : ℕ)
    (st0 : SolverSt ℝ S.N S.p S.q) (hst0 : RepSt S d st0 (0, 0)) :
    ((solverObj S d B' Bcut D nUp nDown nBis st0).link (exactL S)).Realizes
      (solverSpec S (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut (0, 0)) := by
  apply Object.via (fun st s => RepSt S d st s) hst0
  intro q st s h
  cases q with
  | stop =>
    unfold solverObj Object.link
    simp only [Method.link_bind, Method.ensures_bind]
    refine (stopM_spec S d hd Bcut st s h).weaken ?_
    intro b hb
    rw [link_pure_ensures]
    refine ⟨s, ?_, h⟩
    simp only [solverSpec, Protocol.function, SaddleSystem.genProcess, hb]
  | opt x =>
    unfold solverObj Object.link
    simp only [Method.link_bind, Method.ensures_bind]
    refine (optM_spec S d hd hB' D st s h x).weaken ?_
    intro k hk
    rw [link_pure_ensures]
    refine ⟨s, ?_, h⟩
    simp only [solverSpec, Protocol.function, hk]
  | price j =>
    unfold solverObj Object.link
    simp only [Method.link_bind, Method.ensures_bind]
    refine (priceM_spec S d hd st s h j).weaken ?_
    intro st' hst'
    rw [link_pure_ensures]
    refine ⟨S.priceStep s.1 s.2 j, ?_, hst'⟩
    simp only [solverSpec, Protocol.function]
  | block i =>
    unfold solverObj Object.link
    simp only [Method.link_bind, Method.ensures_bind]
    refine (blockM_spec S d hd nUp nDown nBis st s h i).weaken ?_
    intro st' hst'
    rw [link_pure_ensures]
    refine ⟨S.blockStep s.1 s.2 i (respFun S d nUp nDown nBis s.1 s.2 i), ?_, hst'⟩
    simp only [solverSpec, Protocol.function]
  | read =>
    unfold solverObj Object.link
    simp only [Method.link_bind, Method.ensures_bind]
    refine (readM_spec S d hd st s h).weaken ?_
    intro x hx
    rw [link_pure_ensures]
    rw [hx]
    refine ⟨s, ?_, h⟩
    simp only [solverSpec, Protocol.function]

-- Sketch: case on the request; `Within.bind` of the per-operation bound and `within_pure`.
/-- **Cost per request.** -/
theorem solverObj_within {V : Type} [Inhabited V] (S : SaddleSystem) (d : SysData V S.N S.p S.q)
    (B' Bcut : V) (D nUp nDown nBis : ℕ) (st0 : SolverSt V S.N S.p S.q)
    (hCost fCost colMax : ℕ) (hcol : ∀ j, d.colLen j ≤ colMax)
    (q : Req S (Fin D × Fin D)) (st : SolverSt V S.N S.p S.q) :
    ((solverObj S d B' Bcut D nUp nDown nBis st0).update q st).Within (lFee hCost fCost)
      (solverFee S d D nUp nDown nBis hCost fCost colMax q) := by
  cases q with
  | stop =>
    unfold solverObj solverFee
    exact (stopM_within d Bcut st hCost fCost).bind (m := 0)
      (fun _ => Method.within_pure _ _) |>.mono (by simp [solverFee])
  | opt x =>
    unfold solverObj solverFee
    exact (optM_within d B' D st x hCost fCost colMax hcol).bind (m := 0)
      (fun _ => Method.within_pure _ _) |>.mono (by simp [solverFee])
  | price j =>
    unfold solverObj solverFee
    exact (priceM_within d st j hCost fCost).bind (m := 0)
      (fun _ => Method.within_pure _ _) |>.mono (by simp [solverFee])
  | block i =>
    unfold solverObj solverFee
    exact (blockM_within d nUp nDown nBis st i hCost fCost).bind (m := 0)
      (fun _ => Method.within_pure _ _) |>.mono (by simp [solverFee])
  | read =>
    unfold solverObj solverFee
    exact (readM_within d st hCost fCost).bind (m := 0)
      (fun _ => Method.within_pure _ _) |>.mono (by simp [solverFee])

end BlockFlow.Impl
