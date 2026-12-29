import BlockFlow.Ipm.Nonlinear.Cache.ServiceInput

/-!
# Integrating the actual local block solver with the sparse cache

The rounded ellipsoid computation receives the rate and RHS of
only the selected block. Its successful local vector is exposed
through an indexed view; the block patch subsequently visits the
member list and uses that view to write the primal changes.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic Ellipsoid.Solver.Dense

/-- Indexed view of a local response. The surrounding block patch
reads only member entries, preserving the old primal vector elsewhere. -/
def responseVector {S : SaddleSystem} {i : Fin S.q} {V : Type}
    (axis : Layout S i) (r : Fin S.N → V) (z : Fin (dim S i) → V) : Fin S.N → V :=
  fun c => if hc : S.blk c = i then z (axis (.inr ⟨c,hc⟩)) else r c

-- Sketch: At a component in the selected block, its axis is the
-- coordinate of the returned Euclidean vector. Other entries are retained.
theorem responseVector_eq {S : SaddleSystem} {i : Fin S.q} (r : Fin S.N → ℝ)
    (x : Space S i) :
    responseVector (axisIndex S i) r (coordinates (basis S i) x) = put S i r x := by
  funext c
  unfold responseVector put
  split
  · exact basis_at_axis S i x _
  · rfl

/-- Actual block response method, including the sparse preparation.
The static axis layout and scalar bounds are supplied by the caller. -/
def responseM {S : SaddleSystem} {i : Fin S.q} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i V) (R ω : V) (B b : ℕ) :
    Method (OpRet V) (Option (State V S.N S.p S.q × (Fin S.N → V))) := do
  let ctx ← contextM d st axis
  let ans ← serviceM axis (fun c => d.lo c.val) FCall ctx.2.1
    (fun c => ctx.2.2 (axis (.inr c))) R ω B b
  pure (ans.1.map fun z => (ctx.1, responseVector axis ctx.1.r z))

-- Sketch: Exact context construction restores the original cache
-- and computes the true local equations. The subsequent local
-- search is the same numerical service as in the reference proof.
theorem responseM_eval {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (h : st.Rep S r v) (axis : Layout S i)
    (FCall : BlockCall S i ℝ) (R ω : ℝ) (B b : ℕ) :
    evalExact (responseM d st axis FCall R ω B b) =
      (evalExact (serviceM axis (fun c => S.lo c.val) FCall (S.blockRate r v i)
        (fun c => BlockSolver.rhs S i r v c.val) R ω B b)).1.map
        (fun z => (st,responseVector axis r z)) := by
  obtain ⟨hs,hRate,hRhs⟩ := contextM_spec hd h axis
  have hlo : (fun c : Fiber S i => d.lo c.val) = (fun c => S.lo c.val) :=
    funext fun c => hd.lo c.val
  have hRhs' : (fun c : Fiber S i => (evalExact (contextM d st axis)).2.2 (axis (.inr c))) =
      (fun c => BlockSolver.rhs S i r v c.val) := funext hRhs
  simp only [responseM, evalExact_bind, evalExact_pure, hlo, hRate, hRhs', hs, h.r_eq]

-- Sketch: The retained-ball certificate guarantees a successful
-- rounded search for any public exponent bounds covering its radius
-- and inverse retained radius. The returned local axis vector is a
-- genuine approximate response to the original saddle system.
theorem responseM_correct {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v w}
    (hd : d.Rep S) (h : st.Rep S r v) (FCall : BlockCall S i ℝ)
    (hF : FSpec S i FCall) {R ω ρ Lip : ℝ}
    (hr : S.Dom r) (hw : S.IsBlockResponse r v i w) (hreg : Regular S i w ρ Lip)
    (hR : 0 < R) (hω : 0 < ω) (hsize : 5*S.bCoef r i+1 ≤ R)
    (hrb : ∀ c, |r c| ≤ R) (B b : ℕ)
    (hl : ((2:ℝ)^B)⁻¹ ≤ retained S i R ω ρ Lip)
    (hu : R ≤ (2:ℝ)^B) (hb : R / retained S i R ω ρ Lip ≤ (2:ℝ)^b) :
    ∃ w', evalExact (responseM d st (axisIndex S i) FCall R ω B b) = some (st,w') ∧
      S.IsApproxBlockResponse r v i ω w' ∧ ∀ c, |w' c| ≤ R := by
  let cert := certificate S i hr hw hreg hR hω hsize
  let m := implementation S i r v FCall hF
  obtain ⟨x,he,hx⟩ := roundedSolveM_correct m.basis (probe S i r v R ω)
    cert.r_pos cert.hR cert.htol.le (dim_ge_two S i) cert.start_ball cert.probe_valid
    m.test m.grad m.test_eq m.grad_eq B b hl hu hb
  have he' : (evalExact (serviceM (axisIndex S i) (fun c => S.lo c.val) FCall
      (S.blockRate r v i) (fun c => BlockSolver.rhs S i r v c.val) R ω B b)).1 =
        some (coordinates (basis S i) x) := by
    rw [serviceM_eval S i r v FCall hF R ω B b]
    exact he
  refine ⟨put S i r x, ?_, accepted S i r v hr x hx.2.1 hx.2.2, ?_⟩
  · rw [responseM_eval hd h, he']
    simp only [Option.map_some, responseVector_eq]
  · have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx.1
    intro c
    unfold put
    split
    · exact (abs_coord _ _).trans hx'
    · exact hrb c

-- Sketch: Sum the exact arithmetic allowance of the sparse
-- preparation and the already bounded local solver.
theorem responseM_within {S : SaddleSystem} {i : Fin S.q} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i V) (R ω : V) (B b L hCost Ffee : ℕ)
    (hrow : ∀ c, (d.rows c).length ≤ L)
    (hF : ∀ x, (FCall x).Within (opFee hCost) Ffee) :
    (responseM d st axis FCall R ω B b).Within (opFee hCost)
      (contextFee (dim S i) (d.neighbors i).length L hCost+
        serviceFee (dim S i) B b hCost Ffee) := by
  unfold responseM
  refine (contextM_within d st axis L hCost hrow).bind ?_
  intro ctx
  exact (serviceM_within axis (fun c => d.lo c.val) FCall ctx.2.1
    (fun c => ctx.2.2 (axis (.inr c))) R ω B b hCost Ffee hF).bind (m := 0)
      (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Cache
