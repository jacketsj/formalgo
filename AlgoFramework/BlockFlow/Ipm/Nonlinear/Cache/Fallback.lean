import BlockFlow.Ipm.Nonlinear.Cache.Scheduled

/-!
# Exhaustion semantics of the rounded response

The public mathematical response uses the previous primal vector
when a local solver exhausts its cut budget. Applying this
response changes neither the primal nor the prices. Implement the
same fallback in constant time, keeping the block charge paid.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic Ellipsoid.Solver.Dense

/-- A successful local service returns its full response view and
old restored cache. Exhaustion means using the old primal. -/
def ResponseRep {S : SaddleSystem} (st : State ℝ S.N S.p S.q) (r : Fin S.N → ℝ)
    (i : Fin S.q) (w : Fin S.N → ℝ) : Option (State ℝ S.N S.p S.q × (Fin S.N → ℝ)) → Prop
  | none => w = r
  | some (st',w') => st' = st ∧ w' = w ∧ ∀ c, S.blk c ≠ i → w c = r c

-- Sketch: Service output and reference response observe the same
-- rounded solver answer. Each successful vector is read through
-- its original local axes; the exhausted branch returns r.
theorem responseM_reference_rep {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (h : st.Rep S r v) (FCall : BlockCall S i ℝ)
    (hF : FSpec S i FCall) (R ω ρ Lip : ℝ) :
    let B := bits S i R ω ρ Lip
    ResponseRep st r i ((implementation S i r v FCall hF).response R ω ρ Lip)
      (evalExact (responseM d st (axisIndex S i) FCall R ω B (B+B))) := by
  dsimp only
  rw [responseM_eval hd h, serviceM_eval S i r v FCall hF]
  unfold Implementation.response
  dsimp only
  generalize hz : (evalExact (roundedSolveM (implementation S i r v FCall hF).test
    (implementation S i r v FCall hF).grad
    (coordinates (implementation S i r v FCall hF).basis (0 : Space S i)) R ω
    (bits S i R ω ρ Lip) (bits S i R ω ρ Lip+bits S i R ω ρ Lip))).1 = out
  cases out with
  | none => rfl
  | some z =>
    change st = st ∧ responseVector (axisIndex S i) r z =
      put S i r ((basis S i).repr.symm (WithLp.toLp 2 z)) ∧ _
    exact ⟨rfl,responseVector_basis (S := S) (i := i) r z,put_off S i r _⟩

-- Sketch: Every coordinate increment vanishes, so the price
-- correction is zero even if the block's own rate vanishes.
theorem blockStep_self (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    S.blockStep r v i r = (r,v) := by
  unfold blockStep
  simp [BlockFlow.Hinv_H]

-- Sketch: Dispatch normally on a successful local response. On
-- exhaustion, the returned original cache represents the unchanged
-- mathematical iterate, so no sparse patch needs to run.
theorem scheduledOptionM_fallback_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i ℝ)
    (R ω : ℝ) (B : Fin S.q → ℕ) (resp : Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ i, ResponseRep st r i (resp i)
      (evalExact (responseM d st (axis i) (FCall i) R ω (B i) (B i+B i))))
    (l : Option (Fin (S.p+S.q))) :
    ((evalExact (scheduledOptionM d st axis FCall R ω B l)).getD st).Rep S
      (optionState S r v resp l).1 (optionState S r v resp l).2 := by
  cases l with
  | none => exact h
  | some k =>
    induction k using Fin.addCases with
    | left j =>
      simpa [scheduledOptionM,optionState,optStep] using priceStepM_spec hd h j
    | right i =>
      have hlocal := hresp i
      cases he : evalExact (responseM d st (axis i) (FCall i) R ω (B i) (B i+B i)) with
      | none =>
        rw [he] at hlocal
        change resp i = r at hlocal
        simpa [scheduledOptionM,solveBlockM,he,optionState,optStep,hlocal,blockStep_self] using h
      | some out =>
        rw [he] at hlocal
        obtain ⟨hs,hw,hoff⟩ := hlocal
        have he' : evalExact (responseM d st (axis i) (FCall i) R ω (B i) (B i+B i)) =
            some (st,resp i) := by rw [he,← hs,← hw]
        obtain ⟨out',hval,hrep⟩ := solveBlockM_spec hd h (axis i) (FCall i) R ω
          (B i) (B i+B i) he' hoff
        simpa [scheduledOptionM,hval,optionState,optStep] using hrep

end BlockFlow.Ipm.Nonlinear.Cache
