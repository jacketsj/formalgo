import BlockFlow.Ipm.Nonlinear.Cache.Sampler

/-!
# Full sparse numerical tick

One pair of random digits determines the option. Price selections
perform one price write, and block selections perform one local
rounded solve followed by the sparse cache patch. Idle selections
require no numerical work beyond sampling. Solver exhaustion is
returned to the trial controller as a failure.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic

/-- Actual selected block operation, including response and patch. -/
def solveBlockM {S : SaddleSystem} {i : Fin S.q} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i V) (R ω : V) (B b : ℕ) :
    Method (OpRet V) (Option (State V S.N S.p S.q)) := do
  let ans ← responseM d st axis FCall R ω B b
  match ans with
  | none => pure none
  | some (st',w) => some <$> blockStepM d st' i w

-- Sketch: A successful response restores the input cache. The
-- block patch lemma then gives the entire next-state invariant.
theorem solveBlockM_spec {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v w}
    (hd : d.Rep S) (h : st.Rep S r v) (axis : Layout S i)
    (FCall : BlockCall S i ℝ) (R ω : ℝ) (B b : ℕ)
    (hresp : evalExact (responseM d st axis FCall R ω B b) = some (st,w))
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) :
    ∃ out, evalExact (solveBlockM d st axis FCall R ω B b) = some out ∧
      out.Rep S (S.blockStep r v i w).1 (S.blockStep r v i w).2 := by
  refine ⟨evalExact (blockStepM d st i w), ?_, blockStepM_spec hd h i w hoff⟩
  simp [solveBlockM, hresp]

/-- Scalar allowance of one actual block solve and cache patch. -/
def solveBlockFee {S : SaddleSystem} {i : Fin S.q} {V : Type}
    (d : Data V S.N S.p S.q) (axis : Layout S i) (B b L hCost Ffee : ℕ) : ℕ :=
  contextFee (dim S i) (d.neighbors i).length L hCost+
    serviceFee (dim S i) B b hCost Ffee+blockStepFee d i hCost

-- Sketch: The expensive block service occurs only after its option
-- has been selected. All outputs of the local solver are covered.
theorem solveBlockM_within {S : SaddleSystem} {i : Fin S.q} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : Layout S i) (FCall : BlockCall S i V) (R ω : V) (B b L hCost Ffee : ℕ)
    (hrow : ∀ c, (d.rows c).length ≤ L)
    (hF : ∀ x, (FCall x).Within (opFee hCost) Ffee) :
    (solveBlockM d st axis FCall R ω B b).Within (opFee hCost)
      (solveBlockFee d axis B b L hCost Ffee) := by
  unfold solveBlockM solveBlockFee
  refine (responseM_within d st axis FCall R ω B b L hCost Ffee hrow hF).bind ?_
  intro ans
  cases ans with
  | none => exact Method.within_pure _ _
  | some ans =>
    exact (blockStepM_within d ans.1 i ans.2 hCost).bind (m := 0)
      (fun _ => Method.within_pure _ _)

/-- Dispatch the actual operation associated with a sampled option. -/
def optionM {S : SaddleSystem} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V)
    (R ω : V) (B b : ℕ) (l : Option (Fin (S.p+S.q))) :
    Method (OpRet V) (Option (State V S.N S.p S.q)) :=
  match l with
  | none => pure (some st)
  | some k => Fin.addCases
      (motive := fun _ => Method (OpRet V) (Option (State V S.N S.p S.q)))
      (fun j => some <$> priceStepM d st j)
      (fun i => solveBlockM d st (axis i) (FCall i) R ω B b) k

/-- A complete sampled numerical tick. -/
def tickM {S : SaddleSystem} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (cols : Fin S.p → ColumnTree V S.q)
    (st : State V S.N S.p S.q) (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V)
    (rate R ω : V) (B b : ℕ) {D : ℕ} (x : Fin D × Fin D) :
    Method (OpRet V) (Option (State V S.N S.p S.q)) := do
  let l ← selectM d cols st rate x
  optionM d st axis FCall R ω B b l

/-- Pure reference for the selected option, using the supplied
response family. -/
noncomputable def optionState (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (resp : Fin S.q → Fin S.N → ℝ)
    (l : Option (Fin (S.p+S.q))) : (Fin S.N → ℝ) × (Fin S.p → ℝ) :=
  match l with
  | none => (r,v)
  | some k => S.optStep resp r v k

-- Sketch: Dispatch on the exact mathematical option. Price and
-- block branches use their independently certified local writes.
theorem optionM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i ℝ)
    (R ω : ℝ) (B b : ℕ) (resp : Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ i, evalExact (responseM d st (axis i) (FCall i) R ω B b) = some (st,resp i))
    (hoff : ∀ i c, S.blk c ≠ i → resp i c = r c) (l : Option (Fin (S.p+S.q))) :
    ∃ out, evalExact (optionM d st axis FCall R ω B b l) = some out ∧
      out.Rep S (optionState S r v resp l).1 (optionState S r v resp l).2 := by
  cases l with
  | none => exact ⟨st,rfl,h⟩
  | some k =>
    induction k using Fin.addCases with
    | left j =>
      refine ⟨evalExact (priceStepM d st j), ?_, ?_⟩
      · simp [optionM]
      · simpa [optionState,optStep] using priceStepM_spec hd h j
    | right i =>
      simpa [optionState,optStep,optionM] using
        solveBlockM_spec hd h (axis i) (FCall i) R ω B b (hresp i) (hoff i)

-- Sketch: The exact sampler identifies the selected option before
-- the dispatch; no unused block response is evaluated by the method.
theorem tickM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {cols : Fin S.p → ColumnTree ℝ S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (hc : ∀ j, (cols j).Rep S j) (h : st.Rep S r v)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i ℝ)
    {rate : ℝ} (hrate : 0 < rate) (R ω : ℝ) (B b : ℕ) (resp : Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ i, evalExact (responseM d st (axis i) (FCall i) R ω B b) = some (st,resp i))
    (hoff : ∀ i c, S.blk c ≠ i → resp i c = r c) {D : ℕ} [NeZero D] (x : Fin D × Fin D) :
    ∃ out, evalExact (tickM d cols st axis FCall rate R ω B b x) = some out ∧
      out.Rep S (optionState S r v resp (S.sel2 rate D r v x)).1
        (optionState S r v resp (S.sel2 rate D r v x)).2 := by
  unfold tickM
  rw [evalExact_bind, selectM_spec hd hc h hrate]
  exact optionM_spec hd h axis FCall R ω B b resp hresp hoff _

end BlockFlow.Ipm.Nonlinear.Cache
