import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Installed
import BlockFlow.Impl.Hierarchy.RoundedFullMeasure
import Engine.AllowancePost

/-!
# Retain the existing hierarchy structural meter during replay

Execute the eager measured hierarchy, preserve all its scalar
questions and consumed signs, and expose its recorded structural
charge. Erasing that charge gives exactly the installed cut source.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BinaryReplay Driver PriceRep Raw
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services

-- Sketch: A pure result map changes neither the chosen scalar
-- replies nor the consumed sign-table cursor.
theorem replayM_map_eval {A B : Type} (xs : List ℕ) (p : Method (Level.Ret ℝ) A)
    (f : A → B) (i : ℕ) :
    evalExact (replayM xs (f <$> p) i) =
      (f (evalExact (replayM xs p i)).1,(evalExact (replayM xs p i)).2) := by
  rw [replayM_eval,replayM_eval,← bind_pure_comp,Method.link_bind]
  change run xs (p.link Tape.Installed.bitReduction >>= fun z => pure (f z)) i = _
  rw [run_bind]
  rfl

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Eager measured hierarchy execution with arithmetic retained. -/
noncomputable def hierarchyMeasuredM (X : I.Coord → ℝ) (xs : List ℕ) (i : ℕ) :
    Method (OpRet ℝ) ((Cuts I × ℕ) × ℕ) := do
  let w ← scaleM (scaleBits d.R) (splitWeights I X)
  let out ← replayM xs (roundedFullMeasuredBuilderM (fun D z => pure (gridFloorReal D z))
    (splitGraph I.G) w (cutSize d.R) (a+1)) i
  pure ((Tape.Installed.familyCuts out.1.1,out.2),out.1.2)

-- Sketch: Erasing the measured builder's structural meter gives
-- the original source exactly. The replay map lemma preserves its cursor.
theorem hierarchyMeasuredM_eval (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    (evalExact (hierarchyMeasuredM d a X xs i)).1 = run xs ((Tape.Installed.source d a).draw X hX) i := by
  rw [← hierarchyM_eval d a X hX xs i]
  simp only [hierarchyMeasuredM,hierarchyM,roundedBuilderReal,evalExact_bind,evalExact_pure]
  rw [← roundedFullMeasuredBuilderM_value (fun D z => pure (gridFloorReal D z))]
  rw [replayM_map_eval]

/-- The separately recorded structural work of the eager hierarchy. -/
noncomputable def structuralFee : ℕ :=
  roundedFullHierarchyStructuralPolynomial (cutSize d.R) (a+1) * (1+(I.n+I.m)+2*(I.m+I.m))

/-- Total allowance of the measured hierarchy's two existing
accounts, including scaled capacities and tape cursor advance. -/
noncomputable def combinedFee : ℕ := hierarchyFee d a+structuralFee d a

-- Sketch: Both the all-reply scalar/sign fee and the structural
-- postcondition apply to the very same measured method. Preserve
-- both through deterministic replay and add the preparation charge.
theorem hierarchyMeasuredM_accounts (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ) :
    (hierarchyMeasuredM d a X xs i).Accounts (opFee hCost)
      (fun out t => i ≤ out.1.2 ∧ out.2 ≤ structuralFee d a ∧
        t+(out.1.2-i) ≤ hierarchyFee d a) := by
  let e := hX.envelope d.data.two_le d.size
  unfold hierarchyMeasuredM hierarchyFee
  rw [Method.accounts_bind]
  refine (scaleM_within (scaleBits d.R) (splitWeights I X) hCost).weaken ?_
  intro w t ht
  rw [Method.accounts_bind]
  let p := roundedFullMeasuredBuilderM (fun D z => pure (gridFloorReal D z))
    (splitGraph I.G) w (cutSize d.R) (a+1)
  have h0 : (Prod.fst <$> p).Within (Level.queryFee hCost) (Tape.Installed.installedHierarchyBudget d a) := by
    unfold p
    rw [roundedFullMeasuredBuilderM_value]
    exact roundedBuilderM_within (fun D z => pure (gridFloorReal D z)) (splitGraph I.G) w
      (cutSize d.R) (a+1) hCost (fun _ _ => Method.within_pure _ _) e.vertices e.edges
  have hb := (Method.within_map_iff p Prod.fst _ _).mp h0
  have hs : p.Ensures (fun out => out.2 ≤ structuralFee d a) :=
    roundedFullMeasuredBuilderM_work (fun D z => pure (gridFloorReal D z)) (splitGraph I.G) w
      (cutSize d.R) (a+1) e.vertices e.edges
  refine (replayM_accounts xs p hCost i (hb.and_ensures hs)).weaken ?_
  intro out u hu
  obtain ⟨hi,b,⟨hb,hs⟩,hcost⟩ := hu
  change i ≤ out.2 ∧ out.1.2 ≤ structuralFee d a ∧ t+u+0+(out.2-i) ≤ _
  exact ⟨hi,hs,by omega⟩

-- Sketch: The scalar and cursor account and structural result
-- together fit a single combined public allowance.
theorem hierarchyMeasuredM_combined (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ) :
    (hierarchyMeasuredM d a X xs i).Accounts (opFee hCost)
      (fun out t => i ≤ out.1.2 ∧ t+(out.1.2-i)+out.2 ≤ combinedFee d a) :=
  (hierarchyMeasuredM_accounts d a X hX xs i hCost).weaken (fun _ _ h => by
    unfold combinedFee
    omega)

-- Sketch: The structural coefficient is polynomial in the same
-- scale logarithm, so both existing accounts have a near-linear
-- common polynomial envelope.
theorem combinedFee_poly (a : ℕ) : ∃ C k : ℕ, ∀ {I : BlockInstance} (d : Problem I),
    combinedFee d a ≤ C*(I.m+1)*(scaleBits d.R)^k := by
  obtain ⟨C,k,hC⟩ := hierarchyFee_poly a
  obtain ⟨D,l,hD⟩ := polylog_online _ (roundedFullHierarchyStructural_polylog (a+1))
  refine ⟨C+7*D,max k l,?_⟩
  intro I d
  let ell := scaleBits d.R
  have he : 1 ≤ ell := scaleBits_pos d.data.two_le
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hn := Work.size_le d.connected hm
  have hsize : 1+(I.n+I.m)+2*(I.m+I.m) ≤ 7*(I.m+1) := by omega
  have hcoef : roundedFullHierarchyStructuralPolynomial (cutSize d.R) (a+1) ≤ D*ell^l := hD ell he
  have hs : structuralFee d a ≤ (7*D)*(I.m+1)*ell^l := calc
    _ ≤ (D*ell^l)*(7*(I.m+1)) := Nat.mul_le_mul hcoef hsize
    _ = _ := by ring
  have h1 := (hC d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (le_max_left k l)))
  have h2 := hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (le_max_right k l)))
  unfold combinedFee
  calc
    _ ≤ C*(I.m+1)*ell^(max k l)+(7*D)*(I.m+1)*ell^(max k l) := Nat.add_le_add h1 h2
    _ = _ := by ring

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
