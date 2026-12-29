import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.BuilderReplay
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.BuilderFee
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Measured

/-!
# Fully charged real hierarchy on a deterministic bit tape

The fixed-grid floor is implemented by comparison requests. The
public bracket covers every exact scalar path with arbitrary sign
draws, and the eager representation retains the original sparse
structural meter and raw family needed by the next refinement.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BinaryReplay Driver PriceRep Raw
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Comparison depth chosen from the scaled graph size envelope. -/
noncomputable def installedBracket : ℕ := bracketBits (cutSize d.R) (gameExponent (a+1))

/-- Eager hierarchy with an arbitrary supplied grid-rounding operation,
retaining the original sparse family, cursor and structural meter. -/
noncomputable def familyMeasuredM (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (X : I.Coord → ℝ) (xs : List ℕ) (i : ℕ) :
    Method (OpRet ℝ) ((Option (Sampling.Family (I.n+I.m)) × ℕ) × ℕ) := do
  let w ← scaleM (scaleBits d.R) (splitWeights I X)
  let out ← replayM xs (roundedFullMeasuredBuilderM round
    (splitGraph I.G) w (cutSize d.R) (a+1)) i
  pure ((out.1.1,out.2),out.1.2)

/-- Actual eager hierarchy with every grid floor paid by the
public comparison allowance. -/
noncomputable def chargedFamilyM (X : I.Coord → ℝ) (xs : List ℕ) (i : ℕ) :
    Method (OpRet ℝ) ((Option (Sampling.Family (I.n+I.m)) × ℕ) × ℕ) :=
  familyMeasuredM d a (roundM (installedBracket d a)) X xs i

-- Sketch: Measured erasure preserves the output family and exact
-- cursor for an arbitrary supplied rounding callback.
theorem familyMeasuredM_eval_raw (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (X : I.Coord → ℝ) (xs : List ℕ) (i : ℕ) :
    (evalExact (familyMeasuredM d a round X xs i)).1 =
      evalExact (replayM xs (roundedBuilderM round (splitGraph I.G)
        (dyadicScale d.R ^ 25 • splitWeights I X) (cutSize d.R) (a+1)) i) := by
  unfold familyMeasuredM
  simp only [evalExact_bind,scaleM_source,evalExact_pure]
  let p := roundedFullMeasuredBuilderM round (splitGraph I.G)
    (dyadicScale d.R ^ 25 • splitWeights I X) (cutSize d.R) (a+1)
  change ((evalExact (replayM xs p i)).1.1,(evalExact (replayM xs p i)).2) = _
  rw [← replayM_map_eval xs p Prod.fst i]
  unfold p
  rw [roundedFullMeasuredBuilderM_value]

-- Sketch: Measured erasure preserves the output family and exact
-- cursor. The unmeasured charged builder's sign program agrees with
-- the installed exact-grid program, independently of sign outcomes.
theorem chargedFamilyM_eval (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    (evalExact (chargedFamilyM d a X xs i)).1 =
      run xs ((roundedBuilderReal (splitGraph I.G) (dyadicScale d.R ^ 25 • splitWeights I X)
        (cutSize d.R) (a+1)).link Tape.Installed.bitReduction) i := by
  let e := hX.envelope d.data.two_le d.size
  have he : ∀ e, 0 ≤ (dyadicScale d.R ^ 25 • splitWeights I X) e ∧
      (dyadicScale d.R ^ 25 • splitWeights I X) e ≤ (cutSize d.R:ℝ)+1 :=
    fun j => ⟨zero_le_one.trans (e.lower j),e.upper j⟩
  calc
    _ = evalExact (replayM xs (roundedBuilderM (roundM (installedBracket d a))
        (splitGraph I.G) (dyadicScale d.R ^ 25 • splitWeights I X) (cutSize d.R) (a+1)) i) :=
      familyMeasuredM_eval_raw d a _ X xs i
    _ = evalExact (replayM xs (roundedBuilderReal (splitGraph I.G)
        (dyadicScale d.R ^ 25 • splitWeights I X) (cutSize d.R) (a+1)) i) :=
      replayM_signEq xs _ _ i (builder_roundM _ _ _ _ e.vertices e.edges he)
    _ = _ := replayM_eval xs _ i

/-- Scalar and digit allowance enlarged for the paid floor. -/
noncomputable def chargedFee : ℕ := scaleFee (scaleBits d.R) (I.m+I.m)+
  (roundFee (installedBracket d a)+1)*Tape.Installed.installedHierarchyBudget d a

-- Sketch: The enlarged scalar/digit budget applies to every
-- opaque reply path; the measured builder separately records its
-- sparse structural allowance. Combine both through tape replay.
theorem familyMeasuredM_accounts (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (roundCost : ℕ) (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ)
    (hr : ∀ D z, (round D z).Within (opFee hCost) roundCost) :
    (familyMeasuredM d a round X xs i).Accounts (opFee hCost)
      (fun out t => i ≤ out.1.2 ∧ out.2 ≤ structuralFee d a ∧
        t+(out.1.2-i) ≤ scaleFee (scaleBits d.R) (I.m+I.m)+
          (roundCost+1)*Tape.Installed.installedHierarchyBudget d a) := by
  let e := hX.envelope d.data.two_le d.size
  unfold familyMeasuredM
  rw [Method.accounts_bind]
  refine (scaleM_within (scaleBits d.R) (splitWeights I X) hCost).weaken ?_
  intro w t ht
  rw [Method.accounts_bind]
  let p := roundedFullMeasuredBuilderM round
    (splitGraph I.G) w (cutSize d.R) (a+1)
  have h0 : (Prod.fst <$> p).Within (Level.queryFee hCost)
      ((roundCost+1)*Tape.Installed.installedHierarchyBudget d a) := by
    unfold p
    rw [roundedFullMeasuredBuilderM_value]
    have hb0 := roundedBuilderM_within_fee round (splitGraph I.G) w
      (cutSize d.R) (a+1) hCost roundCost hr e.vertices e.edges
    have heq : (roundCost+1)*hierarchyPolynomial (cutSize d.R) (a+1)*
        (1+(I.n+I.m)+2*(I.m+I.m)) =
        (roundCost+1)*Tape.Installed.installedHierarchyBudget d a := by
      unfold Tape.Installed.installedHierarchyBudget
      exact Nat.mul_assoc _ _ _
    exact hb0.mono heq.le
  have hb := (Method.within_map_iff p Prod.fst _ _).mp h0
  have hs : p.Ensures (fun out => out.2 ≤ structuralFee d a) :=
    roundedFullMeasuredBuilderM_work round (splitGraph I.G) w
      (cutSize d.R) (a+1) e.vertices e.edges
  refine (replayM_accounts xs p hCost i (hb.and_ensures hs)).weaken ?_
  intro out u hu
  obtain ⟨hi,b,⟨hb,hs⟩,hcost⟩ := hu
  change i ≤ out.2 ∧ out.1.2 ≤ structuralFee d a ∧ t+u+0+(out.2-i) ≤ _
  exact ⟨hi,hs,by omega⟩

-- Sketch: Instantiate the generic measured bound with the exact
-- finite comparison allowance on every scalar response path.
theorem chargedFamilyM_accounts (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ) :
    (chargedFamilyM d a X xs i).Accounts (opFee hCost)
      (fun out t => i ≤ out.1.2 ∧ out.2 ≤ structuralFee d a ∧
        t+(out.1.2-i) ≤ chargedFee d a) :=
  familyMeasuredM_accounts d a _ (roundFee (installedBracket d a)) X hX xs i hCost
    (fun D x => roundM_within _ D x hCost)

-- Sketch: The joint account dominates its scalar portion on every
-- path, including padded tape reads.
theorem chargedFamilyM_within (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ) :
    (chargedFamilyM d a X xs i).Within (opFee hCost) (chargedFee d a) :=
  (chargedFamilyM_accounts d a X hX xs i hCost).weaken (fun _ _ h => by omega)

/-- Full allowance including the recorded sparse work. -/
noncomputable def chargedCombinedFee : ℕ := chargedFee d a+structuralFee d a

-- Sketch: The three recorded channels add within their respective
-- public allowances, even for poor sign or scalar replies.
theorem chargedFamilyM_combined (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ) :
    (chargedFamilyM d a X xs i).Accounts (opFee hCost)
      (fun out t => i ≤ out.1.2 ∧ t+(out.1.2-i)+out.2 ≤ chargedCombinedFee d a) :=
  (chargedFamilyM_accounts d a X hX xs i hCost).weaken (fun _ _ h => by
    unfold chargedCombinedFee
    omega)

-- Sketch: Multiplying the original combined bound by the extra
-- floor factor dominates the new allowance. That factor itself is
-- polynomial in the same public scale logarithm.
theorem chargedCombinedFee_poly (a : ℕ) : ∃ C k : ℕ, ∀ {I : BlockInstance} (d : Problem I),
    chargedCombinedFee d a ≤ C*(I.m+1)*(scaleBits d.R)^k := by
  have hpoly : Polylog (fun B => roundFee (bracketBits B (gameExponent (a+1)))+1) := by
    unfold roundFee
    exact ((PolynomialIn.const _ 2).mul
      ((bracketBits_polylog _).add (PolynomialIn.const _ 2))).add (PolynomialIn.const _ 1) |>.add
        (PolynomialIn.const _ 1)
  obtain ⟨A,j,hA⟩ := polylog_online _ hpoly
  obtain ⟨B,k,hB⟩ := combinedFee_poly a
  refine ⟨A*B,j+k,?_⟩
  intro I d
  let ell := scaleBits d.R
  have he : 1 ≤ ell := scaleBits_pos d.data.two_le
  let N := roundFee (installedBracket d a)+1
  have hN : N ≤ A*ell^j := hA ell he
  have hbase : combinedFee d a ≤ B*(I.m+1)*ell^k := hB d
  calc
    _ ≤ N*combinedFee d a := by
      unfold chargedCombinedFee chargedFee combinedFee hierarchyFee
      change scaleFee ell (I.m+I.m)+N*Tape.Installed.installedHierarchyBudget d a+structuralFee d a ≤
        N*(scaleFee ell (I.m+I.m)+Tape.Installed.installedHierarchyBudget d a+structuralFee d a)
      rw [Nat.mul_add,Nat.mul_add]
      have h1 := Nat.le_mul_of_pos_left (scaleFee ell (I.m+I.m)) (show 0 < N by unfold N; omega)
      have h2 := Nat.le_mul_of_pos_left (structuralFee d a) (show 0 < N by unfold N; omega)
      omega
    _ ≤ (A*ell^j)*(B*(I.m+1)*ell^k) := Nat.mul_le_mul hN hbase
    _ = _ := by rw [pow_add]; ring

-- Sketch: The original cut observation maps the represented family
-- while leaving the consumed sign cursor unchanged.
theorem chargedFamilyM_cuts (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    let out := evalExact (chargedFamilyM d a X xs i)
    (Tape.Installed.familyCuts out.1.1,out.1.2) = run xs ((Tape.Installed.source d a).draw X hX) i := by
  dsimp only
  rw [chargedFamilyM_eval d a X hX xs i]
  unfold Tape.Installed.source Tape.Installed.installedDraw
  rw [run_map]

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
