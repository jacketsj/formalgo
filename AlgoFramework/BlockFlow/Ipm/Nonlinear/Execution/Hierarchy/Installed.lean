import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Scale
import BlockFlow.Impl.Services.RationalGraphPolylog

/-!
# Installed scalar/sign replay of the represented hierarchy

The actual hierarchy retains its scalar questions, receives local
sign tables from the shared deterministic tape, and returns the
cut family with the reached cursor. The public capacity envelope
and existing all-reply hierarchy price control the joint account.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BinaryReplay Driver PriceRep Raw
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Actual scalar questions and sign-table replay for the installed
hierarchy, including the initial scaling pass. -/
noncomputable def hierarchyM (X : I.Coord → ℝ) (xs : List ℕ) (i : ℕ) :
    Method (OpRet ℝ) (Cuts I × ℕ) := do
  let w ← scaleM (scaleBits d.R) (splitWeights I X)
  let out ← replayM xs (roundedBuilderReal (splitGraph I.G) w (cutSize d.R) (a+1)) i
  pure (Tape.Installed.familyCuts out.1,out.2)

-- Sketch: The preparation yields exactly the original weights.
-- Replay preserves every scalar result and sign-table cursor,
-- and familyCuts is precisely the original output observation.
theorem hierarchyM_eval (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    evalExact (hierarchyM d a X xs i) = run xs ((Tape.Installed.source d a).draw X hX) i := by
  unfold hierarchyM Tape.Installed.source Tape.Installed.installedDraw
  simp only [evalExact_bind,scaleM_source,replayM_eval,evalExact_pure,run_map]

/-- Joint scalar and sign-digit budget including scaled weights. -/
noncomputable def hierarchyFee : ℕ :=
  scaleFee (scaleBits d.R) (I.m+I.m)+Tape.Installed.installedHierarchyBudget d a

-- Sketch: The source builder has the stated all-reply budget for
-- every scalar weight accessor, conditional only on its public
-- dimensions. InRange supplies those dimensions independently
-- of the success or failure of random signs.
theorem hierarchyM_joint (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ) :
    (hierarchyM d a X xs i).Accounts (opFee hCost)
      (fun out t => i ≤ out.2 ∧ t+(out.2-i) ≤ hierarchyFee d a) := by
  let e := hX.envelope d.data.two_le d.size
  unfold hierarchyM hierarchyFee
  rw [Method.accounts_bind]
  refine (scaleM_within (scaleBits d.R) (splitWeights I X) hCost).weaken ?_
  intro w t ht
  rw [Method.accounts_bind]
  have hb : (roundedBuilderReal (splitGraph I.G) w (cutSize d.R) (a+1)).Within
      (Level.queryFee hCost) (Tape.Installed.installedHierarchyBudget d a) :=
    roundedBuilderM_within (fun D z => pure (gridFloorReal D z)) (splitGraph I.G) w (cutSize d.R) (a+1) hCost
      (fun _ _ => Method.within_pure _ _) e.vertices e.edges
  refine (replayM_joint xs _ hCost i _ hb).weaken ?_
  intro out u hu
  change i ≤ out.2 ∧ t+u+0+(out.2-i) ≤ _
  omega

-- Sketch: A joint allowance bounds the scalar portion alone.
theorem hierarchyM_within (X : I.Coord → ℝ) (hX : InRange I d.R X)
    (xs : List ℕ) (i hCost : ℕ) :
    (hierarchyM d a X xs i).Within (opFee hCost) (hierarchyFee d a) :=
  (hierarchyM_joint d a X hX xs i hCost).weaken (fun _ _ ht => by omega)

-- Sketch: The existing hierarchy coefficient is polynomial in the
-- graph envelope's logarithm. Connectedness bounds the split size
-- by seven times the edge count plus one; the initial scaling pass
-- requires logarithmic overhead and one request per split edge.
theorem hierarchyFee_poly (a : ℕ) : ∃ C k : ℕ, ∀ {I : BlockInstance} (d : Problem I),
    hierarchyFee d a ≤ C*(I.m+1)*(scaleBits d.R)^k := by
  obtain ⟨C,k,hC⟩ := polylog_online _ (Tape.Installed.hierarchyPolynomial_polylog a)
  refine ⟨7*C+60,max k 1,?_⟩
  intro I d
  let ell := scaleBits d.R
  have he : 1 ≤ ell := scaleBits_pos d.data.two_le
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hn := Work.size_le d.connected hm
  have hdim : 1+(I.n+I.m)+2*(I.m+I.m) ≤ 7*(I.m+1) := by omega
  have hb : hierarchyPolynomial (cutSize d.R) (a+1) ≤ C*ell^k := hC ell he
  have hH : Tape.Installed.installedHierarchyBudget d a ≤ (7*C)*(I.m+1)*ell^k := calc
    _ ≤ (C*ell^k)*(7*(I.m+1)) := Nat.mul_le_mul hb hdim
    _ = _ := by ring
  have hbits : BlockFlow.Applications.Power.Arithmetic.bits (25*ell) ≤ 25*ell+1 :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have hS : scaleFee ell (I.m+I.m) ≤ 60*(I.m+1)*ell := by
    have h1 : ell ≤ (I.m+1)*ell := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : I.m+1 ≤ (I.m+1)*ell := Nat.le_mul_of_pos_right _ (by omega)
    unfold scaleFee
    rw [Nat.mul_assoc]
    omega
  have hH' := hH.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (le_max_left k 1)))
  have hS' : scaleFee ell (I.m+I.m) ≤ 60*(I.m+1)*ell^(max k 1) := hS.trans
    (Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right he (le_max_right k 1)))
  unfold hierarchyFee
  calc
    _ ≤ 60*(I.m+1)*ell^(max k 1)+(7*C)*(I.m+1)*ell^(max k 1) := Nat.add_le_add hS' hH'
    _ = _ := by ring

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
