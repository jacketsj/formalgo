import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.ApproxFamily
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Charged

/-! # Quantized cut source at the same public quality and risk

Floor each positively scaled split capacity. All entries have
magnitude between one and the public size envelope, so the smaller
capacity vector approximates the original within a factor of two.
The sharper mixing bound compensates for this approximation. The
rounded builder still uses exactly the same dimensions, risk and
sign budget as the unquantized source.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.CutCoords
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver PriceRep
open scoped ENNReal

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Natural numerators of the positively scaled and floored split weights. -/
noncomputable def numerators (X : I.Coord → ℝ) (e : Fin (I.m+I.m)) : ℕ :=
  ⌊dyadicScale d.R ^ 25 * splitWeights I X e⌋₊

-- Sketch: The existing scale envelope implies the floor is at
-- least one, at most the scaled value, and within a factor two.
theorem numerator_bounds (X : I.Coord → ℝ) (hX : InRange I d.R X) (e : Fin (I.m+I.m)) :
    1 ≤ numerators d X e ∧
      (numerators d X e:ℝ) ≤ dyadicScale d.R ^ 25 * splitWeights I X e ∧
      dyadicScale d.R ^ 25 * splitWeights I X e ≤ 2*(numerators d X e:ℝ) ∧
      numerators d X e ≤ cutSize d.R + 1 := by
  let h := hX.envelope d.data.two_le d.size
  let w := dyadicScale d.R ^ 25 * splitWeights I X e
  have h1 : 1 ≤ w := h.lower e
  have hf : 1 ≤ ⌊w⌋₊ := Nat.le_floor (by simpa using h1)
  have hlo := Nat.floor_le (zero_le_one.trans h1)
  have hhi := Nat.lt_floor_add_one w
  have hf' : (1:ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hf
  have hu : w ≤ (cutSize d.R:ℝ)+1 := h.upper e
  change 1≤⌊w⌋₊ ∧ (⌊w⌋₊:ℝ)≤w ∧ w≤2*(⌊w⌋₊:ℝ) ∧ ⌊w⌋₊≤cutSize d.R+1
  exact ⟨hf,hlo,by linarith,by exact_mod_cast hlo.trans hu⟩

/-- Real rounded builder at the represented integer capacities. -/
noncomputable def approximationDraw (X : I.Coord → ℝ) : Method BinaryReplay.Ret (Raw.Cuts I) :=
  Tape.Installed.familyCuts <$> ((roundedBuilderReal (splitGraph I.G)
    (fun e => (numerators d X e:ℝ)) (cutSize d.R) (a+1)).link Tape.Installed.bitReduction)

-- Sketch: The source builder's all-reply budget depends only on
-- the public dimensions, so quantization costs no additional bits.
theorem approximationDraw_within (X : I.Coord → ℝ) (hX : InRange I d.R X) :
    (approximationDraw d a X).Within (fun _ => 1) (Tape.Installed.installedHierarchyBudget d a) := by
  let e := hX.envelope d.data.two_le d.size
  have h := roundedBuilderM_within (V := ℝ) (fun D z => pure (gridFloorReal D z))
    (splitGraph I.G) (fun e => (numerators d X e:ℝ)) (cutSize d.R) (a+1) 1
    (fun _ _ => Method.within_pure _ _) e.vertices e.edges
  exact (Tape.Installed.lower_within h).map _

-- Sketch: Couple the stronger exact prefix guarantee to the
-- original scaled capacities, then remove the common positive
-- scale. The returned rows and probability are unchanged by both
-- mathematical transfers.
theorem approximationDraw_reliable (X : I.Coord → ℝ) (hX : InRange I d.R X) :
    Almost ((approximationDraw d a X).interpret BinaryReplay.fair)
      (fun cs => SparseGuarantee (splitGraph I.G) (splitWeights I X) cs
        (cutQuality d.R a) (cutOverlap d.R)) (cutRisk d.R a) := by
  let e := hX.envelope d.data.two_le d.size
  let c : Fin (I.m+I.m) → ℝ := fun j => (numerators d X j:ℝ)
  let B := cutSize d.R
  let p : Params (splitGraph I.G) c :=
    ⟨Fin.val,(B:ℝ)+1,by positivity,fun j => by change (1:ℝ) ≤ (numerators d X j:ℝ); exact_mod_cast (numerator_bounds d X hX j).1,
      fun j => by change (numerators d X j:ℝ) ≤ (cutSize d.R:ℝ)+1; exact_mod_cast (numerator_bounds d X hX j).2.2.2,
      1/((B:ℝ)+1)^gameExponent (a+1),by positivity⟩
  unfold approximationDraw
  rw [Method.interpret_pmf_map,Tape.Installed.lower_law]
  apply Almost.map
  have h := approx_builder_almost p B (a+1) ⟨e.base,e.vertices,e.edges,le_rfl,rfl⟩ rfl
    (fun j => (numerator_bounds d X hX j).2.1) (fun j => (numerator_bounds d X hX j).2.2.1)
  refine h.monoOn ?_
  rintro y _ ⟨cuts,xs,rfl,hr,hc⟩
  rw [Tape.Installed.familyCuts_eq hr]
  exact unscale e.scale_pos hc

/-- A replacement binary controller source on actual real input,
with unchanged public bit allowance, quality, overlap and risk. -/
noncomputable def approximationSource : Tape.Installed.CutSource d a where
  draw X _ := approximationDraw d a X
  budget := Tape.Installed.installedHierarchyBudget d a
  work := approximationDraw_within d a
  reliable := approximationDraw_reliable d a

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
