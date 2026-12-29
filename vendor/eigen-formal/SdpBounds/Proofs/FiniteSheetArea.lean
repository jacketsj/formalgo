import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Jacobians.PlanarStokes.PlanarHolomorphicChangeOfVariables

/-!
# Area inequality for a countably sheeted planar map

This file isolates the measure-theoretic part of the degree--energy
estimate.  A measurable planar domain is partitioned into countably many
measurable sheets on which a differentiable map is injective.  If no target
point is covered by more than `D` sheets, then the integral of the absolute
Jacobian on the source, with an arbitrary nonnegative target weight, is at
most `D` times the integral of that weight.

The theorem is stated for real differentiable maps of the complex plane.
Holomorphic maps are a specialization obtained by identifying the real
Jacobian determinant with the squared norm of the complex derivative.
-/

open scoped ENNReal Function Topology

namespace SdpBounds
namespace FiniteSheetArea

open MeasureTheory Set

variable {ι : Type*} [Countable ι]

/-- The indices of the sheets whose images contain `y`. -/
def coveringSheets (T : ℂ → ℂ) (A : ι → Set ℂ) (y : ℂ) : Set ι :=
  {i | y ∈ T '' A i}

/-- A countable injective-sheet change-of-variables inequality.

The multiplicity hypothesis is deliberately phrased as a bound on the
cardinality of `coveringSheets`.  A separate lemma below derives this bound
from the more geometric hypothesis that every fibre of `T` has bounded
cardinality. -/
theorem lintegral_abs_det_mul_comp_le_of_injective_partition
    (U : Set ℂ) (A : ι → Set ℂ)
    (T : ℂ → ℂ) (T' : ℂ → (ℂ →L[ℝ] ℂ))
    (D : ℝ≥0∞) (F : ℂ → ℝ≥0∞)
    (hAmeas : ∀ i, MeasurableSet (A i))
    (hAdisj : Pairwise (Disjoint on A))
    (hAunion : (⋃ i, A i) = U)
    (hTderiv : ∀ i, ∀ z ∈ A i,
      HasFDerivWithinAt T (T' z) (A i) z)
    (hTinj : ∀ i, Set.InjOn T (A i))
    (hF : Measurable F)
    (hmult : ∀ y,
      ((coveringSheets T A y).encard : ℝ≥0∞) ≤ D) :
    (∫⁻ z in U,
        ENNReal.ofReal |(T' z).det| * F (T z)) ≤
      D * ∫⁻ y, F y := by
  have himage : ∀ i, MeasurableSet (T '' A i) := fun i =>
    measurable_image_of_fderivWithin
      (hAmeas i) (hTderiv i) (hTinj i)
  have hcov : ∀ i,
      (∫⁻ z in A i,
          ENNReal.ofReal |(T' z).det| * F (T z)) =
        ∫⁻ y in T '' A i, F y := fun i =>
    (lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume (hAmeas i) (hTderiv i) (hTinj i) F).symm
  have hpoint : ∀ y,
      (∑' i, (T '' A i).indicator F y) ≤
        D * F y := by
    intro y
    have hindicator :
        (∑' i, (T '' A i).indicator F y) =
          ∑' _ : coveringSheets T A y, F y := by
      calc
        (∑' i, (T '' A i).indicator F y) =
            ∑' i, (coveringSheets T A y).indicator
              (fun _ => F y) i := by
          apply tsum_congr
          intro i
          by_cases hi : y ∈ T '' A i
          · rw [Set.indicator_of_mem hi, Set.indicator_of_mem]
            exact hi
          · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem]
            exact hi
        _ = ∑' _ : coveringSheets T A y, F y :=
          (tsum_subtype (coveringSheets T A y)
            (fun _ => F y)).symm
    rw [hindicator, ENNReal.tsum_set_const]
    exact mul_le_mul_left (hmult y) (F y)
  calc
    (∫⁻ z in U,
        ENNReal.ofReal |(T' z).det| * F (T z))
        =
      ∑' i, ∫⁻ z in A i,
        ENNReal.ofReal |(T' z).det| * F (T z) := by
          rw [← hAunion]
          exact lintegral_iUnion hAmeas hAdisj _
    _ = ∑' i, ∫⁻ y in T '' A i, F y := by
      apply tsum_congr
      exact hcov
    _ = ∑' i, ∫⁻ y,
        (T '' A i).indicator F y := by
      apply tsum_congr
      intro i
      rw [lintegral_indicator (himage i)]
    _ = ∫⁻ y, ∑' i,
        (T '' A i).indicator F y := by
      symm
      apply lintegral_tsum
      intro i
      exact ((hF.indicator (himage i))).aemeasurable
    _ ≤ ∫⁻ y, D * F y := lintegral_mono hpoint
    _ = D * ∫⁻ y, F y := lintegral_const_mul D hF

/-- The indices in a family of possibly different maps whose sheet image
contains a target point. -/
def familyCoveringSheets
    (T : ι → ℂ → ℂ) (A : ι → Set ℂ) (y : ℂ) : Set ι :=
  {i | y ∈ T i '' A i}

/-- Countable-family version of the injective-sheet area inequality.

Unlike `lintegral_abs_det_mul_comp_le_of_injective_partition`, the source
sets need not lie in one common planar domain and the maps may differ with
the sheet index.  This is the form needed to sum the disjoint polygonal
charts of a compact surface. -/
theorem tsum_lintegral_abs_det_mul_comp_le_of_injective_family
    (A : ι → Set ℂ)
    (T : ι → ℂ → ℂ) (T' : ι → ℂ → (ℂ →L[ℝ] ℂ))
    (D : ℝ≥0∞) (F : ℂ → ℝ≥0∞)
    (hAmeas : ∀ i, MeasurableSet (A i))
    (hTderiv : ∀ i, ∀ z ∈ A i,
      HasFDerivWithinAt (T i) (T' i z) (A i) z)
    (hTinj : ∀ i, Set.InjOn (T i) (A i))
    (hF : Measurable F)
    (hmult : ∀ y,
      ((familyCoveringSheets T A y).encard : ℝ≥0∞) ≤ D) :
    (∑' i, ∫⁻ z in A i,
        ENNReal.ofReal |(T' i z).det| * F (T i z)) ≤
      D * ∫⁻ y, F y := by
  have himage : ∀ i, MeasurableSet (T i '' A i) := fun i =>
    measurable_image_of_fderivWithin
      (hAmeas i) (hTderiv i) (hTinj i)
  have hcov : ∀ i,
      (∫⁻ z in A i,
          ENNReal.ofReal |(T' i z).det| * F (T i z)) =
        ∫⁻ y in T i '' A i, F y := fun i =>
    (lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume (hAmeas i) (hTderiv i) (hTinj i) F).symm
  have hpoint : ∀ y,
      (∑' i, (T i '' A i).indicator F y) ≤
        D * F y := by
    intro y
    have hindicator :
        (∑' i, (T i '' A i).indicator F y) =
          ∑' _ : familyCoveringSheets T A y, F y := by
      calc
        (∑' i, (T i '' A i).indicator F y) =
            ∑' i, (familyCoveringSheets T A y).indicator
              (fun _ => F y) i := by
          apply tsum_congr
          intro i
          by_cases hi : y ∈ T i '' A i
          · rw [Set.indicator_of_mem hi, Set.indicator_of_mem]
            exact hi
          · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem]
            exact hi
        _ = ∑' _ : familyCoveringSheets T A y, F y :=
          (tsum_subtype (familyCoveringSheets T A y)
            (fun _ => F y)).symm
    rw [hindicator, ENNReal.tsum_set_const]
    exact mul_le_mul_left (hmult y) (F y)
  calc
    (∑' i, ∫⁻ z in A i,
        ENNReal.ofReal |(T' i z).det| * F (T i z))
        = ∑' i, ∫⁻ y in T i '' A i, F y := by
          apply tsum_congr
          exact hcov
    _ = ∑' i, ∫⁻ y,
        (T i '' A i).indicator F y := by
      apply tsum_congr
      intro i
      rw [lintegral_indicator (himage i)]
    _ = ∫⁻ y, ∑' i,
        (T i '' A i).indicator F y := by
      symm
      apply lintegral_tsum
      intro i
      exact ((hF.indicator (himage i))).aemeasurable
    _ ≤ ∫⁻ y, D * F y := lintegral_mono hpoint
    _ = D * ∫⁻ y, F y := lintegral_const_mul D hF

/-- Distinct disjoint sheets covering the same target point determine
distinct points in its fibre.  Consequently sheet multiplicity is bounded
by fibre cardinality. -/
theorem coveringSheets_encard_le_fibre_encard
    (U : Set ℂ) (A : ι → Set ℂ) (T : ℂ → ℂ)
    (hAsub : ∀ i, A i ⊆ U)
    (hAdisj : Pairwise (Disjoint on A))
    (y : ℂ) :
    (coveringSheets T A y).encard ≤
      (U ∩ T ⁻¹' {y}).encard := by
  classical
  let choosePreimage : coveringSheets T A y → ℂ :=
    fun i => Classical.choose i.property
  have hchoose_mem : ∀ i : coveringSheets T A y,
      choosePreimage i ∈ A i := fun i =>
    (Classical.choose_spec i.property).1
  have hchoose_map : ∀ i : coveringSheets T A y,
      T (choosePreimage i) = y := fun i =>
    (Classical.choose_spec i.property).2
  have hmaps : Set.MapsTo choosePreimage Set.univ
      (U ∩ T ⁻¹' {y}) := by
    intro i _
    exact ⟨hAsub i (hchoose_mem i), by
      simp [hchoose_map i]⟩
  have hinj : Set.InjOn choosePreimage Set.univ := by
    intro i _ j _ hij
    by_contra hne
    have hvalne : (i : ι) ≠ (j : ι) := fun h =>
      hne (Subtype.ext h)
    have hd : Disjoint (A (i : ι)) (A (j : ι)) :=
      hAdisj hvalne
    exact Set.disjoint_left.1 hd
      (hchoose_mem i) (hij ▸ hchoose_mem j)
  simpa using
    (Set.encard_le_encard_of_injOn
      (s := Set.univ) (t := U ∩ T ⁻¹' {y}) hmaps hinj)

/-- Fibre cardinality bounds imply the corresponding `ENNReal` sheet
multiplicity bounds. -/
theorem coveringSheets_toENNReal_le_of_fibre_encard_le
    (U : Set ℂ) (A : ι → Set ℂ) (T : ℂ → ℂ)
    (hAsub : ∀ i, A i ⊆ U)
    (hAdisj : Pairwise (Disjoint on A))
    (d : ℕ) (hfibre : ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ d)
    (y : ℂ) :
    ((coveringSheets T A y).encard : ℝ≥0∞) ≤ d := by
  exact_mod_cast
    (coveringSheets_encard_le_fibre_encard
      U A T hAsub hAdisj y).trans (hfibre y)

/-- The real Fréchet derivative associated with multiplication by the
complex derivative of `T`. -/
noncomputable def complexRealDerivative (T : ℂ → ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv T z)).restrictScalars ℝ

/-- Holomorphic specialization of the injective-sheet inequality, with
sheet multiplicity supplied directly. -/
theorem lintegral_normSq_deriv_mul_comp_le_of_injective_partition
    (U : Set ℂ) (A : ι → Set ℂ)
    (T : ℂ → ℂ) (D : ℝ≥0∞) (F : ℂ → ℝ≥0∞)
    (hAmeas : ∀ i, MeasurableSet (A i))
    (hAdisj : Pairwise (Disjoint on A))
    (hAunion : (⋃ i, A i) = U)
    (hTdiff : ∀ i, ∀ z ∈ A i, DifferentiableAt ℂ T z)
    (hTinj : ∀ i, Set.InjOn T (A i))
    (hF : Measurable F)
    (hmult : ∀ y,
      ((coveringSheets T A y).encard : ℝ≥0∞) ≤ D) :
    (∫⁻ z in U,
        ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)) ≤
      D * ∫⁻ y, F y := by
  have hderiv : ∀ i, ∀ z ∈ A i,
      HasFDerivWithinAt T (complexRealDerivative T z) (A i) z := by
    intro i z hz
    exact (((hTdiff i z hz).hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  have h :=
    lintegral_abs_det_mul_comp_le_of_injective_partition
      U A T (complexRealDerivative T) D F
      hAmeas hAdisj hAunion hderiv hTinj hF hmult
  simpa only [complexRealDerivative,
    Jacobians.Dolbeault.det_restrictScalars_smulRight,
    abs_of_nonneg (Complex.normSq_nonneg _)] using h

/-- Holomorphic injective-sheet area inequality in its geometric form:
a natural-number bound on every fibre supplies the multiplicity factor. -/
theorem lintegral_normSq_deriv_mul_comp_le_of_fibre_encard
    (U : Set ℂ) (A : ι → Set ℂ)
    (T : ℂ → ℂ) (d : ℕ) (F : ℂ → ℝ≥0∞)
    (hAmeas : ∀ i, MeasurableSet (A i))
    (hAdisj : Pairwise (Disjoint on A))
    (hAunion : (⋃ i, A i) = U)
    (hAsub : ∀ i, A i ⊆ U)
    (hTdiff : ∀ i, ∀ z ∈ A i, DifferentiableAt ℂ T z)
    (hTinj : ∀ i, Set.InjOn T (A i))
    (hF : Measurable F)
    (hfibre : ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ d) :
    (∫⁻ z in U,
        ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)) ≤
      d * ∫⁻ y, F y := by
  apply lintegral_normSq_deriv_mul_comp_le_of_injective_partition
    U A T d F hAmeas hAdisj hAunion hTdiff hTinj hF
  exact coveringSheets_toENNReal_le_of_fibre_encard_le
    U A T hAsub hAdisj d hfibre

/-- It is enough to cover the source by countably many measurable sets on
which the holomorphic map is injective.  `disjointed` turns that cover into
the partition required by the preceding theorem without changing its
union. -/
theorem lintegral_normSq_deriv_mul_comp_le_of_countable_injective_cover
    (U : Set ℂ) (B : ℕ → Set ℂ)
    (T : ℂ → ℂ) (d : ℕ) (F : ℂ → ℝ≥0∞)
    (hBmeas : ∀ i, MeasurableSet (B i))
    (hBunion : (⋃ i, B i) = U)
    (hTdiff : ∀ z ∈ U, DifferentiableAt ℂ T z)
    (hTinj : ∀ i, Set.InjOn T (B i))
    (hF : Measurable F)
    (hfibre : ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ d) :
    (∫⁻ z in U,
        ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)) ≤
      d * ∫⁻ y, F y := by
  let A : ℕ → Set ℂ := disjointed B
  have hBsub : ∀ i, B i ⊆ U := by
    intro i z hz
    rw [← hBunion]
    exact Set.mem_iUnion_of_mem i hz
  have hAsub : ∀ i, A i ⊆ U := fun i =>
    (disjointed_subset B i).trans (hBsub i)
  apply lintegral_normSq_deriv_mul_comp_le_of_fibre_encard
    U A T d F
  · exact MeasurableSet.disjointed hBmeas
  · exact disjoint_disjointed B
  · simpa [A] using (iUnion_disjointed (f := B)).trans hBunion
  · exact hAsub
  · intro i z hz
    exact hTdiff z (hAsub i hz)
  · intro i
    exact (hTinj i).mono (disjointed_subset B i)
  · exact hF
  · exact hfibre

/-- A relative local-injectivity hypothesis can be converted into an
actual countable measurable partition by injective sheets.  This extraction
is separated from the integral theorem so that one can form one global
sheet family from several planar cells. -/
theorem exists_countable_measurable_injective_partition
    (U : Set ℂ) (T : ℂ → ℂ)
    (hU : MeasurableSet U)
    (hlocal : ∀ z ∈ U, ∃ V : Set ℂ,
      IsOpen V ∧ z ∈ V ∧ Set.InjOn T (U ∩ V)) :
    ∃ A : ℕ → Set ℂ,
      (∀ n, MeasurableSet (A n)) ∧
      Pairwise (Disjoint on A) ∧
      (⋃ n, A n) = U ∧
      ∀ n, Set.InjOn T (A n) := by
  classical
  by_cases hUnonempty : U.Nonempty
  · choose V hVopen hzV hVinj using
      (fun z : U => hlocal z z.property)
    let W : U → Set U := fun z => Subtype.val ⁻¹' V z
    have hWnhds : ∀ z : U, W z ∈ 𝓝 z := by
      intro z
      exact ((hVopen z).preimage continuous_subtype_val).mem_nhds
        (hzV z)
    obtain ⟨t, htcount, hcover⟩ :=
      TopologicalSpace.countable_cover_nhds hWnhds
    have htnonempty : t.Nonempty := by
      obtain ⟨z, hzU⟩ := hUnonempty
      have hzcover :
          (⟨z, hzU⟩ : U) ∈ ⋃ x ∈ t, W x := by
        rw [hcover]
        exact Set.mem_univ _
      simp only [Set.mem_iUnion] at hzcover
      obtain ⟨x, hxt, _⟩ := hzcover
      exact ⟨x, hxt⟩
    letI : Encodable t := htcount.toEncodable
    letI : Inhabited t := ⟨⟨htnonempty.choose,
      htnonempty.choose_spec⟩⟩
    let enumerate : ℕ → t :=
      fun n => (Encodable.decode n).getD default
    have henumerate : Function.Surjective enumerate :=
      Encodable.surjective_decode_getD t default
    let B : ℕ → Set ℂ :=
      fun n => U ∩ V (enumerate n)
    have hBmeas : ∀ n, MeasurableSet (B n) := fun n =>
      hU.inter (hVopen _).measurableSet
    have hBunion : (⋃ n, B n) = U := by
      apply Set.Subset.antisymm
      · intro z hz
        simp only [B, Set.mem_iUnion, Set.mem_inter_iff] at hz
        obtain ⟨n, hzU, _⟩ := hz
        exact hzU
      · intro z hzU
        have hzcover :
            (⟨z, hzU⟩ : U) ∈ ⋃ x ∈ t, W x := by
          rw [hcover]
          exact Set.mem_univ _
        simp only [Set.mem_iUnion] at hzcover
        obtain ⟨x, hxt, hzx⟩ := hzcover
        obtain ⟨n, hn⟩ := henumerate ⟨x, hxt⟩
        apply Set.mem_iUnion_of_mem n
        exact ⟨hzU, by simpa [W, hn] using hzx⟩
    let A : ℕ → Set ℂ := disjointed B
    refine ⟨A, MeasurableSet.disjointed hBmeas,
      disjoint_disjointed B, ?_, ?_⟩
    · simpa [A] using (iUnion_disjointed (f := B)).trans hBunion
    · intro n
      exact (hVinj _).mono
        (disjointed_subset B n)
  · have hUempty : U = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hUnonempty
    subst U
    exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty,
      fun _ _ _ => by simp, by simp,
      fun _ => Set.injOn_empty _⟩

/-- The global tagged fibre of a family of planar maps.  The source-cell
tag is retained, so equal planar coordinates in different cells still
represent distinct possible preimages. -/
def familyFibre
    (U : ι → Set ℂ) (T : ι → ℂ → ℂ) (y : ℂ) :
    Set (ι × ℂ) :=
  {p | p.2 ∈ U p.1 ∧ T p.1 p.2 = y}

/-- Disjoint partitions inside each source cell turn distinct global
sheets over `y` into distinct members of the tagged global fibre. -/
theorem familyCoveringSheets_pair_encard_le_familyFibre
    (U : ι → Set ℂ) (A : ι → ℕ → Set ℂ)
    (T : ι → ℂ → ℂ)
    (hAsub : ∀ i n, A i n ⊆ U i)
    (hAdisj : ∀ i, Pairwise (Disjoint on A i))
    (y : ℂ) :
    (familyCoveringSheets
        (fun p : ι × ℕ => T p.1)
        (fun p : ι × ℕ => A p.1 p.2) y).encard ≤
      (familyFibre U T y).encard := by
  classical
  let S : Set (ι × ℕ) :=
    familyCoveringSheets
      (fun p : ι × ℕ => T p.1)
      (fun p : ι × ℕ => A p.1 p.2) y
  let choosePreimage : S → ℂ :=
    fun p => Classical.choose p.property
  have hchoose_mem : ∀ p : S,
      choosePreimage p ∈ A p.1.1 p.1.2 := fun p =>
    (Classical.choose_spec p.property).1
  have hchoose_map : ∀ p : S,
      T p.1.1 (choosePreimage p) = y := fun p =>
    (Classical.choose_spec p.property).2
  let taggedPreimage : S → ι × ℂ :=
    fun p => (p.1.1, choosePreimage p)
  have hmaps : Set.MapsTo taggedPreimage Set.univ
      (familyFibre U T y) := by
    intro p _
    exact ⟨hAsub p.1.1 p.1.2 (hchoose_mem p),
      hchoose_map p⟩
  have hinj : Set.InjOn taggedPreimage Set.univ := by
    intro p _ q _ hpq
    change (p.1.1, choosePreimage p) =
      (q.1.1, choosePreimage q) at hpq
    have hij : p.1.1 = q.1.1 :=
      congrArg (fun r : ι × ℂ => r.1) hpq
    have hz : choosePreimage p = choosePreimage q :=
      congrArg (fun r : ι × ℂ => r.2) hpq
    apply Subtype.ext
    apply Prod.ext
    · exact hij
    · by_contra hnm
      have hd : Disjoint (A p.1.1 p.1.2) (A p.1.1 q.1.2) :=
        hAdisj p.1.1 hnm
      have hqmem : choosePreimage q ∈ A p.1.1 q.1.2 := by
        simpa only [hij] using hchoose_mem q
      exact Set.disjoint_left.1 hd
        (hchoose_mem p) (hz ▸ hqmem)
  simpa [S] using
    (Set.encard_le_encard_of_injOn hmaps hinj)

/-- Holomorphic area inequality for a countable family of planar cells
already partitioned into injective sheets.  The only multiplicity input is
a bound on the global tagged fibre. -/
theorem tsum_lintegral_normSq_deriv_mul_comp_le_of_partitions
    (U : ι → Set ℂ) (A : ι → ℕ → Set ℂ)
    (T : ι → ℂ → ℂ) (d : ℕ) (F : ℂ → ℝ≥0∞)
    (hAmeas : ∀ i n, MeasurableSet (A i n))
    (hAdisj : ∀ i, Pairwise (Disjoint on A i))
    (hAunion : ∀ i, (⋃ n, A i n) = U i)
    (hTdiff : ∀ i, ∀ z ∈ U i, DifferentiableAt ℂ (T i) z)
    (hTinj : ∀ i n, Set.InjOn (T i) (A i n))
    (hF : Measurable F)
    (hfibre : ∀ y, (familyFibre U T y).encard ≤ d) :
    (∑' i, ∫⁻ z in U i,
        ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
          F (T i z)) ≤
      d * ∫⁻ y, F y := by
  let Ap : ι × ℕ → Set ℂ := fun p => A p.1 p.2
  let Tp : ι × ℕ → ℂ → ℂ := fun p => T p.1
  let T'p : ι × ℕ → ℂ → (ℂ →L[ℝ] ℂ) :=
    fun p z => complexRealDerivative (T p.1) z
  have hfamily :=
    tsum_lintegral_abs_det_mul_comp_le_of_injective_family
      Ap Tp T'p d F
      (fun p => hAmeas p.1 p.2)
      (fun p z hz =>
        ((((hTdiff p.1 z
          (by
            rw [← hAunion p.1]
            exact Set.mem_iUnion_of_mem p.2 hz)).hasDerivAt
          ).hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt)
      (fun p => hTinj p.1 p.2)
      hF
      (fun y => by
        exact_mod_cast
          (familyCoveringSheets_pair_encard_le_familyFibre
            U A T
            (fun i n z hz => by
              rw [← hAunion i]
              exact Set.mem_iUnion_of_mem n hz)
            hAdisj y).trans (hfibre y))
  have hrewrite :
      (∑' p : ι × ℕ, ∫⁻ z in Ap p,
          ENNReal.ofReal |(T'p p z).det| * F (Tp p z)) =
        ∑' i, ∫⁻ z in U i,
          ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
            F (T i z) := by
    rw [ENNReal.tsum_prod']
    apply tsum_congr
    intro i
    rw [← hAunion i]
    rw [lintegral_iUnion (hAmeas i) (hAdisj i)]
    apply tsum_congr
    intro n
    simp only [Ap, Tp, T'p, complexRealDerivative,
      Jacobians.Dolbeault.det_restrictScalars_smulRight,
      abs_of_nonneg (Complex.normSq_nonneg _)]
  rw [← hrewrite]
  simpa only [Ap, Tp, T'p, complexRealDerivative,
    Jacobians.Dolbeault.det_restrictScalars_smulRight,
    abs_of_nonneg (Complex.normSq_nonneg _)] using hfamily

/-- A relative local-injectivity hypothesis produces the required
countable measurable cover automatically.  The countable subcover is
obtained from second countability of the complex plane and then enumerated
by natural numbers. -/
theorem lintegral_normSq_deriv_mul_comp_le_of_locally_injectiveOn
    (U : Set ℂ) (T : ℂ → ℂ) (d : ℕ) (F : ℂ → ℝ≥0∞)
    (hU : MeasurableSet U)
    (hTdiff : ∀ z ∈ U, DifferentiableAt ℂ T z)
    (hlocal : ∀ z ∈ U, ∃ V : Set ℂ,
      IsOpen V ∧ z ∈ V ∧ Set.InjOn T (U ∩ V))
    (hF : Measurable F)
    (hfibre : ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ d) :
    (∫⁻ z in U,
        ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)) ≤
      d * ∫⁻ y, F y := by
  classical
  by_cases hUnonempty : U.Nonempty
  · choose V hVopen hzV hVinj using
      (fun z : U => hlocal z z.property)
    let W : U → Set U := fun z => Subtype.val ⁻¹' V z
    have hWnhds : ∀ z : U, W z ∈ 𝓝 z := by
      intro z
      exact ((hVopen z).preimage continuous_subtype_val).mem_nhds
        (hzV z)
    obtain ⟨t, htcount, hcover⟩ :=
      TopologicalSpace.countable_cover_nhds hWnhds
    have htnonempty : t.Nonempty := by
      obtain ⟨z, hzU⟩ := hUnonempty
      have hzcover :
          (⟨z, hzU⟩ : U) ∈ ⋃ x ∈ t, W x := by
        rw [hcover]
        exact Set.mem_univ _
      simp only [Set.mem_iUnion] at hzcover
      obtain ⟨x, hxt, _⟩ := hzcover
      exact ⟨x, hxt⟩
    letI : Encodable t := htcount.toEncodable
    letI : Inhabited t := ⟨⟨htnonempty.choose,
      htnonempty.choose_spec⟩⟩
    let enumerate : ℕ → t :=
      fun n => (Encodable.decode n).getD default
    have henumerate : Function.Surjective enumerate :=
      Encodable.surjective_decode_getD t default
    let B : ℕ → Set ℂ :=
      fun n => U ∩ V (enumerate n)
    have hBunion : (⋃ n, B n) = U := by
      apply Set.Subset.antisymm
      · intro z hz
        simp only [B, Set.mem_iUnion, Set.mem_inter_iff] at hz
        obtain ⟨n, hzU, _⟩ := hz
        exact hzU
      · intro z hzU
        have hzcover :
            (⟨z, hzU⟩ : U) ∈ ⋃ x ∈ t, W x := by
          rw [hcover]
          exact Set.mem_univ _
        simp only [Set.mem_iUnion] at hzcover
        obtain ⟨x, hxt, hzx⟩ := hzcover
        obtain ⟨n, hn⟩ := henumerate ⟨x, hxt⟩
        apply Set.mem_iUnion_of_mem n
        exact ⟨hzU, by simpa [W, hn] using hzx⟩
    apply
      lintegral_normSq_deriv_mul_comp_le_of_countable_injective_cover
        U B T d F
    · intro n
      exact hU.inter (hVopen _).measurableSet
    · exact hBunion
    · exact hTdiff
    · intro n
      exact hVinj _
    · exact hF
    · exact hfibre
  · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUnonempty
    subst U
    simp

/-- A measurable regular part suffices for the area inequality when the
complex derivative vanishes on the omitted part.  This is the form used
for holomorphic maps: remove their critical points, apply the inverse
function theorem on the regular part, and lose no Jacobian integral. -/
theorem lintegral_normSq_deriv_mul_comp_le_of_regularPart
    (U Ureg : Set ℂ) (T : ℂ → ℂ) (d : ℕ)
    (F : ℂ → ℝ≥0∞)
    (hU : MeasurableSet U) (hUreg : MeasurableSet Ureg)
    (hsub : Ureg ⊆ U)
    (hzero : ∀ z ∈ U \ Ureg, deriv T z = 0)
    (hTdiff : ∀ z ∈ U, DifferentiableAt ℂ T z)
    (hlocal : ∀ z ∈ Ureg, ∃ V : Set ℂ,
      IsOpen V ∧ z ∈ V ∧ Set.InjOn T (Ureg ∩ V))
    (hF : Measurable F)
    (hfibre : ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ d) :
    (∫⁻ z in U,
        ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)) ≤
      d * ∫⁻ y, F y := by
  let J : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)
  have hindicator :
      U.indicator J = Ureg.indicator J := by
    funext z
    by_cases hzreg : z ∈ Ureg
    · have hzU := hsub hzreg
      simp [Set.indicator_of_mem hzreg,
        Set.indicator_of_mem hzU]
    · by_cases hzU : z ∈ U
      · have hzzero := hzero z ⟨hzU, hzreg⟩
        simp [Set.indicator_of_mem hzU,
          Set.indicator_of_notMem hzreg, J, hzzero]
      · simp [Set.indicator_of_notMem hzU,
          Set.indicator_of_notMem hzreg]
  have hintegral :
      (∫⁻ z in U, J z) = ∫⁻ z in Ureg, J z := by
    rw [← lintegral_indicator hU,
      ← lintegral_indicator hUreg, hindicator]
  rw [show
    (∫⁻ z in U,
      ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)) =
        ∫⁻ z in U, J z by rfl, hintegral]
  apply
    lintegral_normSq_deriv_mul_comp_le_of_locally_injectiveOn
      Ureg T d F hUreg
  · intro z hz
    exact hTdiff z (hsub hz)
  · exact hlocal
  · exact hF
  · intro y
    exact
      (Set.encard_le_encard
        (Set.inter_subset_inter_left _ hsub)).trans (hfibre y)

/-- A nonzero complex derivative at a point of an open holomorphic domain
gives an open neighbourhood on which the map is injective. -/
theorem exists_open_injOn_of_deriv_ne_zero
    (U : Set ℂ) (T : ℂ → ℂ)
    (hU : IsOpen U) (hTdiff : DifferentiableOn ℂ T U)
    (z : ℂ) (hzU : z ∈ U) (hzderiv : deriv T z ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ Set.InjOn T V := by
  have hcontDiffOn : ContDiffOn ℂ 1 T U :=
    hTdiff.contDiffOn hU
  have hcontDiffAt : ContDiffAt ℂ 1 T z :=
    hcontDiffOn.contDiffAt (hU.mem_nhds hzU)
  have hstrict : HasStrictDerivAt T (deriv T z) z :=
    hcontDiffAt.hasStrictDerivAt (by norm_num)
  have hstrictEquiv :=
    hstrict.hasStrictFDerivAt_equiv hzderiv
  let e : OpenPartialHomeomorph ℂ ℂ :=
    hstrictEquiv.toOpenPartialHomeomorph T
  refine ⟨e.source, e.open_source, ?_, ?_⟩
  · exact hstrictEquiv.mem_toOpenPartialHomeomorph_source
  · intro x hx y hy hxy
    exact e.injOn hx hy hxy

/-- Full finite-fibre holomorphic area inequality on an open planar
domain.  Critical points are removed internally by taking the union of
the inverse-function neighbourhoods of all regular points; the Jacobian
vanishes on the omitted set. -/
theorem lintegral_normSq_deriv_mul_comp_le_of_open
    (U : Set ℂ) (T : ℂ → ℂ) (d : ℕ)
    (F : ℂ → ℝ≥0∞)
    (hU : IsOpen U)
    (hTdiff : DifferentiableOn ℂ T U)
    (hF : Measurable F)
    (hfibre : ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ d) :
    (∫⁻ z in U,
        ENNReal.ofReal (Complex.normSq (deriv T z)) * F (T z)) ≤
      d * ∫⁻ y, F y := by
  classical
  let RegularPoint :=
    {z : ℂ // z ∈ U ∧ deriv T z ≠ 0}
  choose V hVopen hzV hVinj using
    (fun z : RegularPoint =>
      exists_open_injOn_of_deriv_ne_zero
        U T hU hTdiff z z.property.1 z.property.2)
  let Ureg : Set ℂ := U ∩ ⋃ z : RegularPoint, V z
  have hUregOpen : IsOpen Ureg :=
    hU.inter (isOpen_iUnion hVopen)
  have hsub : Ureg ⊆ U := Set.inter_subset_left
  have hzero : ∀ z ∈ U \ Ureg, deriv T z = 0 := by
    intro z hz
    by_contra hne
    let r : RegularPoint := ⟨z, hz.1, hne⟩
    apply hz.2
    exact ⟨hz.1, Set.mem_iUnion_of_mem r (hzV r)⟩
  have hlocal : ∀ z ∈ Ureg, ∃ W : Set ℂ,
      IsOpen W ∧ z ∈ W ∧ Set.InjOn T (Ureg ∩ W) := by
    intro z hz
    obtain ⟨r, hzr⟩ := Set.mem_iUnion.mp hz.2
    exact ⟨V r, hVopen r, hzr,
      (hVinj r).mono Set.inter_subset_right⟩
  exact
    lintegral_normSq_deriv_mul_comp_le_of_regularPart
      U Ureg T d F hU.measurableSet hUregOpen.measurableSet
      hsub hzero
      (fun z hz => hTdiff.differentiableAt (hU.mem_nhds hz))
      hlocal hF hfibre

/-- Full finite-fibre holomorphic area inequality for a countable family
of open planar cells.  Critical points are removed in every cell, each
regular part is partitioned into countably many inverse-function sheets,
and all sheets are then counted against the single tagged global fibre.
-/
theorem tsum_lintegral_normSq_deriv_mul_comp_le_of_open_family
    (U : ι → Set ℂ) (T : ι → ℂ → ℂ)
    (d : ℕ) (F : ℂ → ℝ≥0∞)
    (hU : ∀ i, IsOpen (U i))
    (hTdiff : ∀ i, DifferentiableOn ℂ (T i) (U i))
    (hF : Measurable F)
    (hfibre : ∀ y, (familyFibre U T y).encard ≤ d) :
    (∑' i, ∫⁻ z in U i,
        ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
          F (T i z)) ≤
      d * ∫⁻ y, F y := by
  classical
  let RegularPoint (i : ι) :=
    {z : ℂ // z ∈ U i ∧ deriv (T i) z ≠ 0}
  choose V hVopen hzV hVinj using
    (fun i (z : RegularPoint i) =>
      exists_open_injOn_of_deriv_ne_zero
        (U i) (T i) (hU i) (hTdiff i)
        z z.property.1 z.property.2)
  let Ureg : ι → Set ℂ :=
    fun i => U i ∩ ⋃ z : RegularPoint i, V i z
  have hUregOpen : ∀ i, IsOpen (Ureg i) := fun i =>
    (hU i).inter (isOpen_iUnion (hVopen i))
  have hsub : ∀ i, Ureg i ⊆ U i := fun _ =>
    Set.inter_subset_left
  have hzero : ∀ i, ∀ z ∈ U i \ Ureg i,
      deriv (T i) z = 0 := by
    intro i z hz
    by_contra hne
    let r : RegularPoint i := ⟨z, hz.1, hne⟩
    apply hz.2
    exact ⟨hz.1, Set.mem_iUnion_of_mem r (hzV i r)⟩
  have hlocal : ∀ i, ∀ z ∈ Ureg i, ∃ W : Set ℂ,
      IsOpen W ∧ z ∈ W ∧
        Set.InjOn (T i) (Ureg i ∩ W) := by
    intro i z hz
    obtain ⟨r, hzr⟩ := Set.mem_iUnion.mp hz.2
    exact ⟨V i r, hVopen i r, hzr,
      (hVinj i r).mono Set.inter_subset_right⟩
  choose A hAmeas hAdisj hAunion hAinj using
    (fun i =>
      exists_countable_measurable_injective_partition
        (Ureg i) (T i) (hUregOpen i).measurableSet
        (hlocal i))
  have hfibre_reg : ∀ y,
      (familyFibre Ureg T y).encard ≤ d := by
    intro y
    exact
      (Set.encard_le_encard
        (show familyFibre Ureg T y ⊆ familyFibre U T y by
          intro p hp
          exact ⟨hsub p.1 hp.1, hp.2⟩)).trans (hfibre y)
  have harea :=
    tsum_lintegral_normSq_deriv_mul_comp_le_of_partitions
      Ureg A T d F hAmeas hAdisj hAunion
      (fun i z hz =>
        (hTdiff i).differentiableAt
          ((hU i).mem_nhds (hsub i hz)))
      hAinj hF hfibre_reg
  let J : ι → ℂ → ℝ≥0∞ := fun i z =>
    ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
      F (T i z)
  have hintegral : ∀ i,
      (∫⁻ z in U i, J i z) =
        ∫⁻ z in Ureg i, J i z := by
    intro i
    have hindicator :
        (U i).indicator (J i) =
          (Ureg i).indicator (J i) := by
      funext z
      by_cases hzreg : z ∈ Ureg i
      · have hzU := hsub i hzreg
        simp [Set.indicator_of_mem hzreg,
          Set.indicator_of_mem hzU]
      · by_cases hzU : z ∈ U i
        · have hzzero := hzero i z ⟨hzU, hzreg⟩
          simp [Set.indicator_of_mem hzU,
            Set.indicator_of_notMem hzreg, J, hzzero]
        · simp [Set.indicator_of_notMem hzU,
            Set.indicator_of_notMem hzreg]
    rw [← lintegral_indicator (hU i).measurableSet,
      ← lintegral_indicator (hUregOpen i).measurableSet,
      hindicator]
  rw [show
      (∑' i, ∫⁻ z in U i,
          ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
            F (T i z)) =
        ∑' i, ∫⁻ z in U i, J i z by rfl,
    tsum_congr hintegral]
  exact harea

end FiniteSheetArea
end SdpBounds
