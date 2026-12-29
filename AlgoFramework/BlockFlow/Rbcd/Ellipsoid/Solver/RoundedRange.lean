import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedGeometry

/-! # Bounds for the pulled-back cut root

Retaining a ball gives a uniform lower singular bound. A crude
upper growth estimate for every new transpose then yields a fixed
public dyadic range for root bisection after normal normalization. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Sketch: Evaluate the support function in the direction a at
-- the two opposite radius endpoints of the retained ball.
-- Each support displacement from the ellipsoid center is bounded
-- by the transpose-normal norm times the unit coordinate norm.
theorem transpose_lower {s : State E} {u a : E} {r : ℝ} (hr : 0<r)
    (hs : s.Valid u r) (ha : a≠0) : r*‖a‖ ≤ ‖s.transpose a‖ := by
  have hn : 0<‖a‖ := norm_pos_iff.mpr ha
  let v := (r/‖a‖) • a
  have hv : ‖v‖=r := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hn),div_mul_cancel₀ _ hn.ne']
  have hp : u+v∈Metric.closedBall u r := by rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,hv]
  have hm : u-v∈Metric.closedBall u r := by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,hv]
  obtain ⟨x,hx,hy⟩ := hs.2 hp
  obtain ⟨y,hy',hz⟩ := hs.2 hm
  have he : s.factor x-s.factor y=(2:ℝ) • v := by
    calc
      _ = (s.center+s.factor x)-(s.center+s.factor y) := by abel
      _ = (u+v)-(u-v) := by rw [← hy,← hz]
      _ = (2:ℝ) • v := by module
  have hdot : ⟪s.factor x-s.factor y,a⟫=2*r*‖a‖ := by
    rw [he,real_inner_smul_left]
    unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have hb (z : E) (hz : ‖z‖ ≤ 1) : |⟪s.factor z,a⟫| ≤ ‖s.transpose a‖ := by
    rw [hs.1]
    exact (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  rw [inner_sub_left] at hdot
  linarith [le_of_abs_le (hb x hx),neg_le_of_abs_le (hb y hy')]

-- Sketch: The two radii of the stretch are bounded by one and
-- two, and the orthogonal projection onto the unit normal has
-- norm at most the input norm. The triangle inequality is enough
-- for the coarse factor growth estimate used in the public range.
theorem stretch_upper {d : ℝ} (hd : 2 ≤ d) {u : E} (hu : ‖u‖=1) (x : E) :
    ‖stretch d u x‖ ≤ 5*‖x‖ := by
  have hp0 : 0 ≤ parallel d := by unfold parallel; positivity
  have hp1 : parallel d ≤ 1 := by unfold parallel; exact (div_le_one (by linarith)).mpr (by linarith)
  have hq0 : 0 ≤ perpendicular d := by unfold perpendicular; positivity
  have hq2 : perpendicular d ≤ 2 := by
    have h : perpendicular d^2=d^2/(d^2-1) := perpendicular_sq hd
    have hden : 0<d^2-1 := by nlinarith
    have h4 : d^2/(d^2-1) ≤ 4 := (div_le_iff₀ hden).mpr (by nlinarith)
    nlinarith
  have ha : |⟪u,x⟫| ≤ ‖x‖ := by simpa [hu] using abs_real_inner_le_norm u x
  have hv : ‖transverse u x‖ ≤ 2*‖x‖ := by
    rw [transverse_apply]
    calc
      _  ≤  ‖x‖+‖⟪u,x⟫ • u‖ := norm_sub_le _ _
      _  ≤  2*‖x‖ := by rw [norm_smul,hu,mul_one,Real.norm_eq_abs]; linarith
  rw [stretch_apply]
  calc
    _  ≤  ‖(parallel d*⟪u,x⟫) • u‖+‖perpendicular d • transverse u x‖ := norm_add_le _ _
    _  ≤  5*‖x‖ := by
      rw [norm_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp0,abs_of_nonneg hq0]
      have h1 := mul_le_mul hp1 ha (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have h2 := mul_le_mul hq2 hv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      linarith

theorem inflation_upper {d : ℝ} (hd : 2 ≤ d) : 0 ≤ inflation d ∧ inflation d ≤ 2 := by
  unfold inflation rootMargin
  constructor
  · positivity
  · have h : 1/(4*(d+1)) ≤ d := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have := (div_le_one (by linarith : 0<d)).mpr h
    linarith

variable [FiniteDimensional ℝ E]

/-- Upper growth allowance for the represented transpose. -/
def TransposeBound (s : State E) (B : ℝ) : Prop := ∀ a,‖s.transpose a‖ ≤ B*‖a‖

theorem start_bound (c : E) {R : ℝ} (hR : 0<R) : TransposeBound (start c R) R := by
  intro a
  change ‖R • a‖ ≤ R*‖a‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]

theorem rounded_bound {s : State E} {a : E} {z B : ℝ} (hd : 2 ≤ Module.finrank ℝ E)
    (ha : s.transpose a≠0) (hs : TransposeBound s B) :
    TransposeBound (roundedAdvance s a z) (16*B) := by
  have hd' : 2 ≤ (Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  let d : ℝ := Module.finrank ℝ E
  have ⟨h0,h1⟩ := inflation_upper hd'
  intro v
  change ‖inflation d • stretch d (normal s.transpose a) (s.transpose v)‖ ≤ 16*B*‖v‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
  calc
    _  ≤  2*(5*‖s.transpose v‖) := mul_le_mul h1 (stretch_upper hd' (normal_unit s.transpose ha) _) (norm_nonneg _) (by norm_num)
    _  ≤  2*(5*(B*‖v‖)) := by gcongr; exact hs v
    _  ≤  _ := by nlinarith [norm_nonneg (s.transpose v),hs v]

end BlockFlow.Rbcd.Ellipsoid.Solver
