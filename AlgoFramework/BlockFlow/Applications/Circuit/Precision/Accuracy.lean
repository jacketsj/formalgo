import BlockFlow.Applications.Circuit.Precision.Derivative
import BlockFlow.Applications.Circuit.Precision.Backward
import BlockFlow.Applications.Circuit.Reverse.Gradient

/-! # Value and partial derivative error for the rounded circuit

The forward table and the complementary reverse splits are evaluated
at the supplied local accuracies. Only the relative value error is
multiplicative. The normalized reverse error is absolute, so that
cancellation of positive and negative derivative paths remains safe.
-/
namespace BlockFlow.Applications.Circuit.Precision

open Gen.Curvature

variable {J : Nat}

noncomputable def normalized (c : Circuit J) (x : Fin J → ℝ)
    (round split transfer : ℝ → ℝ) : Vector ℝ J :=
  let v := forward round x c.dag
  let p := routes split c.dag v
  Routes.backward transfer p ((Vector.replicate c.size 0).set c.out.val 1)
    (Vector.replicate J 0)

noncomputable def gradient (c : Circuit J) (x : Fin J → ℝ)
    (round split transfer : ℝ → ℝ) : Fin J → ℝ :=
  fun j => value c x round * (normalized c x round split transfer)[j.val] / x j

theorem basis_abs (j : Fin J) (i : Fin J) : |(Pi.single j (1 : ℝ) : Fin J → ℝ) i| ≤ 1 := by
  by_cases h : i = j
  · subst i; simp
  · simp [Pi.single_eq_of_ne h]

theorem coordinate_deriv (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant) (j : Fin J) :
    deriv (c.dag.vertexLine x (fun k => x k*(Pi.single j (1 : ℝ) : Fin J → ℝ) k) c.out) 0 =
      x j*costGrad c.cost x j := by
  have hd : ContDiffAt ℝ 2 c.cost x := (c.contDiffOn_cost hs).contDiffAt
    (Filter.mem_of_superset (posOrthant_isOpen.mem_nhds hx) posOrthant_subset_nonneg)
  let h := fun k => x k*(Pi.single j (1 : ℝ) : Fin J → ℝ) k
  have he : h = x j • Pi.single j (1 : ℝ) := by
    funext k
    by_cases hk : k = j
    · subst k; simp [h]
    · simp [h,Pi.single_eq_of_ne hk]
  have hl := hasDerivAt_line c.cost x h 0 (by simpa using hd)
  change deriv (fun t : ℝ => c.cost (x+t•h)) 0 = _
  rw [hl.deriv]
  simp only [zero_smul,add_zero,he,map_smul,smul_eq_mul,costGrad]

theorem exact_normalized (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant) (j : Fin J) :
    (Routes.tangents (Pi.single j 1) (routes id c.dag (c.dag.values x)))[c.out.val] =
      x j*costGrad c.cost x j/c.cost x := by
  rw [exact_tangents c.dag x (Pi.single j 1) hs hx (basis_abs j),
    coordinate_deriv c x hs hx j]
  rfl

-- Sketch: Pair the rounded reverse accumulation with the coordinate
-- basis. Its transfer error is bounded by the global degree, and its
-- approximate normalized tangent differs from the exact tangent by
-- the complementary-split estimate. Add these absolute errors.
theorem normalized_error (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (round split transfer : ℝ → ℝ) {η δ ε : ℝ}
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hr : Rounds η round) (hsp : Split δ split) (ht : AbsRounds ε transfer)
    (hsmall : 2*((c.size : ℝ)*η*Q) ≤ 1) (j : Fin J) :
    |(normalized c x round split transfer)[j.val]-x j*costGrad c.cost x j/c.cost x| ≤
      2*(c.size : ℝ)*Q*(6*((c.size : ℝ)*η*Q)+δ+ε) := by
  let E := (c.size : ℝ)*η*Q
  let dir : Fin J → ℝ := Pi.single j 1
  let p := routes id c.dag (c.dag.values x)
  let q := routes split c.dag (forward round x c.dag)
  have hrel := table_rel c.dag x round hη hr hs (fun j => (hx j).le) Q hdegree
  have hp : p.Fits c.dag.degrees := routes_fit c.dag _ (fun i => (hrel i).nonneg) id split_id
  have hq : q.Fits c.dag.degrees := routes_fit c.dag _
    (fun i => (hrel i).approx_nonneg) split hsp
  have hnear : p.Near (6*E+δ) q := routes_near c.dag _ _ (by positivity)
    hsmall split hsp hrel
  have hv := Routes.tangent_bound q c.dag.degrees hq dir (basis_abs j)
  have hqle : ∀ i : Fin c.size, |(Routes.tangents dir q)[i.val]| ≤ (Q : ℝ) :=
    fun i => (hv i).trans (by exact_mod_cast hdegree i)
  have hxle : ∀ i, |dir i| ≤ (Q : ℝ) := fun i =>
    (basis_abs j i).trans (by exact_mod_cast hQ)
  have hb := Routes.backward_pair q transfer ε Q hε (Nat.cast_nonneg Q) ht
    ((Vector.replicate c.size 0).set c.out.val 1) (Vector.replicate J 0) dir hqle hxle
  rw [Reverse.dot_seed,Reverse.dot_zero,add_zero] at hb
  have hb' : |(normalized c x round split transfer)[j.val]-
      (Routes.tangents dir q)[c.out.val]| ≤ 2*(c.size : ℝ)*ε*Q := by
    have he := Reverse.dot_basis (normalized c x round split transfer) j
    change Reverse.dot (normalized c x round split transfer) dir =
      (normalized c x round split transfer)[j.val] at he
    change |Reverse.dot (normalized c x round split transfer) dir-
      (Routes.tangents dir q)[c.out.val]| ≤ _ at hb
    rw [he] at hb
    exact hb
  have ht' := Routes.tangent_near hnear c.dag.degrees hp hq
    (by positivity) dir (basis_abs j) c.out
  have htQ : |(Routes.tangents dir q)[c.out.val]-(Routes.tangents dir p)[c.out.val]| ≤
      (2*(c.size : ℝ)*(6*E+δ))*Q :=
    ht'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdegree c.out) (by positivity))
  rw [show (Routes.tangents dir p)[c.out.val] = x j*costGrad c.cost x j/c.cost x
    from exact_normalized c x hs hx j] at htQ
  calc
    _ ≤ |(normalized c x round split transfer)[j.val]-(Routes.tangents dir q)[c.out.val]|+
        |(Routes.tangents dir q)[c.out.val]-x j*costGrad c.cost x j/c.cost x| := abs_sub_le _ _ _
    _ ≤ 2*(c.size : ℝ)*ε*Q+2*(c.size : ℝ)*(6*E+δ)*Q := add_le_add hb' htQ
    _ = _ := by dsimp [E]; ring

/-- A zero vertex carries no unnormalized derivative. This equation
also holds for a positive value by cancellation. -/
theorem normalized_scale (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant) (j : Fin J) :
    c.cost x*(x j*costGrad c.cost x j/c.cost x) = x j*costGrad c.cost x j := by
  by_cases hz : c.cost x = 0
  · let hdir := fun i => x i*(Pi.single j (1 : ℝ) : Fin J → ℝ) i
    have hb := c.dag.jet_bounds x hdir hs hx (fun i => by
      simp only [hdir,abs_mul,abs_of_nonneg (hx i).le]
      exact (mul_le_mul_of_nonneg_left (basis_abs j i) (hx i).le).trans_eq (mul_one _)) c.out
    have he : (Bounds.jet (c.dag.vertexLine x hdir c.out)).value = 0 := by
      simpa [Bounds.jet,DAG.vertexLine,Circuit.cost] using hz
    have hd := (hb.zero_fields he).1
    change deriv (c.dag.vertexLine x (fun k => x k*(Pi.single j (1 : ℝ) : Fin J → ℝ) k) c.out) 0 = 0 at hd
    rw [coordinate_deriv c x hs hx j] at hd
    simp [hz,hd]
  · field_simp [hz]

theorem normalized_bound (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant) (j : Fin J) :
    |x j*costGrad c.cost x j/c.cost x| ≤ (c.formalDegree : ℝ) := by
  rw [← exact_normalized c x hs hx j]
  have hf := routes_fit c.dag (c.dag.values x)
    (fun i => c.dag.values_nonneg hs (fun j => (hx j).le) i) id split_id
  exact Routes.tangent_bound _ c.dag.degrees hf _ (basis_abs j) c.out

/-- Final derivative error relative to the cost itself, allowing
exact or approximate derivatives to vanish by cancellation. -/
theorem gradient_error (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (round split transfer : ℝ → ℝ) {η δ ε : ℝ}
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hr : Rounds η round) (hsp : Split δ split) (ht : AbsRounds ε transfer)
    (hsmall : 2*((c.size : ℝ)*η*Q) ≤ 1) (j : Fin J) :
    let E := (c.size : ℝ)*η*Q
    let B := 2*(c.size : ℝ)*Q*(6*E+δ+ε)
    |gradient c x round split transfer j-costGrad c.cost x j| ≤
      (4*B+3*E*Q)*c.cost x/x j := by
  let E := (c.size : ℝ)*η*Q
  let B := 2*(c.size : ℝ)*Q*(6*E+δ+ε)
  let y := c.cost x
  let Y := value c x round
  let t := x j*costGrad c.cost x j/y
  let T := (normalized c x round split transfer)[j.val]
  have hE : 0 ≤ E := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrel : Rel E y Y := value_rel c x round hη hr hs (fun i => (hx i).le) |>.mono
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hdegree c.out) (by positivity))
  have hY := hrel.approx_nonneg
  have hy := hrel.nonneg
  have hyerr := hrel.abs_error hE (by linarith)
  have hYT : |T-t| ≤ B :=
    normalized_error c x hs hx Q hQ hdegree round split transfer hη hδ hε hr hsp ht hsmall j
  have htQ : |t| ≤ (Q : ℝ) := (normalized_bound c x hs hx j).trans (by exact_mod_cast hdegree c.out)
  have hYle : Y ≤ 4*y := by
    have he := (abs_le.mp hyerr).2
    have hm := mul_le_mul_of_nonneg_right (show 3*E ≤ 3 by linarith) hy
    linarith
  have hscale : y*t = x j*costGrad c.cost x j := normalized_scale c x hs hx j
  have hprod : |Y*T-y*t| ≤ (4*B+3*E*Q)*y := by
    rw [show Y*T-y*t = Y*(T-t)+(Y-y)*t by ring]
    calc
      _ ≤ |Y*(T-t)|+|(Y-y)*t| := abs_add_le _ _
      _ ≤ (4*y)*B+(3*E*y)*Q := by
        rw [abs_mul,abs_mul,abs_of_nonneg hY]
        exact add_le_add (mul_le_mul hYle hYT (abs_nonneg _) (by positivity))
          (mul_le_mul hyerr htQ (abs_nonneg _) (by positivity))
      _ = _ := by ring
  change |Y*T/x j-costGrad c.cost x j| ≤ (4*B+3*E*Q)*y/x j
  rw [show Y*T/x j-costGrad c.cost x j = (Y*T-y*t)/x j by
    rw [hscale]
    field_simp [(hx j).ne'],abs_div,abs_of_nonneg (hx j).le]
  exact div_le_div_of_nonneg_right hprod (hx j).le

end BlockFlow.Applications.Circuit.Precision
