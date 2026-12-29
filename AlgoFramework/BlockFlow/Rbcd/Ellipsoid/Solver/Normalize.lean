import BlockFlow.Rbcd.Ellipsoid.Solver.DenseBridge

/-! Max-normalizing a nonzero cut leaves the same central half
space and bounds the norm independently of the unscaled oracle
normal. The scan and rescaling are opaque operations. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec
open scoped BigOperators RealInnerProductSpace

variable {V : Type} {n : Nat}

def maxStep (a : Vec V n) (v : V) (i : Fin n) : Method (OpRet V) V := do
  let w ← Method.ask (R := OpRet V) (.abs (a i))
  let larger : Bool ← Method.ask (R := OpRet V) (.le v w)
  pure (if larger then w else v)

def maxAbsM (zero : V) (a : Vec V n) : Method (OpRet V) V :=
  (List.finRange n).foldlM (maxStep a) zero

def normalizeM [Inhabited V] (a : Vec V n) : Method (OpRet V) (Vec V n) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let m ← maxAbsM zero a
  Method.gather (fun i=>Method.ask (R := OpRet V) (.div (a i) m))

theorem maxAbsM_within (zero : V) (a : Vec V n) (hCost : Nat) :
    (maxAbsM zero a).Within (opFee hCost) (2*n) := by
  unfold maxAbsM
  refine (Method.Within.foldlM (fun _=>2) ?_ _ _).mono ?_
  · intro s i
    unfold maxStep
    exact (Method.within_ask (R := OpRet V) (.abs (a i)) (opFee hCost)).bind (m:=1) fun w =>
      (Method.within_ask (R := OpRet V) (.le s w) (opFee hCost)).bind (m:=0) fun _=>Method.within_pure _ _
  · simp [List.map_const',Nat.mul_comm]

theorem normalizeM_within [Inhabited V] (a : Vec V n) (hCost : Nat) :
    (normalizeM a).Within (opFee hCost) (1+3*n) := by
  unfold normalizeM
  refine ((Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).bind (m:=2*n+n) ?_).mono (by simp only [opFee]; omega)
  intro z
  refine (maxAbsM_within (V:=V) z a hCost).bind (m:=n) fun m=> ?_
  simpa using (gather_within (b:=1) (hCost:=hCost) fun i=>Method.within_ask (R:=OpRet V) (.div (a i) m) (opFee hCost))

noncomputable def maxAbs (a : Vec ℝ n) := (List.finRange n).foldl (fun v i=>max v |a i|) 0

private theorem max_eval_list (a : Vec ℝ n) (xs : List (Fin n)) (z : ℝ) :
    evalExact (xs.foldlM (maxStep a) z)=xs.foldl (fun v i=>max v |a i|) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldlM_cons,List.foldl_cons,evalExact_bind]
    have he : evalExact (maxStep a z i)=max z |a i| := by
      unfold maxStep
      simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure,decide_eq_true_eq]
      by_cases h : z  ≤  |a i| <;> simp [h,max_def,le_of_not_ge]
    rw [he,ih]

theorem normalizeM_eval (a : Vec ℝ n) :
    evalExact (normalizeM a)=(fun i=>a i/maxAbs a) := by
  unfold normalizeM maxAbsM maxAbs
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,eval_gather]
  rw [max_eval_list]
  rfl

-- Sketch: The maximum scan starts at zero. It is always at least
-- every visited magnitude, and is either zero or a visited value.
private theorem max_scan (a : Vec ℝ n) (xs : List (Fin n)) (z : ℝ) (hz : 0 ≤ z) :
    let m := xs.foldl (fun v i=>max v |a i|) z
    z ≤ m ∧ (∀ i∈xs,|a i| ≤ m) ∧ (m=z ∨ ∃ i∈xs,m=|a i|) := by
  induction xs generalizing z with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨h0,h1,h2⟩ := ih (max z |a i|) (hz.trans (le_max_left _ _))
    refine ⟨(le_max_left _ _).trans h0,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (le_max_right _ _).trans h0
      · exact h1 j hj
    · rcases h2 with h2|⟨j,hj,h2⟩
      · rw [List.foldl_cons,h2]
        by_cases he : z ≤ |a i|
        · exact Or.inr ⟨i,List.mem_cons_self,max_eq_right he⟩
        · exact Or.inl (max_eq_left (le_of_not_ge he))
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,h2⟩

theorem maxAbs_spec (a : Vec ℝ n) : 0 ≤ maxAbs a ∧ (∀ i,|a i| ≤ maxAbs a) ∧
    (maxAbs a=0 ∨ ∃ i,maxAbs a=|a i|) := by
  obtain ⟨h0,h1,h2⟩ := max_scan a (List.finRange n) 0 le_rfl
  refine ⟨h0,fun i=>h1 i (List.mem_finRange i),?_⟩
  rcases h2 with h|⟨i,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,h⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def normalized (b : OrthonormalBasis (Fin n) ℝ E) (a : E) : E :=
  (maxAbs (coordinates b a))⁻¹ • a

theorem maxAbs_pos (b : OrthonormalBasis (Fin n) ℝ E) {a : E} (ha : a≠0) :
    0 < maxAbs (coordinates b a) := by
  obtain ⟨h0,h1,_⟩ := maxAbs_spec (coordinates b a)
  apply lt_of_le_of_ne h0
  intro he
  have hn : ∀ i,coordinates b a i=0 := fun i => abs_eq_zero.mp (le_antisymm (he ▸ h1 i) (abs_nonneg _))
  apply ha
  rw [← b.sum_repr a]
  simp only [coordinates] at hn
  simp [hn]

-- Sketch: Positive scaling preserves the halfspace, and at least
-- one scaled coordinate has absolute value one. The others have
-- magnitudes at most one, so the squared norm is at most n.
theorem normalized_spec (b : OrthonormalBasis (Fin n) ℝ E) {a : E} (ha : a≠0) (x : E) :
    (⟪normalized b a,x⟫ ≤ 0 ↔ ⟪a,x⟫ ≤ 0) ∧ 1 ≤ ‖normalized b a‖ ∧ ‖normalized b a‖ ≤ n := by
  let m := maxAbs (coordinates b a)
  have hm := maxAbs_pos b ha
  obtain ⟨_,hmax,hw⟩ := maxAbs_spec (coordinates b a)
  have hc (i : Fin n) : |coordinates b (normalized b a) i|=|coordinates b a i|/m := by
    unfold normalized
    simp only [coordinate_inner,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hm)]
    rw [div_eq_mul_inv,mul_comm]
  have hbound (i : Fin n) : |coordinates b (normalized b a) i| ≤ 1 := by rw [hc,div_le_one hm]; exact hmax i
  obtain ⟨i,hi⟩ := hw.resolve_left hm.ne'
  have hunit : |coordinates b (normalized b a) i|=1 := by rw [hc,← hi,div_self hm.ne']
  have hs : ‖normalized b a‖^2=∑ i,coordinates b (normalized b a) i^2 := by
    rw [← real_inner_self_eq_norm_sq,← dot_coordinates b]
    simp [pow_two]
  have hlo : 1 ≤ ‖normalized b a‖ := by
    have h := abs_real_inner_le_norm (b i) (normalized b a)
    rw [← coordinate_inner,b.orthonormal.norm_eq_one,one_mul,hunit] at h
    exact h
  have hs' : ‖normalized b a‖^2 ≤ n := by
    rw [hs]
    calc
      _  ≤  ∑ _i : Fin n,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr (hbound j)
        simpa [sq_abs] using h
      _ = _ := by simp
  refine ⟨?_,hlo,by nlinarith [sq_nonneg (‖normalized b a‖-1)]⟩
  unfold normalized
  rw [real_inner_smul_left]
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) (mul_pos (inv_pos.mpr hm) hn)
  · exact fun h=>mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hm.le) h

theorem normalizeM_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (a : E) :
    evalExact (normalizeM (coordinates b a))=coordinates b (normalized b a) := by
  rw [normalizeM_eval]
  funext i
  simp only [normalized,coordinate_inner,real_inner_smul_right,div_eq_mul_inv,mul_comm]

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
