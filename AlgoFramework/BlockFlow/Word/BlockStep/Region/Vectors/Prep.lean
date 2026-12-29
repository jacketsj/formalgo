import BlockFlow.Word.BlockStep.Region.Vectors.Passes

/-! The vector `P a'` and the mass of the central cut as integer sums over a
common denominator. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.FixedGrid Engine.SignedRatio MachineKit.Control Finset
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Passes -/

abbrev PrepIn := Packet × IFrame × IVec
/-- Input, dimension, its square. -/
abbrev PrepEnv := PrepIn × ℕ × ℕ
/-- Environment and the numerators of the cut vector. -/
abbrev PrepA := PrepEnv × List Parts
/-- With the largest magnitude. -/
abbrev PrepM := PrepA × ℕ
/-- With the numerators of `u`. -/
abbrev PrepU := PrepM × List Parts

def prepEnv (z : PrepIn) : PrepEnv := (z, z.1.2.length + 2, (z.1.2.length + 2) * (z.1.2.length + 2))

def cutAt (e : PrepEnv) (i : ℕ) : Parts :=
  if e.1.2.2.1 = 0 then (0, 0) else e.1.2.2.2.getD i (0, 0)

def maxStep (e : PrepA) (m : ℕ) (i : ℕ) : ℕ := max m (absP (e.2.getD i (0, 0)))

def zeroOf (_ : PrepM) (_ : ℕ) : Parts := (0, 0)

/-- One entry of the matrix product, in row-major order. -/
def mulStep (e : PrepM) (u : List Parts) (k : ℕ) : List Parts :=
  u.set (k / e.1.1.2.1) (FixedGrid.add (u.getD (k / e.1.1.2.1) (0, 0))
    (rawMul (e.1.1.1.2.1.2.2.getD k (0, 0)) (e.1.2.getD (k % e.1.1.2.1) (0, 0))))

def dotStep (e : PrepU) (t : Parts) (i : ℕ) : Parts :=
  FixedGrid.add t (rawMul (e.1.1.2.getD i (0, 0)) (e.2.getD i (0, 0)))

def prepOut (z : PrepU × Parts) : PrepIn × (IVec × RationalWords.Words) :=
  (z.1.1.1.1.1, ((z.1.1.1.1.1.2.1.1 * z.1.1.2, z.1.2),
    (z.2, z.1.1.1.1.1.2.1.1 * z.1.1.2 * z.1.1.2)))

def prepA (z : PrepIn) : PrepA :=
  (prepEnv z, (List.range (prepEnv z).2.1).map (cutAt (prepEnv z)))

def prepM (z : PrepIn) : PrepM :=
  (prepA z, (List.range (prepEnv z).2.1).foldl (maxStep (prepA z)) 0)

def prepU (z : PrepIn) : PrepU :=
  (prepM z, (List.range (prepEnv z).2.2).foldl (mulStep (prepM z))
    ((List.range (prepEnv z).2.1).map (zeroOf (prepM z))))

def prepRun (z : PrepIn) : PrepIn × (IVec × RationalWords.Words) :=
  prepOut (prepU z, (List.range (prepEnv z).2.1).foldl (dotStep (prepU z)) (0, 0))

def cutWork (e : PrepEnv) := 3 * e.2.1 + 4
instance : Growth cutWork := by unfold cutWork; infer_instance
noncomputable def cutPass :
    VerifiedRegion (fun e : PrepEnv => (e, (List.range e.2.1).map (cutAt e))) :=
  verified_bounded(Algorithm.fillRows (fun e : PrepEnv => e.2.1) cutAt, cutWork,
    fill_cost (fun e : PrepEnv => e.2.1) cutAt)

def maxWork (x : PrepA × ℕ) := 4 * x.1.1.2.1 + 3
instance : Growth maxWork := by unfold maxWork; infer_instance
noncomputable def maxPass :
    VerifiedRegion (fun x : PrepA × ℕ =>
      (x.1, (List.range x.1.1.2.1).foldl (maxStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun e : PrepA => e.1.2.1) maxStep, maxWork,
    foldPlan_cost (fun e : PrepA => e.1.2.1) maxStep)

def zerosWork (e : PrepM) := 3 * e.1.1.2.1 + 4
instance : Growth zerosWork := by unfold zerosWork; infer_instance
noncomputable def zerosPass :
    VerifiedRegion (fun e : PrepM => (e, (List.range e.1.1.2.1).map (zeroOf e))) :=
  verified_bounded(Algorithm.fillRows (fun e : PrepM => e.1.1.2.1) zeroOf, zerosWork,
    fill_cost (fun e : PrepM => e.1.1.2.1) zeroOf)

def mulWork (x : PrepM × List Parts) := 4 * x.1.1.1.2.2 + 3
instance : Growth mulWork := by unfold mulWork; infer_instance
noncomputable def mulPass :
    VerifiedRegion (fun x : PrepM × List Parts =>
      (x.1, (List.range x.1.1.1.2.2).foldl (mulStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun e : PrepM => e.1.1.2.2) mulStep, mulWork,
    foldPlan_cost (fun e : PrepM => e.1.1.2.2) mulStep)

def dotWork (x : PrepU × Parts) := 4 * x.1.1.1.1.2.1 + 3
instance : Growth dotWork := by unfold dotWork; infer_instance
noncomputable def dotPass :
    VerifiedRegion (fun x : PrepU × Parts =>
      (x.1, (List.range x.1.1.1.1.2.1).foldl (dotStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun e : PrepU => e.1.1.1.2.1) dotStep, dotWork,
    foldPlan_cost (fun e : PrepU => e.1.1.1.2.1) dotStep)

def seedMax (e : PrepA) : PrepA × ℕ := (e, 0)
def seedDot (e : PrepU) : PrepU × Parts := (e, (0, 0))

noncomputable def prepRegion : VerifiedRegion prepRun :=
  (((((((((verified_action(prepEnv)).thenDo cutPass).thenDo (verified_action(seedMax))).thenDo
    maxPass).thenDo zerosPass).thenDo mulPass).thenDo (verified_action(seedDot))).thenDo
    dotPass).thenDo (verified_action(prepOut))).congr (fun _ => rfl)

theorem prepRegion_cost (z : PrepIn) :
    prepRegion.plan.cost z = 1 + cutWork (prepEnv z) + 1 + maxWork (prepA z, 0) +
      zerosWork (prepM z) +
      mulWork (prepM z, (List.range (prepEnv z).2.1).map (zeroOf (prepM z))) + 1 +
      dotWork (prepU z, (0, 0)) + 1 := rfl

/-! ## Values -/

theorem sum_range_mul (m n : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ range (m * n), g k = ∑ a ∈ range m, ∑ b ∈ range n, g (a * n + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ (fun a => ∑ b ∈ range n, _)]

theorem q_foldl_add (f : ℕ → Parts) (n : ℕ) :
    q ((List.range n).foldl (fun t i => FixedGrid.add t (f i)) (0, 0)) = ∑ i ∈ range n, q (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, q_add, ih,
      sum_range_succ]

theorem max_foldl (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).foldl (fun m i => max m (f i)) 0 : ℕ) = (range n).sup f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      range_add_one, sup_insert, max_comm]

/-- The row-major accumulation, entry by entry. -/
theorem mul_fold (e : PrepM) (n : ℕ) (hn : e.1.1.2.1 = n) (u : List Parts) (hu : u.length = n)
    (m : ℕ) (hm : m ≤ n * n) (i : ℕ) (hi : i < n) :
    ((List.range m).foldl (mulStep e) u).length = n ∧
    q (((List.range m).foldl (mulStep e) u).getD i (0, 0)) = q (u.getD i (0, 0)) +
      ∑ k ∈ range m, if k / n = i then
        q (e.1.1.1.2.1.2.2.getD k (0, 0)) * q (e.1.2.getD (k % n) (0, 0)) else 0 := by
  induction m with
  | zero => simp [hu]
  | succ m ih =>
    obtain ⟨hl, hv⟩ := ih (by omega)
    have hkn : m / n < n := Nat.div_lt_of_lt_mul (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (mulStep e) u = v at hl hv ⊢
    refine ⟨by simp [mulStep, hl], ?_⟩
    rw [sum_range_succ]
    unfold mulStep
    rw [hn]
    by_cases h : m / n = i
    · subst h
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
        q_add, q_rawMul, hv, if_pos rfl]
      ring
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD,
        hv, if_neg h, add_zero]

theorem row_sum (n i : ℕ) (hi : i < n) (f : ℕ → ℕ → ℚ) :
    (∑ k ∈ range (n * n), if k / n = i then f k (k % n) else 0) =
      ∑ j ∈ range n, f (i * n + j) j := by
  have h : ∀ a, ∀ b ∈ range n, (if (a * n + b) / n = i then f (a * n + b) ((a * n + b) % n)
      else 0) = if a = i then f (a * n + b) b else 0 := by
    intro a b hb
    rw [mem_range] at hb
    have hd : (a * n + b) / n = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hm : (a * n + b) % n = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [hd, hm]
  rw [sum_range_mul]
  rw [sum_congr rfl (fun a _ => sum_congr rfl (h a))]
  rw [sum_eq_single i]
  · simp
  · intro a _ ha; simp [ha]
  · simp [hi]

theorem maxAbs_fold {n : ℕ} (a : Fin n → ℚ) (d : ℚ) (hd : 0 ≤ d) (f : ℕ → ℕ)
    (h : ∀ i : Fin n, |a i| = (f i.val : ℚ) / d) :
    BlockFlow.Word.BlockStep.Region.maxAbs a = (((range n).sup f : ℕ) : ℚ) / d := by
  have go : ∀ (xs : List (Fin n)) (m : ℕ),
      xs.foldl (fun v i => if v ≤ |a i| then |a i| else v) ((m : ℚ) / d) =
        ((xs.foldl (fun m i => max m (f i.val)) m : ℕ) : ℚ) / d := by
    intro xs
    induction xs with
    | nil => intro m; rfl
    | cons i xs ih =>
      intro m
      rw [List.foldl_cons, List.foldl_cons, ← ih]
      congr 1
      have e : (if (m : ℚ) / d ≤ |a i| then |a i| else (m : ℚ) / d) = max ((m : ℚ) / d) |a i| := by
        rw [max_def]
      rw [e, h i, Nat.cast_max]
      exact (max_div_div_right hd _ _)
  have e : (List.finRange n).foldl (fun m i => max m (f i.val)) 0 = (range n).sup f := by
    rw [← max_foldl, ← List.map_coe_finRange_eq_range, List.foldl_map]
  have := go (List.finRange n) 0
  rw [e] at this
  simpa [BlockFlow.Word.BlockStep.Region.maxAbs] using this

/-! ## The kernel -/

section
variable (x : Packet) (F : IFrame) (a : IVec)

theorem cut_get (i : ℕ) (hi : i < x.size + 2) :
    (prepA (x, F, a)).2.getD i (0, 0) = cutAt (prepEnv (x, F, a)) i := by
  change ((List.range (x.size + 2)).map _).getD i _ = _
  rw [getD_range, if_pos hi]

theorem cut_vec (i : ℕ) :
    IVec.get a i = q (cutAt (prepEnv (x, F, a)) i) / a.1 := by
  unfold IVec.get cutAt
  rw [decode_q]
  change q (a.2.getD i (0, 0)) / (a.1 : ℚ) = _
  change _ = q (if a.1 = 0 then (0, 0) else a.2.getD i (0, 0)) / (a.1 : ℚ)
  split
  · rename_i h; simp [h]
  · rfl

theorem prep_value (hF : F.Shape (x.size + 2)) (ha : a.2.length = x.size + 2) :
    let out := (prepRun (x, F, a)).2
    let p := cutPrep (F.val (x.size + 2)) (a.vec (x.size + 2))
    out.1.2.length = x.size + 2 ∧ out.1.vec (x.size + 2) = p.1 ∧ decode out.2 = p.2 := by
  set n := x.size + 2 with hn
  set A : ℕ → Parts := fun i => cutAt (prepEnv (x, F, a)) i with hA
  set μ := (prepM (x, F, a)).2 with hμ
  set U := (prepU (x, F, a)).2 with hU
  have hmu : μ = (range n).sup (fun i => absP (A i)) := by
    rw [← max_foldl]
    refine List.foldl_ext _ _ _ (fun m i hi => ?_)
    rw [List.mem_range] at hi
    exact congrArg (fun p => max m (absP p)) (cut_get x F a i hi)
  have hmax : BlockFlow.Word.BlockStep.Region.maxAbs (a.vec n) = (μ : ℚ) / a.1 := by
    rw [hmu]
    refine maxAbs_fold _ _ (Nat.cast_nonneg _) _ (fun i => ?_)
    change |IVec.get a i.val| = _
    rw [cut_vec x F a, abs_div, Nat.abs_cast, absP_cast]
  have hmuA : μ = 0 ∨ a.1 ≠ 0 := by
    by_cases h : a.1 = 0
    · refine Or.inl ?_
      rw [hmu]
      refine Nat.le_zero.1 (Finset.sup_le (fun i _ => ?_))
      simp [hA, cutAt, prepEnv, h, absP]
    · exact Or.inr h
  have hnorm : ∀ i : Fin n, a.vec n i / BlockFlow.Word.BlockStep.Region.maxAbs (a.vec n) =
      q (A i) / μ := by
    intro i
    rw [hmax]
    change IVec.get a i.val / _ = _
    rw [cut_vec x F a]
    rcases hmuA with h | h
    · simp [h]
    · have : (a.1 : ℚ) ≠ 0 := by exact_mod_cast h
      rw [div_div_div_cancel_right₀ this]
  have hUi : ∀ i < n, U.length = n ∧ q (U.getD i (0, 0)) =
      ∑ j ∈ range n, q (F.2.2.getD (i * n + j) (0, 0)) * q (A j) := by
    intro i hi
    have hz : ((List.range n).map (zeroOf (prepM (x, F, a)))).length = n := by simp
    have h := mul_fold (prepM (x, F, a)) n rfl _ hz (n * n) le_rfl i hi
    refine ⟨h.1, h.2.trans ?_⟩
    rw [getD_range, if_pos hi]
    change q (0, 0) + _ = _
    rw [q_zero, zero_add]
    refine (row_sum n i hi
      (fun k j => q (F.2.2.getD k (0, 0)) * q ((prepA (x, F, a)).2.getD j (0, 0)))).trans ?_
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [cut_get x F a j hj]
  have hu : ∀ i : Fin n, decode (U.getD i.val (0, 0), F.1 * μ) =
      ∑ j, (F.val n).2 i j * (a.vec n j / BlockFlow.Word.BlockStep.Region.maxAbs (a.vec n)) := by
    intro i
    rw [decode_q, (hUi i i.isLt).2, sum_div, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hnorm, Nat.cast_mul, ← div_mul_div_comm]
    change _ = decode (F.2.2.getD (i.val * n + j.val) default, F.1) * _
    rw [decode_q]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (hUi 0 (by omega)).1
  · funext i
    change decode (U.getD i.val default, F.1 * μ) = _
    exact hu i
  · change decode ((List.range n).foldl (dotStep (prepU (x, F, a))) (0, 0), F.1 * μ * μ) = _
    change _ = ∑ i, (a.vec n i / BlockFlow.Word.BlockStep.Region.maxAbs (a.vec n)) *
      ∑ j, (F.val n).2 i j * (a.vec n j / BlockFlow.Word.BlockStep.Region.maxAbs (a.vec n))
    rw [decode_q]
    unfold dotStep
    rw [q_foldl_add, sum_div, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← hu i, hnorm, decode_q, q_rawMul, div_mul_div_comm]
    rw [show (prepU (x, F, a)).1.1.2 = (prepA (x, F, a)).2 from rfl, cut_get x F a i i.isLt]
    simp only [hA, hU]
    push_cast
    ring

end

/-! ## Bounds -/

theorem magnitude_add (p r : Parts) :
    magnitude (FixedGrid.add p r) ≤ magnitude p + magnitude r := by
  refine (normalize_magnitude _).trans ?_
  simp [magnitude]; omega

theorem foldl_add_bound (f : ℕ → Parts) (n B : ℕ) (h : ∀ i < n, magnitude (f i) ≤ B) :
    magnitude ((List.range n).foldl (fun t i => FixedGrid.add t (f i)) (0, 0)) ≤ n * B := by
  induction n with
  | zero => simp [magnitude]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.succ_mul]
    exact (magnitude_add _ _).trans
      (Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega)))

theorem mul_fold_bound (e : PrepM) (u : List Parts) (B C : ℕ)
    (h : ∀ k, magnitude (rawMul (e.1.1.1.2.1.2.2.getD k (0, 0))
      (e.1.2.getD (k % e.1.1.2.1) (0, 0))) ≤ B)
    (hu : ∀ p ∈ u, magnitude p ≤ C) (m : ℕ) :
    ∀ p ∈ (List.range m).foldl (mulStep e) u, magnitude p ≤ C + m * B := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro p hp
    rw [Nat.succ_mul]
    rcases List.mem_or_eq_of_mem_set hp with hp | rfl
    · have := ih p hp; omega
    · have h0 : magnitude (((List.range m).foldl (mulStep e) u).getD (m / e.1.1.2.1) (0, 0)) ≤
          C + m * B :=
        getD_bound (fun p => magnitude p ≤ C + m * B) _ _ _ ih (by simp [magnitude])
      exact (magnitude_add _ _).trans (by have := h m; omega)

theorem prep_bound (x : Packet) (F : IFrame) (a : IVec) (w L : ℕ) (hF : F.Le L) (ha : a.Le L) :
    (prepRun (x, F, a)).2.1.Le (10 * widthAt x w L) ∧
      ScalarLe (10 * widthAt x w L) (prepRun (x, F, a)).2.2 := by
  set W := widthAt x w L with hW
  set n := x.size + 2 with hn
  have hLW : L + 1 ≤ W := by
    have := Nat.zero_le (2 ^ x.fuelH); rw [hW]; unfold widthAt; omega
  have hnW : n ≤ 2 ^ W := by
    have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    refine h1.le.trans (Nat.pow_le_pow_right (by omega) ?_)
    have := Nat.zero_le (2 ^ x.fuelH); rw [hW, hn]; unfold widthAt; omega
  have hLp : 2 ^ L ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : ∀ i, magnitude ((prepA (x, F, a)).2.getD i (0, 0)) ≤ 2 ^ W := by
    intro i
    refine getD_bound (fun p => magnitude p ≤ 2 ^ W) _ _ _ (fun p hp => ?_) (by simp [magnitude])
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    unfold cutAt
    split
    · simp [magnitude]
    · exact getD_bound (fun p => magnitude p ≤ 2 ^ W) _ _ _
        (fun p hp => (ha.2 p hp).trans hLp) (by simp [magnitude])
  have hM : ∀ k, magnitude (F.2.2.getD k (0, 0)) ≤ 2 ^ W := fun k =>
    getD_bound (fun p => magnitude p ≤ 2 ^ W) _ _ _
      (fun p hp => (hF.2.2 p hp).trans hLp) (by simp [magnitude])
  have hμ : (prepM (x, F, a)).2 ≤ 2 ^ W := by
    change (List.range n).foldl (maxStep (prepA (x, F, a))) 0 ≤ _
    unfold maxStep
    rw [max_foldl]
    exact Finset.sup_le (fun i _ => (absP_le _).trans (hA i))
  have hU : ∀ p ∈ (prepU (x, F, a)).2, magnitude p ≤ 2 ^ (4 * W) := by
    have h := mul_fold_bound (prepM (x, F, a)) ((List.range n).map (zeroOf (prepM (x, F, a))))
      (2 ^ W * 2 ^ W) 0 (fun k => (rawMul_magnitude _ _).trans
        (Nat.mul_le_mul (hM k) (hA _))) (fun p hp => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; simp [zeroOf, magnitude]) (n * n)
    intro p hp
    refine (h p hp).trans ?_
    rw [Nat.zero_add, show 4 * W = W + W + (W + W) by omega, pow_add _ (W + W), pow_add _ W W]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hnW hnW)
  have hD : F.1 ≤ 2 ^ W := hF.1.trans hLp
  have p10 : ∀ k ≤ 10, 2 ^ (k * W) ≤ 2 ^ (10 * W) := fun k hk =>
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hk)
  have hDμ : F.1 * (prepM (x, F, a)).2 ≤ 2 ^ (2 * W) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hD hμ
  refine ⟨⟨hDμ.trans (p10 2 (by omega)), fun p hp => (hU p hp).trans (p10 4 (by omega))⟩, ?_, ?_⟩
  · change magnitude ((List.range n).foldl (dotStep (prepU (x, F, a))) (0, 0)) ≤ _
    unfold dotStep
    refine (foldl_add_bound _ n (2 ^ W * 2 ^ (4 * W)) (fun i _ => ?_)).trans ?_
    · exact (rawMul_magnitude _ _).trans (Nat.mul_le_mul (hA i)
        (getD_bound (fun p => magnitude p ≤ 2 ^ (4 * W)) _ _ _ hU (by simp [magnitude])))
    · refine (Nat.mul_le_mul_right _ hnW).trans ?_
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  · change F.1 * (prepM (x, F, a)).2 * (prepM (x, F, a)).2 ≤ _
    refine (Nat.mul_le_mul hDμ hμ).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)

noncomputable def prepKernel : PrepKernel where
  run := prepRun
  region := prepRegion
  A := 100
  e := 1
  c := 10
  keeps _ := rfl
  value x F a hF ha := prep_value x F a hF ha
  bound x F a w L _ hF ha _ _ := by
    refine ⟨?_, prep_bound x F a w L hF ha⟩
    rw [prepRegion_cost]
    change 1 + (3 * (x.size + 2) + 4) + 1 + (4 * (x.size + 2) + 3) + (3 * (x.size + 2) + 4) +
      (4 * ((x.size + 2) * (x.size + 2)) + 3) + 1 + (4 * (x.size + 2) + 3) + 1 ≤
        100 * (x.size + 3) ^ 2 * widthAt x w L ^ 1
    have h1 : 1 ≤ widthAt x w L := Nat.le_add_left _ _
    have h := Nat.mul_le_mul_left (100 * (x.size + 3) ^ 2) h1
    rw [pow_one]
    nlinarith

end BlockFlow.Word.BlockStep.Region.Vectors
