import BlockFlow.Impl.Fair.HierarchyPair

/-!
# Scalar work of the concrete hierarchy fair provider

Each directed call pays a sparse-row setup and a linear
sparse response/update/averaging fee per MWU round. The
two fair phases use their separate public response counts,
retaining the sharp D26 response envelope.
-/

namespace BlockFlow.Impl.Fair

open BlockFlow.Approx.Level

/-- Scalar setup and finalization independent of the MWU count. -/
def routeSetupFee (n m rows vertices edges : ℕ) : ℕ :=
  12 + 4 * m + n + vertices + edges + 5 * rows

/-- One response, update and contribution to the resulting mean. -/
def routeRoundFee (n m rows vertices : ℕ) : ℕ :=
  8 * rows + 9 + 2 * vertices + 6 * n + 5 * m + n * Nat.clog 2 n

/-- Exact decomposition of the concrete directed provider fee. -/
-- Sketch: Expand and collect the setup and per-response terms.
theorem routingFee_eq (n m rows vertices edges K : ℕ) :
    routingFee n m rows vertices edges K =
      routeSetupFee n m rows vertices edges + K * routeRoundFee n m rows vertices := by
  unfold routingFee routeSetupFee routeRoundFee solveWeightsFee weightStepFee responseFee
  ring

/-- Scalar work excluding the directed callbacks. -/
def pairOverhead (n m N : ℕ) : ℕ :=
  23 + 4 * m + 3 * n + N * (8 * m + 13) +
    m * Nat.clog 2 m + Nat.clog 2 m * (4 * m + n + 2)

/-- Exact two-callback fee decomposition. -/
-- Sketch: Expand the controller, setup and finalization fees.
theorem pairFeeWith_eq (n m N outer correction : ℕ) :
    pairFeeWith n m N outer correction =
      pairOverhead n m N + N * outer + Nat.clog 2 m * correction := by
  unfold pairFeeWith pairOverhead stepFee
  ring

/-- Uniform scalar fee of the chosen actual hierarchy method. -/
def hierarchyPairFee (B r n m rows vertices edges : ℕ) : ℕ :=
  pairFeeWith n m (fairCallsBound B r)
    (routingFee n m rows vertices edges (residualMWUBound B r))
    (routingFee n m rows vertices edges (correctionMWUBound B r))

/-- The exact fee includes one setup per directed call and the
two configured response counts, separately. -/
-- Sketch: Substitute the two fee decompositions.
theorem hierarchyPairFee_eq (B r n m rows vertices edges : ℕ) :
    hierarchyPairFee B r n m rows vertices edges =
      pairOverhead n m (fairCallsBound B r) +
      (fairCallsBound B r + Nat.clog 2 m) * routeSetupFee n m rows vertices edges +
      (fairCallsBound B r * residualMWUBound B r +
        Nat.clog 2 m * correctionMWUBound B r) * routeRoundFee n m rows vertices := by
  unfold hierarchyPairFee
  rw [pairFeeWith_eq, routingFee_eq, routingFee_eq]
  ring

/-- The hierarchy correction depth allows the sharp bound on
the combined number of actual MWU responses. -/
-- Sketch: Use the correction-depth and fair response-count estimates.
theorem hierarchyPairFee_le (B r n m rows vertices edges : ℕ)
    (hm : Nat.clog 2 m ≤ 2 * logCount B) :
    hierarchyPairFee B r n m rows vertices edges ≤
      pairOverhead n m (fairCallsBound B r) +
      (fairCallsBound B r + 2 * logCount B) * routeSetupFee n m rows vertices edges +
      fairResponsesBound B r * routeRoundFee n m rows vertices := by
  rw [hierarchyPairFee_eq]
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left hm _)) _
  · exact Nat.mul_le_mul_right _ (fairResponseCount_le B r le_rfl hm le_rfl le_rfl)

/-- Sparse row setup is linear in graph size times the overlap bound. -/
-- Sketch: Substitute the three incidence volume bounds.
theorem routeSetupFee_linear (n m rows vertices edges L : ℕ)
    (hL : 1 ≤ L) (hrows : rows ≤ 5 * L * n)
    (hv : vertices ≤ 5 * L * n) (he : edges ≤ 10 * L * m) :
    routeSetupFee n m rows vertices edges ≤ 64 * L * (n + m + 1) := by
  have hn : n ≤ L * n := by simpa using Nat.mul_le_mul_right n hL
  have hm : m ≤ L * m := by simpa using Nat.mul_le_mul_right m hL
  simp only [Nat.mul_assoc] at hrows hv he
  have hmul : 64 * L * (n + m + 1) = 64 * (L * n) + 64 * (L * m) + 64 * L := by ring
  unfold routeSetupFee
  rw [hmul]
  omega

/-- One response, including comparison sorting, is linear in
graph size times the common logarithmic overlap. -/
-- Sketch: Substitute the row volume and vertex log bounds.
theorem routeRoundFee_linear (n m rows vertices L : ℕ)
    (hL : 1 ≤ L) (hrows : rows ≤ 5 * L * n)
    (hv : vertices ≤ 5 * L * n) (hlog : Nat.clog 2 n ≤ 2 * L) :
    routeRoundFee n m rows vertices ≤ 64 * L * (n + m + 1) := by
  have hn : n ≤ L * n := by simpa using Nat.mul_le_mul_right n hL
  have hm : m ≤ L * m := by simpa using Nat.mul_le_mul_right m hL
  have hs : n * Nat.clog 2 n ≤ 2 * (L * n) := calc
    _ ≤ n * (2 * L) := Nat.mul_le_mul_left _ hlog
    _ = _ := by ring
  simp only [Nat.mul_assoc] at hrows hv
  have hmul : 64 * L * (n + m + 1) = 64 * (L * n) + 64 * (L * m) + 64 * L := by ring
  unfold routeRoundFee
  rw [hmul]
  omega

/-- The auxiliary vertex count has the same logarithmic bound
as the uniform correction depth. -/
-- Sketch: n≤B+3≤4(B+1), so two extra bits suffice.
theorem auxVertexLog_le (B n : ℕ) (hn : n ≤ B + 3) :
    Nat.clog 2 n ≤ 2 * logCount B := by
  have h : n ≤ 2 ^ (2 + Nat.clog 2 (B + 1)) := calc
    _ ≤ 4 * (B + 1) := by omega
    _ ≤ 2 ^ 2 * 2 ^ Nat.clog 2 (B + 1) := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [pow_add]
  have hlog := Nat.clog_le_of_le_pow h
  unfold logCount
  omega

/-- Near-linear explicit scalar fee with the sharp response count.
The remaining non-callback overhead is the displayed linear-scan,
sorting and logarithmic correction expression pairOverhead. -/
-- Sketch: Use the two sparse volume estimates and collect the
-- setup and MWU response multiplicities.
theorem hierarchyPairFee_linear (B r n m rows vertices edges : ℕ)
    (hlogN : Nat.clog 2 n ≤ 2 * logCount B)
    (hlogM : Nat.clog 2 m ≤ 2 * logCount B)
    (hrows : rows ≤ 5 * logCount B * n)
    (hv : vertices ≤ 5 * logCount B * n)
    (he : edges ≤ 10 * logCount B * m) :
    hierarchyPairFee B r n m rows vertices edges ≤
      pairOverhead n m (fairCallsBound B r) +
      (fairCallsBound B r + 2 * logCount B + fairResponsesBound B r) *
        (64 * logCount B * (n + m + 1)) := by
  let S := n + m + 1
  let L := logCount B
  let N := fairCallsBound B r
  have hL : 1 ≤ L := logCount_pos B
  have h1 := routeSetupFee_linear n m rows vertices edges L hL hrows hv he
  have h2 := routeRoundFee_linear n m rows vertices L hL hrows hv hlogN
  calc
    _ ≤ pairOverhead n m N + (N + 2 * L) * routeSetupFee n m rows vertices edges +
        fairResponsesBound B r * routeRoundFee n m rows vertices :=
      hierarchyPairFee_le B r n m rows vertices edges hlogM
    _ ≤ pairOverhead n m N + (N + 2 * L) * (64 * L * S) +
        fairResponsesBound B r * (64 * L * S) :=
      Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h1))
        (Nat.mul_le_mul_left _ h2)
    _ = _ := by unfold S L N; ring

/-- All local fair work outside the directed calls has linear
size per outer or correction step, including sorting. -/
-- Sketch: Bound each fixed coefficient by a common graph-size
-- factor, then collect the step counts.
theorem pairOverhead_linear (n m N : ℕ) :
    pairOverhead n m N ≤ 64 * (n + m + 1) * (N + Nat.clog 2 m + 1) := by
  let S := n + m + 1
  let d := Nat.clog 2 m
  have h0 : 23 + 4 * m + 3 * n ≤ 32 * S := by unfold S; omega
  have h1 : 8 * m + 13 ≤ 16 * S := by unfold S; omega
  have h2 : 4 * m + n + 2 ≤ 8 * S := by unfold S; omega
  have hm : m ≤ S := by unfold S; omega
  unfold pairOverhead
  change 23 + 4 * m + 3 * n + N * (8 * m + 13) + m * d +
    d * (4 * m + n + 2) ≤ 64 * S * (N + d + 1)
  calc
    _ ≤ 32 * S + N * (16 * S) + S * d + d * (8 * S) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 (Nat.mul_le_mul_left _ h1))
        (Nat.mul_le_mul_right _ hm)) (Nat.mul_le_mul_left _ h2)
    _ ≤ _ := by
      have hbase : 32 * S ≤ 64 * S := by omega
      have hn : N * (16 * S) ≤ 64 * S * N := by
        calc
          _ = 16 * (S * N) := by ring
          _ ≤ 64 * (S * N) := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      have hd : S * d + d * (8 * S) ≤ 64 * S * d := by
        calc
          _ = 9 * (S * d) := by ring
          _ ≤ 64 * (S * d) := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      have he : 64 * S * (N + d + 1) = 64 * S * N + 64 * S * d + 64 * S := by ring
      omega

end BlockFlow.Impl.Fair
