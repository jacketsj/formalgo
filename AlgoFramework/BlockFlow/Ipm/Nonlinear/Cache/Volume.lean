import BlockFlow.Ipm.Nonlinear.Cache.RawWork

/-!
# Total sparse column and check volume

The nonzero block-price entries are witnessed by nonzero primal
rows. Summing over disjoint blocks bounds column setup and seed
work by the original row volume.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open BlockFlow.Rbcd SaddleSystem BlockSolver Finset

-- Sketch: Block fibers partition the full primal index set.
theorem blockDim_sum (S : SaddleSystem) : ∑ i, S.blockDim i = S.N := by
  unfold blockDim
  rw [sum_card_fiberwise_eq_card_filter]
  simp

-- Sketch: Each block contributes exactly two additional padding axes.
theorem dim_sum (S : SaddleSystem) : ∑ i, dim S i = 2*S.q+S.N := by
  simp_rw [dim_eq]
  rw [sum_add_distrib,blockDim_sum]
  simp [Nat.mul_comm]

-- Sketch: Every nonzero m_ij lies in the union of member row
-- supports. Bound its cardinality by the sum of row support sizes.
theorem neighborLength_le_dim {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {L : ℕ} (hrow : S.RowSupport L) (i : Fin S.q) :
    (d.neighbors i).length ≤ S.blockDim i*L := by
  classical
  rw [(hd.neighbors i).length_eq]
  let B := univ.filter (fun c => S.blk c = i)
  let J := fun c : Fin S.N => univ.filter fun j => S.M c j ≠ 0
  have hs : (univ.filter fun j => S.mBlock i j ≠ 0) ⊆ B.biUnion J := by
    intro j hj
    rw [mem_biUnion]
    by_contra hn
    apply (mem_filter.mp hj).2
    unfold mBlock
    apply sum_eq_zero
    intro c hc
    have hz : S.M c j = 0 := by
      by_contra hne
      exact hn ⟨c,hc,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
    simp [hz]
  calc
    _ ≤ (B.biUnion J).card := card_le_card hs
    _ ≤ ∑ c ∈ B, (J c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ B, L := sum_le_sum fun c _ => hrow c
    _ = _ := by simp [B,blockDim]

-- Sketch: Count the same pairs in the two possible orders.
theorem columns_neighbors_volume {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) : ∑ j, (d.columns j).length = ∑ i, (d.neighbors i).length := by
  classical
  calc
    _ = ∑ j : Fin S.p, ∑ i : Fin S.q, if S.mBlock i j ≠ 0 then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [(hd.columns j).length_eq, card_eq_sum_ones, sum_filter]
    _ = ∑ i : Fin S.q, ∑ j : Fin S.p, if S.mBlock i j ≠ 0 then (1:ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [(hd.neighbors i).length_eq, card_eq_sum_ones, sum_filter]

-- Sketch: Sum the local bounds on disjoint block fibers.
theorem columns_volume_le {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {L : ℕ} (hrow : S.RowSupport L) : ∑ j, (d.columns j).length ≤ S.N*L := by
  rw [columns_neighbors_volume hd]
  calc
    _ ≤ ∑ i, S.blockDim i*L := sum_le_sum (fun i _ => neighborLength_le_dim hd hrow i)
    _ = _ := by rw [← sum_mul,blockDim_sum]

-- Sketch: The nonconstant portion of the seed bill is a sparse
-- column scan of the bounded volume.
theorem seedFee_le {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {L : ℕ} (hrow : S.RowSupport L) :
    seedFee d ≤ 6+8*S.q+16*S.p+2*(S.N*L) := by
  have h := Nat.mul_le_mul_left 2 (columns_volume_le hd hrow)
  unfold seedFee
  rw [← mul_sum]
  omega

-- Sketch: Initialization pays four per stored entry and per column.
theorem columnsFee_le {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {L : ℕ} (hrow : S.RowSupport L) :
    ∑ j, (4*(d.columns j).length+4) ≤ 4*(S.N*L)+4*S.p := by
  rw [sum_add_distrib, ← mul_sum]
  have h := Nat.mul_le_mul_left 4 (columns_volume_le hd hrow)
  simp
  omega

-- Sketch: There are N+2q checked axes, and separate charged F calls.
theorem checkFee_eq (S : SaddleSystem) (L hCost : ℕ) (Ffee : Fin S.q → ℕ) :
    checkFee S L hCost Ffee =
      1+S.p*(5+hCost)+(∑ i,Ffee i)+(2*S.q+S.N)*(2*L+6+hCost) := by
  unfold checkFee
  rw [sum_add_distrib, ← sum_mul,dim_sum]
  omega

end BlockFlow.Ipm.Nonlinear.Cache
