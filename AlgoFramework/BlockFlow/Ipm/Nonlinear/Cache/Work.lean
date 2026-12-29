import BlockFlow.Ipm.Nonlinear.Cache.Block
import BlockFlow.Ipm.Nonlinear.Refine.Region

/-!
# Sparse work envelopes for the cached nonlinear step

The number of selected coordinates is at most the block width.
A block touches at most the union of its member-row price supports.
Consequently the update bill depends on block width times row support,
with logarithmic sampler writes, rather than on the full matrix size.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open BlockFlow.Rbcd SaddleSystem Finset

-- Sketch: Unique keys enumerate precisely the nonzero support.
theorem EntriesRep.length_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {es : Entries ℝ ι} {f : ι → ℝ} (h : EntriesRep es f) :
    es.length = (univ.filter fun j => f j ≠ 0).card := by
  have he : (es.map Prod.fst).toFinset = univ.filter (fun j => f j ≠ 0) := by
    ext j
    simp [h.keys]
  rw [← he, List.toFinset_card_of_nodup h.nodup, List.length_map]

-- Sketch: The represented row keys have exactly the row support cardinality.
theorem Data.Rep.rowLength_le {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (h : d.Rep S) {L : ℕ} (hrow : S.RowSupport L) (c : Fin S.N) :
    (d.rows c).length ≤ L := (h.rows c).length_eq.trans_le (hrow c)

-- Sketch: Every nonzero aggregate block entry belongs to the union
-- of its member row supports. Use the general arbitrary-block bound.
theorem Data.Rep.neighborLength_le {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (h : d.Rep S) {L k : ℕ} (hrow : S.RowSupport L)
    (hk : ∀ i, S.blockDim i ≤ k) (i : Fin S.q) :
    (d.neighbors i).length ≤ k*L :=
  (h.neighbors i).length_eq.trans_le (Refine.block_support hrow hk i)

/-- Uniform sparse allowance for the numeric block patch, outside
the local response service. -/
def blockFeeBound (p q k L hCost : ℕ) : ℕ :=
  6+2*k*L+k*(5+2*L)+(5+4*(Nat.log 2 (p+q+p)+2))+
    k*L*(18+2*hCost+8*(Nat.log 2 (p+q+p)+2))

-- Sketch: Bound the partial-row fold by k(5+2L) and the deduplicated
-- neighbor passes by kL times their individual allowances.
theorem blockStepFee_le {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {L k : ℕ} (hrow : S.RowSupport L)
    (hk : ∀ i, S.blockDim i ≤ k) (i : Fin S.q) (hCost : ℕ) :
    blockStepFee d i hCost ≤ blockFeeBound S.p S.q k L hCost := by
  have hm := (hd.members_length i).trans_le (hk i)
  have hn := hd.neighborLength_le hrow hk i
  have hscan : ((d.members i).map fun c => 5+2*(d.rows c).length).sum ≤ k*(5+2*L) := calc
    _ ≤ ((d.members i).map fun _ => 5+2*L).sum :=
      List.sum_le_sum fun c _ => by
        have h := hd.rowLength_le hrow c
        omega
    _ = (d.members i).length*(5+2*L) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm
  unfold blockStepFee blockFeeBound
  rw [Nat.mul_assoc 2 k L]
  have h1 := Nat.mul_le_mul_left 2 hn
  have h2 := Nat.mul_le_mul_right (18+2*hCost+8*(Nat.log 2 (S.p+S.q+S.p)+2)) hn
  omega

end BlockFlow.Ipm.Nonlinear.Cache
