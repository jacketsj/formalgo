import BlockFlow.Impl.Fair.PairWords.SparsePackedPrice
import BlockFlow.Spec.GridWidthBounds

/-! The validity conditions of the actual fair schedule suffice for
all magnitude-dependent charges in the sparse price. Only the lengths
of the stored tables enter the structural factor. -/
namespace BlockFlow.Impl.Fair.PairWords

open Engine BlockFlow.Spec BlockFlow.Gen
open SparseArithmetic

variable {n m L d w l r v : Nat} {p : Data n m L}

-- The denominator evolves through products of shared iteration factors.
theorem Valid.common_grid (h : Valid p d w l r v) : GridSize p.B p.last.common := by
  have hd : GridSize (p.den d l) p.D := h.grid.mul
    ((show GridSize (1+l) (Grid.factor p.k) from
      ⟨Grid.factor_pos _,Grid.factor_bound h.outer.rounds⟩).pow p.N)
  have hseed : GridSize (p.den d l+(l+5)) p.last.seedGrid := hd.mul
    ((show GridSize l p.ε.den from ⟨p.ε.den_pos,h.ε.2.le⟩).mul
      (show GridSize 5 24 from ⟨by decide,by decide⟩))
  exact (hseed.mul ((show GridSize (1+l) (Grid.factor p.K) from
    ⟨Grid.factor_pos _,Grid.factor_bound h.rounds⟩).pow (Nat.clog 2 m))).mono h.denominator

theorem Valid.common_width (h : Valid p d w l r v) :
    gridWidth p.last.common (m*(2*2^p.B)) ≤ p.W := by
  have hB : l≤p.B := by have h' := h.params; omega
  have hW : 4*p.B+6≤p.W := h.outer.space
  have hM : m*(2*2^p.B) ≤ 2^(l+(1+p.B)) :=
    bits_mul_le h.outer.edges (by rw [pow_add,pow_one])
  exact (gridWidth_le_bits h.common_grid.2 hM).trans (by omega)

-- This auxiliary key envelope uses a common bound on row and vertex counts.
theorem key_log_le {n L b : Nat} (hn : n≤2^b) (hL : L≤2^b) :
    (n*(L+2)+(L+1)).log2 ≤ 2*b+3 := by
  have h₁ : L+1≤2^(b+1) := by
    rw [pow_succ]
    have h : 1≤2^b := Nat.one_le_two_pow
    omega
  have h₂ : L+2≤2^(b+2) := by
    rw [pow_add]
    have h : 1≤2^b := Nat.one_le_two_pow
    simp only [Nat.reducePow]
    omega
  have h₃ : n*(L+2)≤2^(b+(b+2)) := bits_mul_le hn h₂
  have h₄ : L+1≤2^(b+(b+2)) := h₁.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h₅ : n*(L+2)+(L+1)≤2^((b+(b+2))+1) := by
    rw [pow_succ]
    omega
  have he : (b+(b+2))+1=2*b+3 := by omega
  rw [he] at h₅
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h₅).trans_eq (Nat.log_pow (by decide) _)

namespace Retained

-- All width and count parameters are bounded independently by b.
-- The extra row-envelope assumption bounds the radix key length.
theorem sparse_work (h : Valid p l w l r v) {b : Nat}
    (hW : p.W≤b) (hN : p.N≤b) (hk : p.k≤b) (hK : p.K≤b)
    (hL : L≤2^b) :
    work (input p) ≤ Packed.fairUnit (4*(b+1))*span n m L p.rows.vertexSize p.rows.edgeSize := by
  let c := 4*(b+1)
  have hB : p.B≤p.W := by
    have h' : 4*p.B+6≤p.W := h.outer.space
    omega
  have hl : l≤p.B := by have h' := h.params; omega
  have hv : v≤p.B := by have h' := h.params; omega
  have hbc : b≤c := by unfold c; omega
  have hb := hB.trans hW
  have hlt := hl.trans hb
  have hn : n≤2^b := h.outer.vertices.trans (Nat.pow_le_pow_right (by decide) hlt)
  have hj := (key_log_le hn hL).trans (show 2*b+3≤c by unfold c; omega)
  have hd := (Nat.clog_le_of_le_pow h.outer.edges).trans (hlt.trans hbc)
  have hw := hW.trans hbc
  have hf := Packed.budget_sparse p l v hw (hb.trans hbc) (hlt.trans hbc)
    (hv.trans (hb.trans hbc)) (hN.trans hbc) (hk.trans hbc) (hK.trans hbc)
    hd hj (h.common_width.trans hw)
  exact (work_le h).trans (le_trans (by omega) hf)

end Retained
end BlockFlow.Impl.Fair.PairWords
