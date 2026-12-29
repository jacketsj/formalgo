import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Volume
import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.WorkBound

/-! Actual sparse structural work of the crossing construction.
The only key factor is logarithmic in the supplied vertex, edge
and cut counts. Prefix and output volumes are paid on every
represented source, with arbitrary repetitions of cut members. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library Engine.Library.FlatRuns BlockFlow.Impl

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

private theorem radix_bound_nat (a b W : ℕ) (ha : a ≤ 2^W) (hb : b ≤ 4*2^W) :
    (a*b).log2+1 ≤ 2*W+3 := by
  have hp : a*b ≤ 2^(2*W+2) := by
    calc
      _ ≤ 2^W*(4*2^W) := Nat.mul_le_mul ha hb
      _ = _ := by rw [show 2*W+2=W+W+2 by omega,pow_add,pow_add]; ring
  have hs : a*b < 2^(2*W+3) := by
    rw [show 2*W+3=(2*W+2)+1 by omega,pow_succ]
    have := Nat.pow_pos (n:=2*W+2) (by decide : 0 < 2)
    omega
  by_cases h : a*b=0
  · simp [h]
  · have := (Nat.log2_lt h).mpr hs
    omega

/-- The digit budget is bounded by twice the public dimension
width plus fixed framing digits. -/
-- Sketch: Every labeled key is below the product of two public
-- dimensions, with one extra digit for their summed radix.
theorem radixBits_source (W : ℕ) (hn : n≤2^W) (hm : m≤2^W) (hL : L≤2^W) :
    radixBits (sourceInput x)≤2*W+3 := by
  rw [sourceInput_rep]
  unfold radixBits memberBase edgeBase vertices edges cutCount pack sourceMembers
  simp only [List.length_ofFn,max_le_iff]
  have hp := Nat.pow_pos (n:=W) (by decide : 0 < 2)
  exact ⟨radix_bound_nat L (n+m+1) W hL (by omega),
    radix_bound_nat L (m+m+1) W hL (by omega)⟩

private theorem combine_volume (D A C V L W : ℕ) (hd : D≤2*W+3) (ha : A≤V) (hc : C≤2*V) :
    (5*D+29)*A+(5*D+27)*C+16*L+36*D+129≤
      (30*W+128)*V+16*L+72*W+237 := by
  calc
    _ ≤ (5*(2*W+3)+29)*V+(5*(2*W+3)+27)*(2*V)+16*L+36*(2*W+3)+129 := by
      gcongr
    _ = _ := by ring

/-- Work is bounded by the degree-weighted actual member volume,
times the public key width, plus a linear row initialization. -/
-- Sketch: Apply local expansion/run bounds to the actual
-- represented source and use the incident-row volume estimate.
theorem source_work_le (hi : ∀ u e,e∈x.inc u ↔ x.tail e=u ∨ x.head e=u)
    (W : ℕ) (hn : n≤2^W) (hm : m≤2^W) (hL : L≤2^W) :
    work (sourceInput x)≤(30*W+128)*Point.volume x+16*L+72*W+237 := by
  have hl : cutCount (sourceInput x)=L := by
    rw [sourceInput_rep]
    simp [cutCount,pack,sourceMembers]
  have h := work_le (sourceInput x)
  rw [hl] at h
  exact h.trans (combine_volume _ _ _ _ _ _ (radixBits_source x W hn hm hL)
    (member_volume_source x) (candidate_volume_source x hi))

end BlockFlow.Impl.Finite.Outer.CutEventsWords
