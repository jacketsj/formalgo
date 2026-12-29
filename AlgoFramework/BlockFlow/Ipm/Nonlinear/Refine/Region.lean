import BlockFlow.Ipm.Nonlinear.Refine.Response
import BlockFlow.Rbcd.RowSupport

/-!
# Region of a nonlinear block solve

Paper §§4–5.2. A numerical block solver may replace the exact response
if its returned primal vector is interior, fixed off the selected
block, and sufficiently close to the exact response in one-norm.
The local Lipschitz hypothesis concerns the full nonlinear F.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd SaddleSystem Finset

/-- Uniform local accuracy and magnitude data for both response functions. -/
structure Region (S : SaddleSystem) (rs : Fin S.N → ℝ) (exact approx : Response S)
    (Bcut Y ε LF radius : ℝ) : Prop where
  cover : Bcut ≤ Y
  radius_pos : 0 < radius
  lip_nonneg : 0 ≤ LF
  domain : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
    S.Dom (approx r v i)
  off : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i c,
    S.blk c ≠ i → approx r v i c = r c
  bounds : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i c,
    |exact r v i c| ≤ Y ∧ |approx r v i c| ≤ Y ∧
      ∀ j, |(S.blockStep r v i (exact r v i)).2 j| ≤ Y ∧
        |(S.blockStep r v i (approx r v i)).2 j| ≤ Y
  close : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
    ∑ c with S.blk c = i, |approx r v i c - exact r v i c| ≤ ε
  lip : ∀ r, S.Dom r → (∀ c, |r c - rs c| ≤ radius) →
    ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ'

-- Sketch: Exact responses have zero local error. Their magnitudes follow
-- from the general one-step norm estimate.
theorem Region.of_exact {S : SaddleSystem} {rs : Fin S.N → ℝ} {resp : Response S}
    {Bcut Y ε LF radius : ℝ}
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (hBY : Bcut ≤ Y) (hY : 7 * (S.N + S.p + Bcut) ≤ Y)
    (hε : 0 ≤ ε) (hLF : 0 ≤ LF) (hradius : 0 < radius)
    (hlip : ∀ r, S.Dom r → (∀ c, |r c - rs c| ≤ radius) →
      ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ') :
    Region S rs resp resp Bcut Y ε LF radius := by
  refine ⟨hBY, hradius, hLF, ?_, ?_, ?_, ?_, hlip⟩
  · exact fun r v hr _ i => (hresp r v hr i).1
  · exact fun r v hr _ i => (hresp r v hr i).2.1
  · intro r v hr hreg i c
    obtain ⟨hc, hj⟩ := exact_response_bound hresp hr hreg hY i
    exact ⟨hc c, hc c, fun j => ⟨hj j, hj j⟩⟩
  · intro r v hr hreg i
    simpa using hε

-- Sketch: Every nonzero block-price entry is in the union of the supports
-- of its member rows. The cardinality of this union is bounded by the sum.
theorem block_support {S : SaddleSystem} {L k : ℕ}
    (h : S.RowSupport L) (hk : ∀ i, S.blockDim i ≤ k) (i : Fin S.q) :
    (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ k * L := by
  classical
  let B := univ.filter fun c => S.blk c = i
  let J : Fin S.N → Finset (Fin S.p) := fun c => univ.filter fun j => S.M c j ≠ 0
  have hsub : (univ.filter fun j => S.mBlock i j ≠ 0) ⊆ B.biUnion J := by
    intro j hj
    rw [mem_biUnion]
    by_contra hn
    apply (mem_filter.mp hj).2
    unfold mBlock
    apply sum_eq_zero
    intro c hc
    have hzero : S.M c j = 0 := by
      by_contra hz
      exact hn ⟨c, hc, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    simp [hzero]
  calc
    _ ≤ (B.biUnion J).card := card_le_card hsub
    _ ≤ ∑ c ∈ B, (J c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ B, L := sum_le_sum fun c _ => h c
    _ = B.card * L := by simp
    _ ≤ k * L := Nat.mul_le_mul_right _ (hk i)

end BlockFlow.Ipm.Nonlinear.Refine
