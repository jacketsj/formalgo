import BlockFlow.Ipm.Driver.InitialBudget
import BlockFlow.Ipm.Transport
import BlockFlow.Ipm.Nonlinear.Refine.Region

/-!
# Native nonlinear saddle numbering and block dimensions

Paper §4. A flow and a slack are separate scalar blocks, while the
loads of a cost block are a single vector block. The arbitrary cost
block width and cut overlap give the sparse sampler support bound.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep Finset

variable {I : BlockInstance}

/-- Public bound on all blocks in the original instance. -/
def BlockWidth (I : BlockInstance) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ b : Fin I.K, (univ.filter fun j : Fin I.J => I.block j = b).card ≤ k

-- Sketch: Decode the primal and block indices through the native
-- equivalences. Inject each block into its singleton or load fiber.
theorem system_blockDim_with {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    {cuts : List (Finset (Fin (I.n + I.m)))} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {h α mu : ℝ} {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)
    {k : ℕ} (hk : BlockWidth I k) (i : Fin (systemWith X y st gC cuts eC eP eB hyp hτ).q) :
    (systemWith X y st gC cuts eC eP eB hyp hτ).blockDim i ≤ k := by
  classical
  let S := systemWith X y st gC cuts eC eP eB hyp hτ
  let e := eC.symm
  let b := eB.symm i
  let B := univ.filter fun c : Fin S.N => S.blk c = i
  have hb (c : Fin S.N) (hc : c ∈ B) : blkOf I (e c) = b := by
    have h' : eB (blkOf I (e c)) = i := (mem_filter.mp hc).2
    exact eB.injective (h'.trans (Equiv.apply_symm_apply _ i).symm)
  change B.card ≤ k
  rcases hcase : b with flow | slack | g
  · refine (card_le_card_of_injOn e (t := {Sum.inl flow}) ?_ e.injective.injOn).trans ?_
    · intro c hc
      have hc' := hb c hc
      rw [hcase] at hc'
      rcases he : e c with f | s | j <;> simp_all [blkOf]
    · simpa using hk.1
  · refine (card_le_card_of_injOn e (t := {Sum.inr (Sum.inl slack)}) ?_ e.injective.injOn).trans ?_
    · intro c hc
      have hc' := hb c hc
      rw [hcase] at hc'
      rcases he : e c with f | s | j <;> simp_all [blkOf]
    · simpa using hk.1
  · let J := univ.filter fun j : Fin I.J => I.block j = g
    let T : Finset I.Coord := J.image (fun j => Sum.inr (Sum.inr j))
    refine (card_le_card_of_injOn e (t := T) ?_ e.injective.injOn).trans
      (card_image_le.trans (hk.2 g))
    intro c hc
    have hc' := hb c hc
    rw [hcase] at hc'
    rcases he : e c with f | s | j
    · simp [he, blkOf] at hc'
    · simp [he, blkOf] at hc'
    · simp [he, blkOf] at hc'
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hc'⟩)

/-- `system_blockDim_with` in the arbitrary numbering. -/
theorem system_blockDim {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    {cuts : List (Finset (Fin (I.n + I.m)))} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)
    {k : ℕ} (hk : BlockWidth I k) (i : Fin (system X y st gC cuts hyp hτ).q) :
    (system X y st gC cuts hyp hτ).blockDim i ≤ k :=
  system_blockDim_with (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _)
    y st hyp hτ hk i

-- Sketch: The flow and slack supports come from their split endpoints.
-- Union the row supports within each load block using its width bound.
theorem system_block_support_with {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    {cuts : List (Finset (Fin (I.n + I.m)))} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {h α mu : ℝ} {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)
    {k overlap : ℕ} (hk : BlockWidth I k)
    (hc : Gen.CutCoords.Overlap cuts overlap)
    (i : Fin (systemWith X y st gC cuts eC eP eB hyp hτ).q) :
    (univ.filter fun j => (systemWith X y st gC cuts eC eP eB hyp hτ).mBlock i j ≠ 0).card ≤
      k * (2 * overlap + 1) :=
  block_support (system_rowSupport_with hc) (system_blockDim_with y st hyp hτ hk) i

/-- `system_block_support_with` in the arbitrary numbering. -/
theorem system_block_support {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    {cuts : List (Finset (Fin (I.n + I.m)))} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)
    {k overlap : ℕ} (hk : BlockWidth I k)
    (hc : Gen.CutCoords.Overlap cuts overlap)
    (i : Fin (system X y st gC cuts hyp hτ).q) :
    (univ.filter fun j => (system X y st gC cuts hyp hτ).mBlock i j ≠ 0).card ≤
      k * (2 * overlap + 1) :=
  system_block_support_with (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _)
    y st hyp hτ hk hc i

end BlockFlow.Ipm.Nonlinear.Refine
