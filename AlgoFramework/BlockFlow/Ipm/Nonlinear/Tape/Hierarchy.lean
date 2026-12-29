import BlockFlow.Ipm.Nonlinear.Tape.HierarchyDraw
import BlockFlow.Ipm.Nonlinear.Tape.Remainder
import BlockFlow.Ipm.Nonlinear.Tape.BinaryTree

/-! # Complete reference hierarchy on one fair-bit source

Run the reference split law by bounded binary recursion, then
repeat on the current prefix. The exact law agrees with the
reference cut sampler. The consumption estimate is uniform over
all replies by disjoint child cardinalities.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine BlockFlow.Gen BinaryReplay BlockFlow.Approx BlockFlow.Approx.Level
open Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

noncomputable def clusterLaw (s : Prefix n) :=
  clustering (p.atPrefix s) (splitLaw (p.atPrefix s) (chainService p (hierarchyChoices p) s))

noncomputable def levelM (s : Prefix n) : Method Ret (Fin n → ℕ) :=
  treeM (clusterLaw p s) (splitM p s) (p.atPrefix s).depth univ

theorem levelM_law (s : Prefix n) :
    (levelM p s).interpret BinaryReplay.fair = drawPartition p (chainService p (hierarchyChoices p)) s := by
  exact treeM_law (clusterLaw p s) (splitM p s)
    (fun _ => PMF.uniformOfFintype (Fin 2)) (splitM_law p s)
    (p.atPrefix s).depth univ

/-- Cardinality splitting holds for every reply, including
invalid splits, since the reference recursion clips to its parent. -/
theorem cluster_card (s : Prefix n) (A : Finset (Fin n)) (e : Split n) :
    BinaryLaw.weight card ((clusterLaw p s).left A e) +
      BinaryLaw.weight card ((clusterLaw p s).right A e) ≤ A.card := by
  change (A ∩ e.U).card +
    BinaryLaw.weight card (if e.recurRight then .inl (A \ e.U) else .inr (fun _ => 0))
    ≤ A.card
  split
  · exact (card_inter_add_card_sdiff A e.U).le
  · simpa [BinaryLaw.weight] using card_le_card (inter_subset_left : A ∩ e.U ⊆ A)

noncomputable def levelBits : ℕ := p.depth * (n * p.T) * n

-- Sketch: A non-stopped node has positive cardinality. The bound
-- charges its complete global sign tape at most once per vertex.
theorem levelM_within (s : Prefix n) :
    (levelM p s).Within (fun _ => 1) (levelBits p) := by
  have hp := (splits_card (p.atPrefix s)
    (splitLaw (p.atPrefix s) (chainService p (hierarchyChoices p) s))).positive
  have hdraw (A : Finset (Fin n)) (h : (clusterLaw p s).stop A = false) :
      (splitM p s A).Within (fun _ => 1) (n * p.T * A.card) :=
    (splitM_within p s A).mono (Nat.le_mul_of_pos_right _ (hp A h))
  have hb := treeM_within (clusterLaw p s) (splitM p s) card (n*p.T) hdraw
    (fun A e _ => cluster_card p s A e) (p.atPrefix s).depth (univ : Finset (Fin n))
  have he : (p.atPrefix s).depth = p.depth := rfl
  simpa only [card_univ, Fintype.card_fin, levelBits, levelM, he] using hb

noncomputable def prefixM : ℕ → Prefix n → Method Ret (Prefix n)
  | 0, s => pure s
  | l+1, s => do
    let Q ← levelM p s
    prefixM l (s.push Q)

theorem prefixM_law (l : ℕ) (s : Prefix n) :
    (prefixM p l s).interpret BinaryReplay.fair =
      Dynamics.sampleSteps (grow (drawPartition p (chainService p (hierarchyChoices p)))) l s := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
      rw [prefixM,Method.interpret_bind,levelM_law,Dynamics.sampleSteps,grow]
      change _ = PMF.bind _ _
      rw [PMF.bind_map]
      congr 1
      funext Q
      exact ih _

theorem prefixM_within (l : ℕ) (s : Prefix n) :
    (prefixM p l s).Within (fun _ => 1) (l * levelBits p) := by
  induction l generalizing s with
  | zero => exact Method.within_pure _ _
  | succ l ih =>
      rw [prefixM]
      exact ((levelM_within p s).bind fun Q => ih (s.push Q)).mono
        (by rw [Nat.succ_mul]; omega)

noncomputable def hierarchyM : Method Ret (List (Finset (Fin n))) :=
  (fun s => (canonicalCutLayers s.labels p.levels).cuts) <$>
    prefixM p (p.levels-1) (Prefix.start n)

theorem hierarchyM_law : (hierarchyM p).interpret BinaryReplay.fair = sampleCuts p := by
  rw [hierarchyM,Method.interpret_pmf_map,prefixM_law,sampleCuts,chainLaw,cutLaw,hierarchyLaw,PMF.map_comp]
  rfl

theorem hierarchyM_within :
    (hierarchyM p).Within (fun _ => 1) ((p.levels-1) * levelBits p) :=
  (prefixM_within p (p.levels-1) (Prefix.start n)).map _

end BlockFlow.Ipm.Nonlinear.Tape
