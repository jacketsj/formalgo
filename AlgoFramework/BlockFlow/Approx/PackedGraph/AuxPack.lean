import BlockFlow.Approx.PackedGraph.AuxIndex
import BlockFlow.Approx.PackedGraph.SupportFair

/-!
# Zero-capacity packing of the auxiliary graph

Original internal capacities and all parent terminal-arm capacities
agree with their local counterparts. Original edges and terminal
arms omitted by the compact representation have zero capacity.
Instantiate the generic supported graph packing, enabling direct
transfer of cut guarantees and fair pair certificates.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx Finset

variable {n m k l : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable (p : IncidentPack G A k l) (c : Fin m → ℝ)

/-- Auxiliary capacity on the compact graph, with packed vertex weights. -/
noncomputable def packedAuxCap (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ) :=
  auxCap p.graph (p.cap c) (p.restrict P) p.localA γ (p.restrict sw) (p.restrict tw)

-- Sketch: The x-arm capacity is gamma times the actual parent weight,
-- including its outside-parent zero case.
omit p in
theorem auxCap_x_weight (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c P A γ sw tw (x4e_xEdge n m v) = γ * dW G c P A v := by
  rw [x4e_auxCap_xEdge, dW]
  split_ifs <;> simp

-- Sketch: The compact weight agrees at a representative inside the parent,
-- and is zero outside on both sides.
theorem weight_representative (P : Fin n → ℕ) (w : Fin k) :
    dW p.graph (p.cap c) (p.restrict P) p.localA w =
      dW G c P A (p.representative w) := by
  by_cases hw : w ∈ p.localA
  · have hv := (p.representative_inside w).mpr hw
    have he := p.weight_eq c P (p.representative w) hv
    rw [p.pack_representative] at he
    exact he
  · have hv : p.representative w ∉ A := fun h => hw ((p.representative_inside w).mp h)
    simp [dW, hw, hv]

-- Sketch: In the supported case the representative inverts the parent
-- packing, so restricted weights retain the original matching value.
theorem restrict_representative (x : Fin n → ℝ) (w : Fin k) (hw : w ∈ p.localA) :
    p.restrict x w = x (p.representative w) := by
  have he := p.restrict_pack x (p.representative w) ((p.representative_inside w).mpr hw)
  rw [p.pack_representative] at he
  exact he

-- Sketch: Original edges have the induced capacity identity; x-arms
-- have the preserved degree. Source and sink arms use the packed
-- representative value inside the parent and zero outside.
theorem packedAuxCap_eq (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    (i : Fin (l + (k + (k + k)))) :
    p.packedAuxCap c P γ sw tw i = auxCap G c P A γ sw tw (p.auxEdge i) := by
  rcases auxEdge_cases i with ⟨e, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [p.auxEdge_o, packedAuxCap, x4e_auxCap_oEdge, x4e_auxCap_oEdge]
    exact p.indCap_eq c e
  · rw [p.auxEdge_x, packedAuxCap, auxCap_x_weight, auxCap_x_weight, p.weight_representative c]
  · rw [p.auxEdge_s, packedAuxCap, x4e_auxCap_sEdge, x4e_auxCap_sEdge]
    by_cases hw : w ∈ p.localA
    · rw [if_pos hw, if_pos ((p.representative_inside w).mpr hw)]
      exact p.restrict_representative sw w hw
    · rw [if_neg hw, if_neg (fun h => hw ((p.representative_inside w).mp h))]
  · rw [p.auxEdge_t, packedAuxCap, x4e_auxCap_tEdge, x4e_auxCap_tEdge]
    by_cases hw : w ∈ p.localA
    · rw [if_pos hw, if_pos ((p.representative_inside w).mpr hw)]
      exact p.restrict_representative tw w hw
    · rw [if_neg hw, if_neg (fun h => hw ((p.representative_inside w).mp h))]

-- Sketch: The original block's tail maps by graph construction, and
-- every terminal arm has the preserved terminal tail independent of
-- its original representative.
theorem auxTail_eq (i : Fin (l + (k + (k + k)))) :
    (auxGraph p.graph).tail i = p.auxVertex ((auxGraph G).tail (p.auxEdge i)) := by
  rcases auxEdge_cases i with ⟨e, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · simp [p.auxEdge_o, x4e_tail_oEdge, p.auxVertex_cast, graph]
  · rw [p.auxEdge_x, x4e_tail_xEdge, x4e_tail_xEdge, p.auxVertex_term]
  · rw [p.auxEdge_s, x4e_tail_sEdge, x4e_tail_sEdge, p.auxVertex_term]
  · rw [p.auxEdge_t, x4e_tail_tEdge, x4e_tail_tEdge, p.auxVertex_term]

-- Sketch: The original head maps by construction. Each terminal arm's
-- representative maps to its local head by the right-inverse property.
theorem auxHead_eq (i : Fin (l + (k + (k + k)))) :
    (auxGraph p.graph).head i = p.auxVertex ((auxGraph G).head (p.auxEdge i)) := by
  rcases auxEdge_cases i with ⟨e, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · simp [p.auxEdge_o, x4e_head_oEdge, p.auxVertex_cast, graph]
  · rw [p.auxEdge_x, x4e_head_xEdge, x4e_head_xEdge, p.auxVertex_cast, p.pack_representative]
  · rw [p.auxEdge_s, x4e_head_sEdge, x4e_head_sEdge, p.auxVertex_cast, p.pack_representative]
  · rw [p.auxEdge_t, x4e_head_tEdge, x4e_head_tEdge, p.auxVertex_cast, p.pack_representative]

-- Sketch: A nonzero original-edge capacity requires both endpoints in A.
-- A nonzero arm requires its original endpoint in A, with terminal tail
-- already in auxiliary support.
omit p in
theorem auxCap_support (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    (e : Fin (m + (n + (n + n)))) (he : auxCap G c P A γ sw tw e ≠ 0) :
    (auxGraph G).tail e ∈ auxParent A ∧ (auxGraph G).head e ∈ auxParent A := by
  rcases auxEdge_cases e with ⟨i, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [x4e_tail_oEdge, x4e_head_oEdge, auxParent_cast, auxParent_cast]
    by_contra h
    exact he (by rw [x4e_auxCap_oEdge, if_neg h])
  · rw [x4e_tail_xEdge, x4e_head_xEdge, auxParent_cast]
    exact ⟨auxParent_term _ _, by_contra fun h => he (by rw [x4e_auxCap_xEdge, if_neg h])⟩
  · rw [x4e_tail_sEdge, x4e_head_sEdge, auxParent_cast]
    exact ⟨auxParent_term _ _, by_contra fun h => he (by rw [x4e_auxCap_sEdge, if_neg h])⟩
  · rw [x4e_tail_tEdge, x4e_head_tEdge, auxParent_cast]
    exact ⟨auxParent_term _ _, by_contra fun h => he (by rw [x4e_auxCap_tEdge, if_neg h])⟩

-- Sketch: Every nonzero original edge is incident and has a retained
-- index. Every nonzero arm belongs to a parent vertex, whose local
-- index recovers it through the representative. Thus omitted edges
-- cannot carry a nonzero capacity.
theorem auxEdge_omitted_zero (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    (e : Fin (m + (n + (n + n)))) (he : ¬ ∃ i, p.auxEdge i = e) :
    auxCap G c P A γ sw tw e = 0 := by
  by_contra hn
  have hs := auxCap_support c P γ sw tw e hn
  rcases auxEdge_cases e with ⟨i, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [x4e_tail_oEdge, x4e_head_oEdge, auxParent_cast, auxParent_cast] at hs
    obtain ⟨j, rfl⟩ := (p.edge_mem i).mpr (mem_filter.mpr ⟨mem_univ _, Or.inl hs.1⟩)
    exact he ⟨x4e_oEdge k l j, p.auxEdge_o j⟩
  · rw [x4e_head_xEdge, auxParent_cast] at hs
    exact he ⟨x4e_xEdge k l (p.pack v), by rw [p.auxEdge_x, p.representative_pack v hs.2]⟩
  · rw [x4e_head_sEdge, auxParent_cast] at hs
    exact he ⟨x4e_sEdge k l (p.pack v), by rw [p.auxEdge_s, p.representative_pack v hs.2]⟩
  · rw [x4e_head_tEdge, auxParent_cast] at hs
    exact he ⟨x4e_tEdge k l (p.pack v), by rw [p.auxEdge_t, p.representative_pack v hs.2]⟩

/-- The complete zero-capacity auxiliary packing contract. -/
noncomputable def auxPack (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ) :
    SupportPack (auxGraph G) (auxCap G c P A γ sw tw)
      (auxGraph p.graph) (p.packedAuxCap c P γ sw tw) :=
  ⟨auxParent A, auxParent p.localA, p.auxVertex, p.auxVertex_inside,
    p.auxVertex_injective_inside, p.auxVertex_covers, p.auxEdge,
    p.auxTail_eq, p.auxHead_eq, p.packedAuxCap_eq c P γ sw tw,
    p.auxEdge_omitted_zero c P γ sw tw, auxCap_support c P γ sw tw⟩

end BlockFlow.Gen.IncidentPack
