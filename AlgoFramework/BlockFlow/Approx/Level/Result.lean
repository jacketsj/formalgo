import BlockFlow.Approx.Level.Recursion

/-!
# L10: one level under a conditional split guarantee

LRW §5.4, Theorem 5.1. Disjoint children have total size at most
the parent size. With a uniform conditional split error δ, the total
failure bound is n D δ where D is the recursion depth limit.
-/

namespace BlockFlow.Approx.Level

open Engine BlockFlow.Gen.CutCoords Finset
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The two hierarchy obligations for appending a single partition. -/
structure Success (G : Digraph n m) (c : Fin m → ℝ) (P Q : Fin n → ℕ)
    (α β : ℝ) : Prop where
  mixing : MixesSimul G c (fun C : Clusters Q => mixWeight G c P C.1) α
  routing : ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ degIn G c (CrossP G P) v / 2) ∧
    Routable G c (fun v => t v - degIn G c (CrossP G Q) v) β

-- Sketch: Both conditions are monotone in their congestion budgets.
theorem Success.mono {P Q : Fin n → ℕ} {α β α' β' : ℝ} (h : Success G c P Q α β)
    (hc : ∀ e, 0 ≤ c e) (hα : α ≤ α') (hβ : β ≤ β') : Success G c P Q α' β' where
  mixing b hb := route_mono G c hc hα (h.mixing b hb)
  routing := by
    obtain ⟨t, ht, hr⟩ := h.routing
    exact ⟨t, ht, route_mono G c hc hβ hr⟩

variable (p : Params G c) (draw : Finset (Fin n) → PMF (Split n))

-- Sketch: A parent with nonzero volume is nonempty. The child sets
-- are a partition of the parent, with completed cells charged zero.
theorem splits_mass (w : Fin n → ℕ) (hw : ∀ v, 0 < w v) :
    (clustering p draw).Splits (fun A => ∑ v ∈ A, w v) where
  positive := by
    intro A ha
    have hn : A.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he] at ha
      simp [clustering, CMGContext.volume, cutDemand] at ha
    exact sum_pos (fun v _ => hw v) hn
  children := by
    intro A s _ _
    have he : ∑ v ∈ A ∩ s.U, w v + ∑ v ∈ A \ s.U, w v = ∑ v ∈ A, w v :=
      sum_inter_add_sum_sdiff A s.U w
    simp only [clustering, BinaryLaw.weight, Sum.elim_inl]
    split <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega


-- Sketch: Uniform unit weights count possible split failures.
theorem splits_card : (clustering p draw).Splits card := by
  simpa using splits_mass p draw (fun _ => 1) (fun _ => Nat.zero_lt_one)

/-- One full clustering starting from the vertex set. -/
noncomputable def levelLaw : PMF (Fin n → ℕ) :=
  (clustering p draw).run p.depth univ

-- Sketch: Start with the empty prefix. Apply disjoint recursion
-- and extract both root certificates on the same success event.
theorem levelLaw_almost {δ : ℝ≥0∞} (hd : SplitGuarantee p draw δ) :
    Almost (levelLaw p draw)
      (fun Q => Success G c p.top Q (max 1 (p.depth * p.mixCost))
        (max 1 (2 * p.depth * p.K))) (↑(p.depth * n) * δ) := by
  have h := (clustering_contract p hd).almost (splits_card p draw) p.depth univ (ready_root p)
  rw [card_univ, Fintype.card_fin] at h
  refine h.monoOn ?_
  intro Q _ hQ
  have hs : Success G c p.top Q (p.depth * p.mixCost) (2 * p.depth * p.K) :=
    ⟨mixes_root p Q p.depth hQ.1, routes_root p Q hQ.2⟩
  exact hs.mono (fun e => le_trans zero_le_one (p.lower e)) (le_max_right ..) (le_max_right ..)

end BlockFlow.Approx.Level
