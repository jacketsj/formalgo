import BlockFlow.Approx.AuxDefs

/-!
# Auxiliary graph (d): routing through x (task X2d)

Part of LRW Lemma 5.5 (`briefs/sources/LRW25_sec5_6.tex.txt`, §5.1); assembled in
`Approx/AuxGraph.lean`. Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

private lemma aux_degIn_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (F : Fin m → Prop) [DecidablePred F] (v : Fin n) :
    0 ≤ degIn G c F v := by
  unfold degIn
  exact Finset.sum_nonneg fun e _ => le_of_lt (hc e)

private lemma aux_degIn_mono (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    {F H : Fin m → Prop} [DecidablePred F] [DecidablePred H]
    (h : ∀ e, F e → H e) (v : Fin n) :
    degIn G c F v ≤ degIn G c H v := by
  unfold degIn
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨h e he.1, he.2⟩
  · intro e _ _
    exact le_of_lt (hc e)

private lemma aux_castAdd_eq_natAdd_false (u : Fin n) (k : Fin 3) :
    (Fin.castAdd 3 u = Fin.natAdd n k) = False := by
  apply propext
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · intro h
    exact h.elim

private lemma aux_natAdd_eq_castAdd_false (k : Fin 3) (u : Fin n) :
    (Fin.natAdd n k = Fin.castAdd 3 u) = False := by
  apply propext
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · intro h
    exact h.elim

private lemma aux_sum_edges (g : Fin (m + (n + (n + n))) → ℝ) :
    (∑ e, g e) =
      (∑ e : Fin m, g (Fin.castAdd (n + (n + n)) e)) +
      (∑ v : Fin n, g (Fin.natAdd m (Fin.castAdd (n + n) v))) +
      (∑ v : Fin n, g (Fin.natAdd m (Fin.natAdd n (Fin.castAdd n v)))) +
      (∑ v : Fin n, g (Fin.natAdd m (Fin.natAdd n (Fin.natAdd n v)))) := by
  simp only [Fin.sum_univ_add]
  abel

private noncomputable def auxRouteFlow (A : Finset (Fin n)) (r : Fin n → ℝ) :
    Fin (m + (n + (n + n))) → ℝ := by
  classical
  exact Fin.addCases (fun _ : Fin m => 0)
    (Fin.addCases (fun v : Fin n => if v ∈ A then r v else 0)
      (Fin.addCases (fun _ : Fin n => 0) (fun _ : Fin n => 0)))

private lemma aux_addCases_zero {a b : ℕ} (x : Fin (a + b)) :
    @Fin.addCases a b (fun _ => ℝ) (fun _ : Fin a => (0 : ℝ))
      (fun _ : Fin b => 0) x = 0 := by
  cases x using Fin.addCases <;> simp [Fin.addCases_left, Fin.addCases_right]

private lemma aux_flow_orig (G : Digraph n m) (A : Finset (Fin n)) (r : Fin n → ℝ)
    (hrA : ∀ v, v ∉ A → r v = 0) (u : Fin n) :
    (auxGraph G).inflow (auxRouteFlow A r) (Fin.castAdd 3 u) = r u := by
  classical
  unfold Digraph.inflow
  rw [aux_sum_edges (fun e =>
    (if (auxGraph G).head e = Fin.castAdd 3 u then auxRouteFlow A r e else 0) -
    (if (auxGraph G).tail e = Fin.castAdd 3 u then auxRouteFlow A r e else 0))]
  simp only [auxGraph, auxRouteFlow, Fin.addCases_left, Fin.addCases_right,
    Fin.castAdd_inj, aux_castAdd_eq_natAdd_false, aux_natAdd_eq_castAdd_false,
    Fin.natAdd_inj, aux_addCases_zero, ite_self, sub_zero, zero_sub, add_zero]
  by_cases hu : u ∈ A
  · simp [hu]
  · simp [hu, hrA u hu]

private lemma aux_flow_x (G : Digraph n m) (A : Finset (Fin n)) (r : Fin n → ℝ)
    (hrA : ∀ v, v ∉ A → r v = 0) :
    (auxGraph G).inflow (auxRouteFlow A r) (Fin.natAdd n 0) = -(∑ v, r v) := by
  classical
  have hsumA : (∑ v : Fin n, (if v ∈ A then r v else 0)) = ∑ v, r v := by
    apply Finset.sum_congr rfl
    intro v _
    split_ifs with hv
    · rfl
    · exact (hrA v hv).symm
  unfold Digraph.inflow
  rw [aux_sum_edges (fun e =>
    (if (auxGraph G).head e = Fin.natAdd n (0 : Fin 3) then auxRouteFlow A r e else 0) -
    (if (auxGraph G).tail e = Fin.natAdd n (0 : Fin 3) then auxRouteFlow A r e else 0))]
  simp only [auxGraph, auxRouteFlow, Fin.addCases_left, Fin.addCases_right,
    Fin.castAdd_inj, aux_castAdd_eq_natAdd_false, aux_natAdd_eq_castAdd_false, Fin.natAdd_inj]
  simp [hsumA]

private lemma aux_flow_s (G : Digraph n m) (A : Finset (Fin n)) (r : Fin n → ℝ) :
    (auxGraph G).inflow (auxRouteFlow A r) (Fin.natAdd n 1) = 0 := by
  classical
  unfold Digraph.inflow
  rw [aux_sum_edges (fun e =>
    (if (auxGraph G).head e = Fin.natAdd n (1 : Fin 3) then auxRouteFlow A r e else 0) -
    (if (auxGraph G).tail e = Fin.natAdd n (1 : Fin 3) then auxRouteFlow A r e else 0))]
  simp only [auxGraph, auxRouteFlow, Fin.addCases_left, Fin.addCases_right,
    Fin.castAdd_inj, aux_castAdd_eq_natAdd_false, aux_natAdd_eq_castAdd_false, Fin.natAdd_inj]
  simp

private lemma aux_flow_t (G : Digraph n m) (A : Finset (Fin n)) (r : Fin n → ℝ) :
    (auxGraph G).inflow (auxRouteFlow A r) (Fin.natAdd n 2) = 0 := by
  classical
  unfold Digraph.inflow
  rw [aux_sum_edges (fun e =>
    (if (auxGraph G).head e = Fin.natAdd n (2 : Fin 3) then auxRouteFlow A r e else 0) -
    (if (auxGraph G).tail e = Fin.natAdd n (2 : Fin 3) then auxRouteFlow A r e else 0))]
  simp only [auxGraph, auxRouteFlow, Fin.addCases_left, Fin.addCases_right,
    Fin.castAdd_inj, aux_castAdd_eq_natAdd_false, aux_natAdd_eq_castAdd_false, Fin.natAdd_inj]
  simp

-- Sketch: send r(v) along the x–v edge (direction by sign); its capacity
-- γ·deg_{∂P_top ∪ ∂A}(v) ≥ γ·deg_{∂P_top}(v) ≥ (γ/K)|r v|.
theorem aux_direct (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) {γ K : ℝ} (hγ0 : 0 < γ) (hK : 0 ≤ K) {sw tw : Fin n → ℝ} (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
    (r : Fin n → ℝ) (hrA : ∀ v, v ∉ A → r v = 0)
    (hr : ∀ v, |r v| ≤ K * degIn G c (CrossP G Ptop) v) :
    Routable (auxGraph G) (auxCap G c Ptop A γ sw tw) (fun w => liftD r w - atX (∑ v, r v) w) (K / γ) := by
  classical
  unfold Routable
  refine ⟨auxRouteFlow A r, ?_, ?_⟩
  · intro w
    refine Fin.addCases ?_ ?_ w
    · intro u
      simp only [liftD, atX, Fin.addCases_left]
      rw [aux_flow_orig G A r hrA u]
      simp
    · intro k
      fin_cases k
      · simp only [liftD, atX, Fin.addCases_right]
        norm_num
        rw [aux_flow_x G A r hrA]
      · simp only [liftD, atX, Fin.addCases_right]
        norm_num
        rw [aux_flow_s G A r]
      · simp only [liftD, atX, Fin.addCases_right]
        norm_num
        rw [show (⟨n + 2, by omega⟩ : Fin (n + 3)) = Fin.natAdd n (2 : Fin 3) from Fin.ext rfl,
          aux_flow_t G A r]
  · intro e
    have hKγ : 0 ≤ K / γ := div_nonneg hK hγ0.le
    refine Fin.addCases ?_ ?_ e
    · intro eo
      simp only [auxRouteFlow, auxCap, Fin.addCases_left]
      rw [abs_zero]
      apply mul_nonneg hKγ
      split_ifs with h
      · exact le_of_lt (hc eo)
      · exact le_refl 0
    · intro w
      refine Fin.addCases ?_ ?_ w
      · intro v
        simp only [auxRouteFlow, auxCap, Fin.addCases_left, Fin.addCases_right]
        split_ifs with hv
        · have hdeg : degIn G c (CrossP G Ptop) v ≤
              degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v := by
            apply aux_degIn_mono G c hc
            intro e he
            exact Or.inl he
          have h := hr v
          calc |r v| ≤ K * degIn G c (CrossP G Ptop) v := h
            _ ≤ K * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v :=
                mul_le_mul_of_nonneg_left hdeg hK
            _ = (K / γ) * (γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v) := by
                field_simp [ne_of_gt hγ0]
        · simp [hv]
      · intro w2
        refine Fin.addCases ?_ ?_ w2
        · intro v
          simp only [auxRouteFlow, auxCap, Fin.addCases_left, Fin.addCases_right]
          rw [abs_zero]
          apply mul_nonneg hKγ
          split_ifs with hv
          · exact hsw v
          · exact le_refl 0
        · intro v
          simp only [auxRouteFlow, auxCap, Fin.addCases_left, Fin.addCases_right]
          rw [abs_zero]
          apply mul_nonneg hKγ
          split_ifs with hv
          · exact htw v
          · exact le_refl 0

end BlockFlow.Approx
