import BlockFlow.Approx.AuxDefs

/-!
# Fair cut/flow pairs (LRW Definition 5.7, Fact 5.8) — task X5a

An `α`-fair `(s,t)` cut/flow pair: `s ∈ S`, `t ∉ S`, `f` a feasible `(s,t)`-flow (conservation
except at `s, t`), and every edge leaving `S` carries at least `c/α` forward. Consequences used by
trimming (LRW App. B) and cut-matching (App. A).

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {N M : ℕ} (H : Digraph N M) (c : Fin M → ℝ)

/-- An `α`-fair `(s,t)` cut/flow pair. -/
def FairPair (s t : Fin N) (α : ℝ) (S : Finset (Fin N)) (f : Fin M → ℝ) : Prop :=
  s ∈ S ∧ t ∉ S ∧ (∀ e, |f e| ≤ c e) ∧ (∀ v, v ≠ s → v ≠ t → H.inflow f v = 0) ∧
    ∀ e, (H.tail e ∈ S → H.head e ∉ S → c e / α ≤ f e) ∧
      (H.head e ∈ S → H.tail e ∉ S → c e / α ≤ -f e)

private lemma fair_sum_inflow_eq {N M : ℕ} (H : Digraph N M) (f : Fin M → ℝ)
    (S : Finset (Fin N)) :
    ∑ v ∈ S, H.inflow f v =
      ∑ e, ((if H.head e ∈ S then f e else 0) - (if H.tail e ∈ S then f e else 0)) := by
  unfold Digraph.inflow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases hh : H.head e ∈ S
    · rw [if_pos hh, Finset.sum_eq_single (H.head e)]
      · simp
      · intro b _ hb
        simp [show H.head e ≠ b from fun h => hb h.symm]
      · intro hnot
        exact absurd hh hnot
    · rw [if_neg hh]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : H.head e ≠ v := fun h => hh (h ▸ hv)
      simp [hne]
  · by_cases ht : H.tail e ∈ S
    · rw [if_pos ht, Finset.sum_eq_single (H.tail e)]
      · simp
      · intro b _ hb
        simp [show H.tail e ≠ b from fun h => hb h.symm]
      · intro hnot
        exact absurd ht hnot
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : H.tail e ≠ v := fun h => ht (h ▸ hv)
      simp [hne]

private lemma fair_net_out_eq {N M : ℕ} (H : Digraph N M) (f : Fin M → ℝ)
    (S : Finset (Fin N)) :
    (∑ e, if H.Crosses S e then (if H.tail e ∈ S then f e else -f e) else 0) =
      - ∑ v ∈ S, H.inflow f v := by
  rw [fair_sum_inflow_eq]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold Digraph.Crosses
  by_cases ht : H.tail e ∈ S <;> by_cases hh : H.head e ∈ S <;>
    simp [ht, hh]

private lemma fair_sum_inflow_eq_inflow_of {N M : ℕ} (H : Digraph N M) (f : Fin M → ℝ)
    (S : Finset (Fin N)) (s t : Fin N) (hs : s ∈ S) (ht : t ∉ S)
    (hcons : ∀ v, v ≠ s → v ≠ t → H.inflow f v = 0) :
    ∑ v ∈ S, H.inflow f v = H.inflow f s := by
  rw [Finset.sum_eq_single s]
  · intro b hb hbs
    exact hcons b hbs (fun hbt => ht (hbt ▸ hb))
  · intro hnot
    exact absurd hs hnot

-- Sketch (Fact 5.8): flow value out of S = Σ over crossing edges of the forward flow
-- ≥ δS/α (fairness); weak duality: the flow value ≤ δS' for any (s,t)-cut S' (conservation and
-- |f| ≤ c; sum the inflow over S').
theorem fair_mincut {s t : Fin N} {α : ℝ} (hα : 1 ≤ α) {S : Finset (Fin N)} {f : Fin M → ℝ}
    (hc : ∀ e, 0 ≤ c e) (h : FairPair H c s t α S f) (S' : Finset (Fin N)) (hs : s ∈ S')
    (ht : t ∉ S') : H.boundary c S ≤ α * H.boundary c S' := by
  rcases h with ⟨hsS, htS, hcap, hcons, hfair⟩
  have hdivS : ∑ e, (if H.Crosses S e then c e / α else 0) = H.boundary c S / α := by
    unfold Digraph.boundary
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hh : H.Crosses S e <;> simp [hh]
  have hlow : ∑ e, (if H.Crosses S e then c e / α else 0) ≤
      ∑ e, (if H.Crosses S e then (if H.tail e ∈ S then f e else -f e) else 0) := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hx : H.Crosses S e
    · rw [if_pos hx, if_pos hx]
      rcases hx with ⟨htS, hhS⟩ | ⟨htS, hhS⟩
      · have hf := (hfair e).1 htS hhS
        simpa [htS] using hf
      · have hf := (hfair e).2 hhS htS
        simpa [htS] using hf
    · rw [if_neg hx, if_neg hx]
  have hup : ∑ e, (if H.Crosses S' e then (if H.tail e ∈ S' then f e else -f e) else 0) ≤
      H.boundary c S' := by
    unfold Digraph.boundary
    apply Finset.sum_le_sum
    intro e _
    by_cases hx : H.Crosses S' e
    · rw [if_pos hx, if_pos hx]
      rcases hx with ⟨htS, hhS⟩ | ⟨htS, hhS⟩
      · have h1 : f e ≤ |f e| := le_abs_self (f e)
        have h2 := hcap e
        simpa [htS] using le_trans h1 h2
      · have h1 : -f e ≤ |f e| := neg_le_abs (f e)
        have h2 := hcap e
        simpa [htS] using le_trans h1 h2
    · rw [if_neg hx, if_neg hx]
  have hS : ∑ v ∈ S, H.inflow f v = H.inflow f s :=
    fair_sum_inflow_eq_inflow_of H f S s t hsS htS hcons
  have hS' : ∑ v ∈ S', H.inflow f v = H.inflow f s :=
    fair_sum_inflow_eq_inflow_of H f S' s t hs ht hcons
  have hle : H.boundary c S / α ≤ H.boundary c S' := by
    calc H.boundary c S / α
        = ∑ e, (if H.Crosses S e then c e / α else 0) := hdivS.symm
      _ ≤ ∑ e, (if H.Crosses S e then (if H.tail e ∈ S then f e else -f e) else 0) := hlow
      _ = - ∑ v ∈ S, H.inflow f v := fair_net_out_eq H f S
      _ = - ∑ v ∈ S', H.inflow f v := by rw [hS, hS']
      _ = ∑ e, (if H.Crosses S' e then (if H.tail e ∈ S' then f e else -f e) else 0) :=
            (fair_net_out_eq H f S').symm
      _ ≤ H.boundary c S' := hup
  have hpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hle' : H.boundary c S ≤ H.boundary c S' * α := (div_le_iff₀ hpos).mp hle
  simpa [mul_comm] using hle'

-- Sketch: each edge between v ∉ S and S carries ≥ c/α towards v (fairness); sum over those edges.
/-- Every vertex outside `S` (other than `t`) receives at least `c(v,S)/α` from `S`. -/
theorem fair_receives {s t : Fin N} {α : ℝ} (hα : 1 ≤ α) {S : Finset (Fin N)} {f : Fin M → ℝ}
    (hc : ∀ e, 0 ≤ c e) (h : FairPair H c s t α S f) (v : Fin N) (hv : v ∉ S) :
    (∑ e with (H.tail e ∈ S ∧ H.head e = v), c e + ∑ e with (H.head e ∈ S ∧ H.tail e = v), c e) / α ≤
      ∑ e with (H.tail e ∈ S ∧ H.head e = v), f e - ∑ e with (H.head e ∈ S ∧ H.tail e = v), f e := by
  rcases h with ⟨hsS, htS, hcap, hcons, hfair⟩
  have hA : ∀ e ∈ Finset.univ.filter (fun e => H.tail e ∈ S ∧ H.head e = v),
      c e / α ≤ f e := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he with ⟨_, htS, hhv⟩
    exact (hfair e).1 htS (by rw [hhv]; exact hv)
  have hB : ∀ e ∈ Finset.univ.filter (fun e => H.head e ∈ S ∧ H.tail e = v),
      c e / α ≤ -f e := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he with ⟨_, hhS, htv⟩
    exact (hfair e).2 hhS (by rw [htv]; exact hv)
  have hL : (∑ e with (H.tail e ∈ S ∧ H.head e = v), c e +
        ∑ e with (H.head e ∈ S ∧ H.tail e = v), c e) / α =
      (∑ e with (H.tail e ∈ S ∧ H.head e = v), c e / α) +
        (∑ e with (H.head e ∈ S ∧ H.tail e = v), c e / α) := by
    rw [add_div, Finset.sum_div, Finset.sum_div]
  have hA_le : ∑ e with (H.tail e ∈ S ∧ H.head e = v), c e / α ≤
      ∑ e with (H.tail e ∈ S ∧ H.head e = v), f e :=
    Finset.sum_le_sum hA
  have hB_le : ∑ e with (H.head e ∈ S ∧ H.tail e = v), c e / α ≤
      ∑ e with (H.head e ∈ S ∧ H.tail e = v), -f e :=
    Finset.sum_le_sum hB
  have hB_eq : (∑ e with (H.head e ∈ S ∧ H.tail e = v), -f e) =
      - ∑ e with (H.head e ∈ S ∧ H.tail e = v), f e :=
    Finset.sum_neg_distrib (fun e => f e)
  calc
    (∑ e with (H.tail e ∈ S ∧ H.head e = v), c e +
        ∑ e with (H.head e ∈ S ∧ H.tail e = v), c e) / α
        = (∑ e with (H.tail e ∈ S ∧ H.head e = v), c e / α) +
            (∑ e with (H.head e ∈ S ∧ H.tail e = v), c e / α) := hL
    _ ≤ (∑ e with (H.tail e ∈ S ∧ H.head e = v), f e) +
          (∑ e with (H.head e ∈ S ∧ H.tail e = v), -f e) := add_le_add hA_le hB_le
    _ = ∑ e with (H.tail e ∈ S ∧ H.head e = v), f e -
          ∑ e with (H.head e ∈ S ∧ H.tail e = v), f e := by
        rw [hB_eq]; ring

end BlockFlow.Approx
