import BlockFlow.Approx.Level.BoundsCounts
import BlockFlow.Approx.HierMain

/-!
# Number of hierarchy levels and vanishing top degree

LRW §5.1, Claim `L`. The routing contract of each completed level implies
that the sum of all crossing degrees halves. After enough halvings this
sum is below one. Unit-or-larger capacities imply that no edge crosses
the top partition. This is the condition actually needed to remove the
residual in `pseudo_quality`, and it also works on disconnected graphs.
For a connected graph it implies the paper's single top cluster.
-/

namespace BlockFlow.Approx.Level

open BlockFlow BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Total crossing degree of a partition (each nonloop crossing edge counted twice). -/
noncomputable def partitionVolume (G : Digraph n m) (c : Fin m → ℝ) (Q : Fin n → ℕ) : ℝ :=
  ∑ v, degIn G c (CrossP G Q) v

-- Sketch: The included edge capacities are all nonnegative.
theorem partitionVolume_nonneg (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 ≤ c e) (Q : Fin n → ℕ) : 0 ≤ partitionVolume G c Q := by
  unfold partitionVolume degIn
  exact Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun e _ => hc e))

-- Sketch: Each vertex degree sums at most m edge capacities, each at most W.
-- Summing over n vertices yields the same mass envelope n m W as for a level.
theorem partitionVolume_le (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 ≤ c e)
    (Q : Fin n → ℕ) (W : ℝ) (hupper : ∀ e, c e ≤ W) :
    partitionVolume G c Q ≤ (n : ℝ) * m * W := by
  unfold partitionVolume degIn
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin m, W := by
      apply Finset.sum_le_sum
      intro v _
      calc
        _ ≤ ∑ e : Fin m, c e := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun e _ _ => hc e)
        _ ≤ ∑ _ : Fin m, W := Finset.sum_le_sum (fun e _ => hupper e)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

-- Sketch: Total divergence is zero. Thus the sum of next-level degrees equals the
-- sum of actual sinks, which is at most half the sum of previous-level degrees.
theorem partitionVolume_halve (G : Digraph n m) (c : Fin m → ℝ) (P Q : Fin n → ℕ)
    {β : ℝ}
    (h : ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ degIn G c (CrossP G P) v / 2) ∧
      Routable G c (fun v => t v - degIn G c (CrossP G Q) v) β) :
    partitionVolume G c Q ≤ partitionVolume G c P / 2 := by
  obtain ⟨t, ht, f, hfdiv, _⟩ := h
  have htotal := G.sum_inflow f
  simp_rw [hfdiv, Finset.sum_sub_distrib] at htotal
  have hsum : partitionVolume G c Q = ∑ v, t v := by unfold partitionVolume; linarith
  rw [hsum]
  calc
    _ ≤ ∑ v, degIn G c (CrossP G P) v / 2 := Finset.sum_le_sum (fun v _ => (ht v).2)
    _ = _ := by unfold partitionVolume; rw [Finset.sum_div]

-- Sketch: If an edge crosses, its endpoints are distinct. Its capacity is included
-- in the crossing degree at its tail, which is a nonnegative summand of the total.
-- A crossing edge of capacity at least one is therefore impossible below mass one.
theorem partitionVolume_no_cross (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 1 ≤ c e)
    (Q : Fin n → ℕ) (h : partitionVolume G c Q < 1) : ∀ e, ¬ CrossP G Q e := by
  intro e he
  have hne : G.tail e ≠ G.head e := fun hn => he (congrArg Q hn)
  have hterm : c e ≤ degIn G c (CrossP G Q) (G.tail e) := by
    unfold degIn
    apply Finset.single_le_sum (fun e' _ => zero_le_one.trans (hc e'))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, Or.inl ⟨rfl, hne.symm⟩⟩
  have hdeg : degIn G c (CrossP G Q) (G.tail e) ≤ partitionVolume G c Q := by
    unfold partitionVolume
    exact Finset.single_le_sum (fun v _ => x4e_degIn_nonneg G c
      (fun e' => zero_lt_one.trans_le (hc e')) (CrossP G Q) v) (Finset.mem_univ _)
  linarith [hc e]

-- Sketch: A partition with no crossing edges has every crossing-degree sum empty.
theorem degree_zero_of_no_cross (G : Digraph n m) (c : Fin m → ℝ) (Q : Fin n → ℕ)
    (h : ∀ e, ¬ CrossP G Q e) (v : Fin n) : degIn G c (CrossP G Q) v = 0 := by
  unfold degIn
  simp [h]

-- Sketch: Along every adjacency, a non-crossing edge forces equal labels.
-- Propagate this equality along the connectivity paths.
theorem labels_eq_of_no_cross (G : Digraph n m) (Q : Fin n → ℕ) (hconn : G.Connected)
    (h : ∀ e, ¬ CrossP G Q e) : ∀ u v, Q u = Q v := by
  intro u v
  induction hconn u v with
  | refl => rfl
  | tail _ ha ih =>
    obtain ⟨e, he⟩ := ha
    have heq : Q (G.tail e) = Q (G.head e) := not_ne_iff.mp (h e)
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh] at heq
      exact ih.trans heq
    · rw [ht, hh] at heq
      exact ih.trans heq.symm

-- Sketch: Apply the halving inequality at each previous transition supplied by Hyp.
theorem partitionVolume_le_pow {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ}
    (h : Hyp G c P L α β) {j : ℕ} (hj : j < L) :
    partitionVolume G c (P j) ≤ (1 / 2 : ℝ) ^ j * partitionVolume G c (P 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := partitionVolume_halve G c (P j) (P (j + 1)) (h.routing j hj)
    calc
      _ ≤ partitionVolume G c (P j) / 2 := hstep
      _ ≤ ((1 / 2 : ℝ) ^ j * partitionVolume G c (P 0)) / 2 :=
        div_le_div_of_nonneg_right (ih (by omega)) (by norm_num)
      _ = _ := by rw [pow_succ]; ring

/-- Number of levels including the initial singleton level, sufficient to make the
crossing degree smaller than one from an upper bound M on its initial mass. -/
noncomputable def levelBudget (M : ℝ) : ℕ := 1 + halvingsFor M (1 / 2)

-- Sketch: The initial singleton level is always counted.
theorem levelBudget_pos (M : ℝ) : 0 < levelBudget M := by unfold levelBudget; omega

-- Sketch: Use the halving count and its dyadic bound on M to get top mass ≤1/2.
-- Capacities at least one then exclude every crossing edge.
theorem top_no_cross_of_budget {P : ℕ → Fin n → ℕ} {L : ℕ} {α β M : ℝ}
    (hc : ∀ e, 1 ≤ c e) (hM0 : 0 ≤ M) (hM : partitionVolume G c (P 0) ≤ M)
    (h : Hyp G c P L α β) (hL : levelBudget M ≤ L) :
    ∀ e, ¬ CrossP G (P (L - 1)) e := by
  have hj : L - 1 < L := by have := h.pos_L; omega
  have hcount : halvingsFor M (1 / 2) ≤ L - 1 := by unfold levelBudget at hL; omega
  have hsmall : partitionVolume G c (P (L - 1)) ≤ 1 / 2 := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (L - 1) * partitionVolume G c (P 0) := partitionVolume_le_pow h hj
      _ ≤ (1 / 2 : ℝ) ^ (L - 1) * M := mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ halvingsFor M (1 / 2) * M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcount) hM0
      _ ≤ _ := halvingsFor_spec (by norm_num)
  exact partitionVolume_no_cross G c hc _ (lt_of_le_of_lt hsmall (by norm_num))

-- Sketch: The mass envelope M has a halving count bounded by 3 logCount B.
-- Consequently one plus that count bounds the full number of levels.
theorem Params.levelBudget_le (p : Params G c) (B : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) : levelBudget p.M ≤ 1 + 3 * logCount B := by
  unfold levelBudget
  exact Nat.add_le_add_left (p.halvings_le_logCount B hn hm hW) _

-- Sketch: The pseudo-approximator theorem routes b−b' and bounds |b'| by the top
-- crossing degree. With no crossing edge the latter is zero, so b'=0. This
-- removes the residual without a global connectivity assumption.
theorem quality_top_no_cross {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ}
    (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β)
    (htop : ∀ e, ¬ CrossP G (P (L - 1)) e) (b : Fin n → ℝ) (hb : ZeroSum b)
    (hcut : ∀ C ∈ cutFamily P L, |cutDemand b C| ≤ G.boundary c C) :
    Routable G c b (16 * L ^ 2 * α * β) := by
  obtain ⟨b', hb', hroute⟩ := pseudo_quality G c hc h b hb hcut
  apply route_congr G c _ hroute
  intro v
  have hzero : b' v = 0 := by
    have h := hb' v
    rw [degree_zero_of_no_cross G c _ htop v] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  rw [hzero, sub_zero]

end BlockFlow.Approx.Level
