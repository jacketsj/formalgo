import Formalgo.Data.GraphClasses
import Formalgo.Algorithms.GraphSeparators.LLMUnchecked.Proof

set_option linter.all false

/-! # Statement bridge for `Formalgo.Algorithms.GraphSeparators`

LLM-generated; not checked by a human.
-/


namespace Formalgo.Algorithms.GraphSeparators.LLMUnchecked

open Formalgo Formalgo.GraphClasses
open Formalgo.Algorithms.GraphSeparators.LLMUnchecked.Codec

private theorem sum_deg_add_one_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ((deg' G v : ℝ) + 1)) = 2 * (G.edgeSet.ncard : ℝ) + (n : ℝ) := by
  classical
  have hdeg : ∀ v : Fin n, deg' G v = G.degree v := fun v => by
    unfold deg' SimpleGraph.degree SimpleGraph.neighborFinset SimpleGraph.neighborSet
    congr 1; ext u; simp
  have hhand : ∑ v : Fin n, deg' G v = 2 * G.edgeFinset.card := by
    simp_rw [hdeg]; exact G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← Nat.cast_sum, hhand, ← hedge, Nat.cast_mul, Nat.cast_ofNat]

private theorem genus_iff {n : ℕ} (G : SimpleGraph (Fin n)) (g : ℕ) :
    GraphClasses.OrientableGenusAtMost G g ↔
      GraphSeparators.LLMUnchecked.OrientableGenusAtMost G g := by
  constructor
  · rintro ⟨R, h, hle, heul⟩
    rw [Nat.card_eq_fintype_card] at heul
    refine ⟨⟨R.rotation, R.stays_at_vertex, R.one_vertex_cycle⟩, h, hle, heul⟩
  · rintro ⟨R, h, hle, heul⟩
    rw [← Nat.card_eq_fintype_card] at heul
    refine ⟨⟨R.rotation, R.stays_at_vertex, R.one_vertex_cycle⟩, h, hle, heul⟩

private theorem cliqueMinorFree_iff {V : Type*} (G : SimpleGraph V) (h : ℕ) :
    CliqueMinorFree G h ↔ GraphSeparators.LLMUnchecked.IsKhMinorFree G h := Iff.rfl

private theorem inducedMinorFree_iff {h n : ℕ} (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n)) :
    GraphClasses.IsInducedMinorFree H G ↔ GraphSeparators.LLMUnchecked.IsInducedMinorFree H G := by
  classical
  unfold GraphClasses.IsInducedMinorFree GraphSeparators.LLMUnchecked.IsInducedMinorFree
  unfold GraphClasses.IsInducedMinor
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨branch, hdisj, hconn, hadj⟩
    refine ⟨fun x => (branch x).toFinite.toFinset, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨⟨v, hv⟩⟩ := (hconn x).nonempty
      exact ⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩
    · intro x y hne
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      exact Set.disjoint_left.mp (hdisj hne)
        ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
    · intro x
      have hset : {v : Fin n | v ∈ (branch x).toFinite.toFinset} = branch x := by
        ext v; simp
      rw [hset]; exact hconn x
    · intro x y hne
      simpa using hadj hne
  · rintro ⟨B, _, hdisj, hconn, hadj⟩
    refine ⟨fun x => (B x : Set (Fin n)), ?_, ?_, ?_⟩
    · intro x y hne
      exact Finset.disjoint_coe.mpr (hdisj x y hne)
    · intro x
      exact hconn x
    · intro x y hne
      simpa using hadj x y hne

private theorem regionIntersection_to_unchecked {n N : ℕ} (H : SimpleGraph (Fin N))
    (G : SimpleGraph (Fin n)) (h : GraphClasses.IsRegionIntersectionGraph H G) :
    GraphSeparators.LLMUnchecked.IsRegionIntersectionGraph H G := by
  classical
  obtain ⟨region, hconn, hadj⟩ := h
  refine ⟨fun v => (region v).toFinite.toFinset, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨⟨w, hw⟩⟩ := (hconn v).nonempty
    exact ⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩
  · intro v
    have hset : ((region v).toFinite.toFinset : Set (Fin N)) = region v := Set.Finite.coe_toFinset _
    rw [hset]; exact hconn v
  · intro u v
    rw [hadj u v]
    have hu : ((region u).toFinite.toFinset : Set (Fin N)) = region u := Set.Finite.coe_toFinset _
    have hv : ((region v).toFinite.toFinset : Set (Fin N)) = region v := Set.Finite.coe_toFinset _
    simp [Finset.Nonempty, Set.Nonempty]

private theorem sepSize_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) :
    (sepSize G S : ℝ) ≤ (n : ℝ) := by
  unfold sepSize
  have h1 : (boundary G S).ncard ≤ n := by
    calc (boundary G S).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = n := by simp
  exact_mod_cast (min_le_left _ _).trans h1

private theorem sepSize_cast_eq {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) :
    (sepSize G S : ℝ) = min ((boundary G S).ncard : ℝ) ((boundary G Sᶜ).ncard : ℝ) := by
  unfold sepSize
  push_cast
  rfl

private theorem sepSize_eq_zero_of_edgeless {n : ℕ} (G : SimpleGraph (Fin n))
    (hno : ∀ u v, ¬ G.Adj u v) (S : Set (Fin n)) : (sepSize G S : ℝ) = 0 := by
  have hb : boundary G S = ∅ := by
    ext v; simp [boundary, hno]
  have h0 : sepSize G S = 0 := by
    unfold sepSize; rw [hb, Set.ncard_empty]; simp
  simp [h0]

private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private theorem log_three_ge_one : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) h

private theorem log_three_le_two : Real.log 3 ≤ 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3
    _ = 2 := Real.log_exp 2

private theorem not_cliqueMinorFree_zero {V : Type*} (G : SimpleGraph V) :
    ¬ CliqueMinorFree G 0 := by
  intro h; apply h
  exact ⟨Fin.elim0, fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩

private theorem not_cliqueMinorFree_one {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ¬ CliqueMinorFree G 1 := by
  intro h; apply h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun _ => {v₀}, fun x y hne => absurd (Subsingleton.elim x y) hne, fun _ => ?_,
    fun x y hadj => absurd (Subsingleton.elim x y) hadj⟩
  haveI : Nonempty ({v₀} : Set V) := ⟨⟨v₀, rfl⟩⟩
  exact SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb; exact SimpleGraph.Reachable.refl _

private theorem edgeless_of_cliqueMinorFree_two {V : Type*} (G : SimpleGraph V)
    (h : CliqueMinorFree G 2) (u v : V) : ¬ G.Adj u v := by
  intro huv; apply h
  have hne : u ≠ v := G.ne_of_adj huv
  let br : Fin 2 → Set V := fun i => if i = 0 then {u} else {v}
  refine ⟨br, ?_, ?_, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · simpa [br] using hne
    · simpa [br] using hne.symm
    · exact absurd rfl hxy
  · intro x
    fin_cases x
    · dsimp only
      haveI : Nonempty (br ⟨0, by decide⟩) := ⟨⟨u, by simp [br]⟩⟩
      exact SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        simp [br] at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _
    · dsimp only
      haveI : Nonempty (br ⟨1, by decide⟩) := ⟨⟨v, by simp [br]⟩⟩
      exact SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        simp [br] at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _
  · intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact ⟨u, by simp [br], v, by simp [br], huv⟩
    · exact ⟨v, by simp [br], u, by simp [br], huv.symm⟩
    · exact absurd rfl hxy

set_option maxHeartbeats 800000 in
-- Combines seven class-bound algebraic reductions into one bridge theorem.
theorem nearLinearSeparatorBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n →
        ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
          let m : ℝ := G.edgeSet.ncard
          let bnd : ℝ := sepSize G S
          c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
          (∀ g : ℕ, GraphClasses.OrientableGenusAtMost G g →
            bnd ≤ C * Real.sqrt ((g + 1) * n)) ∧
          (∀ h : ℕ, CliqueMinorFree G h →
            bnd ≤ C * h * Real.log h * Real.sqrt n) ∧
          (∀ d : ℕ, 2 ≤ d → GraphClasses.IsMixedBallSphereGraph d G →
            bnd ≤ C * (m + n) ^ ((1 : ℝ) / d) * n ^ (1 - (2 : ℝ) / d) *
              Real.sqrt (Real.log (2 + m / n))) ∧
          (∀ d k : ℕ, 2 ≤ d → IsKNNSubgraph d k G →
            bnd ≤ C * Real.sqrt (Real.log (k + 2)) * (k + 1) ^ ((1 : ℝ) / d) *
              n ^ (1 - (1 : ℝ) / d)) ∧
          (∀ d p : ℕ, 2 ≤ d → IsPlyBallSubgraph d p G →
            bnd ≤ C * Real.sqrt (d + Real.log p) * p ^ ((1 : ℝ) / d) * n ^ (1 - (1 : ℝ) / d)) ∧
          (∀ (h : ℕ) (H : SimpleGraph (Fin h)), GraphClasses.IsInducedMinorFree H G →
            let e : ℝ := H.edgeSet.ncard
            bnd ≤ C * Real.sqrt (h + e + 1) * Real.log (h + e + 2) ^ 2 * Real.sqrt (m + n)) ∧
          (∀ (N h : ℕ) (H : SimpleGraph (Fin N)),
            CliqueMinorFree H h → GraphClasses.IsRegionIntersectionGraph H G →
            bnd ≤ C * h * Real.log h ^ 2 * Real.sqrt (m + n))) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) := by
  let spec' : ℝ → ℝ → IOSpec PubInput PubOutput := fun C₀ c => spec (max (64 * C₀) 64) c
  obtain ⟨C₀, c, hC₀, hc, hall⟩ := nearLinearSeparator spec' fun C₀ c ⟨n, G⟩ output h => by
    apply hspec (max (64 * C₀) 64) c ⟨n, G⟩ output
    intro hn2
    obtain ⟨S, hEq, hbal, _, h2, h3, _, _, h6, _, h8, h9, h10, h11, _, _, _⟩ := h hn2
    set C : ℝ := max (64 * C₀) 64
    have hC64 : 64 ≤ C := le_max_right _ _
    have hCC0 : 64 * C₀ ≤ C := le_max_left _ _
    have hCpos : 0 < C := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnd : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hn_pos)
    have hCnd : C₀ * (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = C₀ := by rw [mul_assoc, hnd, mul_one]
    have hD : (∑ v : Fin n, ((deg' G v : ℝ) + 1)) = 2 * (G.edgeSet.ncard : ℝ) + (n : ℝ) :=
      sum_deg_add_one_eq G
    have hbnd_eq : (sepSize G S : ℝ) = min ((boundary' G S).ncard : ℝ) ((boundary' G Sᶜ).ncard : ℝ) :=
      sepSize_cast_eq G S
    have hbnd_le_n : (sepSize G S : ℝ) ≤ (n : ℝ) := sepSize_le_n G S
    have hC0_le : C₀ ≤ C / 64 := by linarith
    have hC0_mul : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → C₀ * x ≤ (C / 64) * y := fun {x y} hx hxy => by
      by_cases h0 : 0 ≤ C₀
      · exact mul_le_mul hC0_le hxy hx (by linarith)
      · push Not at h0
        have : C₀ * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hx
        have : 0 ≤ (C / 64) * y := mul_nonneg (by linarith) (hx.trans hxy)
        linarith
    refine ⟨S, hEq, hbal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Orientable genus ≤ g
      intro g hgen
      have hsq_ge1 : 1 ≤ Real.sqrt (((g : ℝ) + 1) * (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
      by_cases hn4 : 4 ≤ n
      · by_cases hgn : g ≤ n
        · have hb := (h2 hn4 hgn ((genus_iff G g).mp hgen)).1
          rw [← hbnd_eq, hCnd] at hb
          nlinarith
        · have hng : (n : ℝ) ≤ (g : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ g + 1)
          have hsq_ge_n : (n : ℝ) ≤ Real.sqrt (((g : ℝ) + 1) * (n : ℝ)) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
          nlinarith
      · have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
        nlinarith
    · -- 2. K_h-minor-free
      intro h hmf
      rcases Nat.lt_or_ge h 3 with hlt | hh3
      · interval_cases h
        · exact absurd hmf (not_cliqueMinorFree_zero G)
        · haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          exact absurd hmf (not_cliqueMinorFree_one G)
        · rw [sepSize_eq_zero_of_edgeless G (edgeless_of_cliqueMinorFree_two G hmf)]
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          positivity
      · have hh_ge3 : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh3
        have hlog_ge1 : 1 ≤ Real.log (h : ℝ) :=
          log_three_ge_one.trans (Real.log_le_log (by norm_num) hh_ge3)
        have hsq_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        have hterm_ge1 : 1 ≤ (h : ℝ) * Real.log (h : ℝ) * Real.sqrt (n : ℝ) := by
          have h1 : 1 ≤ (h : ℝ) * Real.log (h : ℝ) := by nlinarith
          nlinarith
        by_cases hn4 : 4 ≤ n
        · have hb := (h3 hn4 hh3 hmf).1
          rw [← hbnd_eq, hCnd] at hb
          nlinarith
        · have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
          nlinarith
    · -- 3. Mixed ball–sphere intersection graphs in ℝ^d (d ≥ 2)
      intro d hd2 hmix
      set m : ℝ := (G.edgeSet.ncard : ℝ)
      have hm_nn : 0 ≤ m := Nat.cast_nonneg _
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have h1d_nn : 0 ≤ (1 : ℝ) / (d : ℝ) := by positivity
      have h1d_le1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
      have h1d_le_half : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hd_ge2
      have hmn_ge_n : (n : ℝ) ≤ m + (n : ℝ) := by linarith
      have hpow_ge1 : 1 ≤ (m + (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
        have h1 : (n : ℝ) ^ ((1 : ℝ) / d) ≤ (m + (n : ℝ)) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow hn_pos.le hmn_ge_n h1d_nn
        have h2 : (n : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) =
            (n : ℝ) ^ (1 - (1 : ℝ) / d) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / d) :=
          Real.one_le_rpow (by linarith) (by linarith)
        have h4 : 0 ≤ (n : ℝ) ^ (1 - (2 : ℝ) / d) := Real.rpow_nonneg hn_pos.le _
        nlinarith [mul_le_mul_of_nonneg_right h1 h4]
      have h2mn_ge2 : (2 : ℝ) ≤ 2 + m / (n : ℝ) := by
        have : 0 ≤ m / (n : ℝ) := by positivity
        linarith
      have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 + m / (n : ℝ)) :=
        log_two_ge_half.trans (Real.log_le_log (by norm_num) h2mn_ge2)
      have hsq_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (2 + m / (n : ℝ))) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      set A : ℝ := (m + (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
        Real.sqrt (Real.log (2 + m / (n : ℝ)))
      have hA_ge_half : (1 / 2 : ℝ) ≤ A := by nlinarith
      by_cases hn4 : 4 ≤ n
      · have hmix' : GraphSeparators.LLMUnchecked.IsMixedBallSphereGraph d G := ⟨by omega, hmix⟩
        have hb := (h6 hn4 hd2 hmix').1
        rw [← hbnd_eq, hD, hCnd] at hb
        have hD_le : 2 * m + (n : ℝ) ≤ 2 * (m + (n : ℝ)) := by linarith
        have hDpow : (2 * m + (n : ℝ)) ^ ((1 : ℝ) / d) ≤ 2 * (m + (n : ℝ)) ^ ((1 : ℝ) / d) := by
          calc (2 * m + (n : ℝ)) ^ ((1 : ℝ) / d)
              ≤ (2 * (m + (n : ℝ))) ^ ((1 : ℝ) / d) :=
                Real.rpow_le_rpow (by positivity) hD_le h1d_nn
            _ = (2 : ℝ) ^ ((1 : ℝ) / d) * (m + (n : ℝ)) ^ ((1 : ℝ) / d) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 2 * (m + (n : ℝ)) ^ ((1 : ℝ) / d) := by
                have h2p : (2 : ℝ) ^ ((1 : ℝ) / d) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d_le1
                rw [Real.rpow_one] at h2p
                exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (by positivity) _)
        have harg_le : 8 * (2 * m + (n : ℝ)) / (n : ℝ) ≤ (2 + m / (n : ℝ)) ^ (5 : ℕ) := by
          have h1 : 8 * (2 * m + (n : ℝ)) / (n : ℝ) = 16 * (m / (n : ℝ)) + 8 := by
            field_simp [ne_of_gt hn_pos]; ring
          have h2 : 16 * (m / (n : ℝ)) + 8 ≤ 16 * (2 + m / (n : ℝ)) := by linarith
          have h3 : (16 : ℝ) ≤ (2 + m / (n : ℝ)) ^ (4 : ℕ) := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
              _ ≤ (2 + m / (n : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h2mn_ge2 4
          have h4 : 16 * (2 + m / (n : ℝ)) ≤ (2 + m / (n : ℝ)) ^ (4 : ℕ) * (2 + m / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 (by linarith)
          rw [h1]
          calc _ ≤ _ := h2
            _ ≤ _ := h4
            _ = _ := by ring
        have hlog_le : Real.log (8 * (2 * m + (n : ℝ)) / (n : ℝ)) ≤
            5 * Real.log (2 + m / (n : ℝ)) := by
          calc Real.log (8 * (2 * m + (n : ℝ)) / (n : ℝ))
              ≤ Real.log ((2 + m / (n : ℝ)) ^ (5 : ℕ)) :=
                Real.log_le_log (by positivity) harg_le
            _ = 5 * Real.log (2 + m / (n : ℝ)) := by rw [Real.log_pow]; norm_num
        have hsq_le : Real.sqrt (Real.log (8 * (2 * m + (n : ℝ)) / (n : ℝ))) ≤
            3 * Real.sqrt (Real.log (2 + m / (n : ℝ))) := by
          calc _ ≤ Real.sqrt (9 * Real.log (2 + m / (n : ℝ))) :=
                Real.sqrt_le_sqrt (by linarith)
            _ = 3 * Real.sqrt (Real.log (2 + m / (n : ℝ))) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num
        have hprod_le : (2 * m + (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * (2 * m + (n : ℝ)) / (n : ℝ))) ≤ 6 * A := by
          have hnn1 : 0 ≤ (n : ℝ) ^ (1 - (2 : ℝ) / d) := Real.rpow_nonneg hn_pos.le _
          have hnn2 : 0 ≤ Real.sqrt (Real.log (8 * (2 * m + (n : ℝ)) / (n : ℝ))) := Real.sqrt_nonneg _
          have hstep1 := mul_le_mul_of_nonneg_right hDpow hnn1
          have hstep2 := mul_le_mul hstep1 hsq_le hnn2 (by positivity)
          linarith
        have hstep := hC0_mul (by positivity) hprod_le
        have hstep0 := hC0_mul (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ 2 * A)
        nlinarith
      · have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
        nlinarith
    · -- 4. Subgraphs of k-NN graphs in ℝ^d (d ≥ 2)
      intro d k hd2 hknn
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · obtain ⟨c, N, _, hcard, _, hadj, _⟩ := hknn
        have hno : ∀ u v, ¬ G.Adj u v := fun u v huv => by
          rcases hadj u v huv with h1 | h2
          · have h0 : N u = ∅ := (Set.ncard_eq_zero (hcard u).1).mp (Nat.le_zero.mp (hcard u).2)
            rw [h0] at h1; exact h1
          · have h0 : N v = ∅ := (Set.ncard_eq_zero (hcard v).1).mp (Nat.le_zero.mp (hcard v).2)
            rw [h0] at h2; exact h2
        rw [sepSize_eq_zero_of_edgeless G hno]
        have : 0 ≤ Real.log ((0 : ℕ) + 2 : ℝ) := Real.log_nonneg (by norm_num)
        positivity
      · have hknn' : GraphSeparators.LLMUnchecked.IsKNNGraph d k G := by
          obtain ⟨c, N, hinj, hcard, hnotmem, hadj, hnear⟩ := hknn
          refine ⟨by omega, hk1, c, fun u => (hcard u).1.toFinset, hinj, ?_, ?_, ?_, ?_⟩
          · intro u
            have h1 := (hcard u).2
            rwa [Set.ncard_eq_toFinset_card _ (hcard u).1] at h1
          · intro u; simp [hnotmem u]
          · intro u v huv; simpa using hadj u v huv
          · intro u v w hv hw hne; exact hnear u v w (by simpa using hv) (by simpa using hw) hne
        have hb := (h8 hd2 hknn').1
        rw [← hbnd_eq, hCnd] at hb
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        have h1d_le1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
        have hlog_ge1 : 1 ≤ Real.log ((k : ℝ) + 2) :=
          log_three_ge_one.trans (Real.log_le_log (by norm_num) (by linarith))
        have hlog_le : 2 + Real.log (1 + 2 * (k : ℝ)) ≤ 4 * Real.log ((k : ℝ) + 2) := by
          have harg : 1 + 2 * (k : ℝ) ≤ ((k : ℝ) + 2) ^ (2 : ℕ) := by nlinarith
          have h1 : Real.log (1 + 2 * (k : ℝ)) ≤ 2 * Real.log ((k : ℝ) + 2) := by
            calc _ ≤ Real.log (((k : ℝ) + 2) ^ (2 : ℕ)) := Real.log_le_log (by positivity) harg
              _ = 2 * Real.log ((k : ℝ) + 2) := by rw [Real.log_pow]; norm_num
          linarith
        have hsq_le : Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) ≤
            2 * Real.sqrt (Real.log ((k : ℝ) + 2)) := by
          calc _ ≤ Real.sqrt (4 * Real.log ((k : ℝ) + 2)) := Real.sqrt_le_sqrt hlog_le
            _ = 2 * Real.sqrt (Real.log ((k : ℝ) + 2)) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
        have hkp_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / d) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / d) :=
          Real.one_le_rpow (by linarith) (by linarith)
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log ((k : ℝ) + 2)) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        set B : ℝ := Real.sqrt (Real.log ((k : ℝ) + 2)) * ((k : ℝ) + 1) ^ ((1 : ℝ) / d) *
          (n : ℝ) ^ (1 - (1 : ℝ) / d)
        have hB_ge1 : 1 ≤ B := by
          have h1 : 1 ≤ Real.sqrt (Real.log ((k : ℝ) + 2)) * ((k : ℝ) + 1) ^ ((1 : ℝ) / d) := by
            nlinarith
          nlinarith
        have hprod_le : Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
            ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) ≤ 2 * B := by
          have hnn : 0 ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) := by positivity
          have hstep := mul_le_mul_of_nonneg_right hsq_le hnn
          linarith
        have hstep := hC0_mul (by positivity) hprod_le
        have hstep0 := hC0_mul (by norm_num : (0 : ℝ) ≤ 1) hB_ge1
        nlinarith
    · -- 5. Subgraphs of p-ply ball graphs in ℝ^d (d ≥ 2)
      intro d p hd2 hply
      rcases Nat.eq_zero_or_pos p with rfl | hp1
      · obtain ⟨c, r, hr, hcard, _⟩ := hply
        exfalso
        have h0 : 0 < n := by omega
        have hmem : (⟨0, h0⟩ : Fin n) ∈ {v : Fin n | dist (c ⟨0, h0⟩) (c v) < r v} := by
          simp [hr ⟨0, h0⟩]
        have hpos : 0 < {v : Fin n | dist (c ⟨0, h0⟩) (c v) < r v}.ncard :=
          Set.ncard_pos (hcard (c ⟨0, h0⟩)).1 |>.mpr ⟨⟨0, h0⟩, hmem⟩
        have hle := (hcard (c ⟨0, h0⟩)).2
        omega
      · have hply' : GraphSeparators.LLMUnchecked.IsPlyBallGraph d p G := by
          obtain ⟨c, r, hr, hcard, hadj⟩ := hply
          refine ⟨by omega, hp1, c, r, hr, fun q => ?_, hadj⟩
          have h1 := (hcard q).2
          rw [Set.ncard_eq_toFinset_card _ (hcard q).1] at h1
          have heq : (hcard q).1.toFinset = Finset.univ.filter (fun v : Fin n => dist q (c v) < r v) := by
            ext v; simp
          rwa [← heq]
        have hb := (h9 hd2 hply').1
        rw [← hbnd_eq, hCnd] at hb
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        have h1d_le1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
        have hpow_eq : ((p : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) =
            (p : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) := by
          rw [Real.div_rpow hp_pos.le hn_pos.le, div_mul_eq_mul_div,
            Real.rpow_sub hn_pos, Real.rpow_one, mul_div_assoc]
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
        have hlog_le : 2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3 ≤
            4 * ((d : ℝ) + Real.log (p : ℝ)) := by
          have h1 : Real.log (1 + 2 * (p : ℝ)) ≤ Real.log 3 + Real.log (p : ℝ) := by
            calc _ ≤ Real.log (3 * (p : ℝ)) := Real.log_le_log (by positivity) (by linarith)
              _ = Real.log 3 + Real.log (p : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hp_pos)
          have h3 := log_three_le_two
          nlinarith
        have hsq_le : Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) ≤
            2 * Real.sqrt ((d : ℝ) + Real.log (p : ℝ)) := by
          calc _ ≤ Real.sqrt (4 * ((d : ℝ) + Real.log (p : ℝ))) := Real.sqrt_le_sqrt hlog_le
            _ = 2 * Real.sqrt ((d : ℝ) + Real.log (p : ℝ)) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
        have hpp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / d) := Real.one_le_rpow hp_ge1 (by positivity)
        have hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / d) :=
          Real.one_le_rpow (by linarith) (by linarith)
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) + Real.log (p : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        set B : ℝ := Real.sqrt ((d : ℝ) + Real.log (p : ℝ)) * (p : ℝ) ^ ((1 : ℝ) / d) *
          (n : ℝ) ^ (1 - (1 : ℝ) / d)
        have hB_ge1 : 1 ≤ B := by
          have h1 : 1 ≤ Real.sqrt ((d : ℝ) + Real.log (p : ℝ)) * (p : ℝ) ^ ((1 : ℝ) / d) := by
            nlinarith
          nlinarith
        rw [mul_assoc _ (((p : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / d)), hpow_eq, ← mul_assoc] at hb
        have hprod_le : Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
            (p : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) ≤ 2 * B := by
          have hnn : 0 ≤ (p : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) := by positivity
          have hstep := mul_le_mul_of_nonneg_right hsq_le hnn
          linarith
        have hstep := hC0_mul (by positivity) hprod_le
        have hstep0 := hC0_mul (by norm_num : (0 : ℝ) ≤ 1) hB_ge1
        nlinarith
    · -- 6. H-induced-minor-free
      intro h H him
      have hb := (h10 H ((inducedMinorFree_iff H G).mp him)).1
      rw [← hbnd_eq] at hb
      set e : ℝ := (H.edgeSet.ncard : ℝ)
      set m : ℝ := (G.edgeSet.ncard : ℝ)
      set logM : ℝ := Real.log (4 * max (h : ℝ) (max e 2))
      set L : ℝ := Real.log ((h : ℝ) + e + 2)
      have he_nn : 0 ≤ e := Nat.cast_nonneg _
      have hm_nn : 0 ≤ m := Nat.cast_nonneg _
      have hhe2_ge2 : (2 : ℝ) ≤ (h : ℝ) + e + 2 := by linarith
      have hL_ge_half : (1 / 2 : ℝ) ≤ L :=
        log_two_ge_half.trans (Real.log_le_log (by norm_num) hhe2_ge2)
      have harg_le : 4 * max (h : ℝ) (max e 2) ≤ ((h : ℝ) + e + 2) ^ (3 : ℕ) := by
        have hmax : max (h : ℝ) (max e 2) ≤ (h : ℝ) + e + 2 :=
          max_le (by linarith) (max_le (by linarith) (by linarith))
        have h4 : (4 : ℝ) ≤ ((h : ℝ) + e + 2) ^ (2 : ℕ) := by nlinarith
        nlinarith
      have hlogM_le : logM ≤ 3 * L := by
        calc logM ≤ Real.log (((h : ℝ) + e + 2) ^ (3 : ℕ)) :=
              Real.log_le_log (by positivity) harg_le
          _ = 3 * L := by rw [Real.log_pow]; norm_num; rfl
      have hlogM_nn : 0 ≤ logM := Real.log_nonneg (by
        have : (2 : ℝ) ≤ max (h : ℝ) (max e 2) := (le_max_right e 2).trans (le_max_right _ _)
        linarith)
      have hlogM2_le : logM ^ 2 ≤ 9 * L ^ 2 := by nlinarith
      have hsq1_ge1 : 1 ≤ Real.sqrt ((h : ℝ) + e + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      have hsq2_ge1 : 1 ≤ Real.sqrt (m + (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      have hL_le_2L2 : L ≤ 2 * L ^ 2 := by nlinarith
      have hterm1 : Real.sqrt ((h : ℝ) + e + 1) * logM ^ 2 * Real.sqrt (m + (n : ℝ)) ≤
          9 * (Real.sqrt ((h : ℝ) + e + 1) * L ^ 2 * Real.sqrt (m + (n : ℝ))) := by
        have hnn : 0 ≤ Real.sqrt ((h : ℝ) + e + 1) * Real.sqrt (m + (n : ℝ)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hlogM2_le hnn]
      have hterm2 : logM * ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) ≤
          6 * (Real.sqrt ((h : ℝ) + e + 1) * L ^ 2 * Real.sqrt (m + (n : ℝ))) := by
        rw [hnd, mul_one]
        have hsq_ge1 : 1 ≤ Real.sqrt ((h : ℝ) + e + 1) * Real.sqrt (m + (n : ℝ)) := by nlinarith
        have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
        nlinarith [mul_le_mul_of_nonneg_left hsq_ge1 hL2_nn]
      have hhb : (sepSize G S : ℝ) ≤
          C₀ * Real.sqrt ((h : ℝ) + e + 1) * logM ^ 2 * Real.sqrt (m + (n : ℝ)) +
            C₀ * (logM * ((n : ℝ) * ((1 : ℝ) / (n : ℝ)))) := by
        have := hb; linarith
      have hstep1 := hC0_mul (by positivity) hterm1
      have hstep2 := hC0_mul (by positivity) hterm2
      nlinarith
    · -- 7. K_h-minor-free region-intersection graphs
      clear h2 h3 h6 h8 h9 h10
      intro N h H hmf hreg
      have hN_pos : 0 < N := by
        obtain ⟨region, hconn, _⟩ := hreg
        obtain ⟨⟨w, _⟩⟩ := (hconn ⟨0, by omega⟩).nonempty
        exact Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 w)
      haveI : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
      rcases Nat.lt_or_ge h 2 with hlt | hh2
      · interval_cases h
        · exact absurd hmf (not_cliqueMinorFree_zero H)
        · exact absurd hmf (not_cliqueMinorFree_one H)
      · have hb := (h11 hh2 H hmf (regionIntersection_to_unchecked H G hreg)).1
        clear h11
        rw [← hbnd_eq] at hb
        set m : ℝ := (G.edgeSet.ncard : ℝ)
        have hm_nn : 0 ≤ m := Nat.cast_nonneg _
        have hh_ge2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
        have hL_ge_half : (1 / 2 : ℝ) ≤ Real.log (h : ℝ) :=
          log_two_ge_half.trans (Real.log_le_log (by norm_num) hh_ge2)
        have harg_le : 4 * (h : ℝ) ≤ (h : ℝ) ^ (3 : ℕ) := by
          have h2 : (4 : ℝ) ≤ (h : ℝ) ^ (2 : ℕ) := by nlinarith only [hh_ge2]
          nlinarith only [hh_ge2, h2]
        have hlog4_le : Real.log (4 * (h : ℝ)) ≤ 3 * Real.log (h : ℝ) := by
          calc _ ≤ Real.log ((h : ℝ) ^ (3 : ℕ)) := Real.log_le_log (by linarith) harg_le
            _ = 3 * Real.log (h : ℝ) := by rw [Real.log_pow]; norm_num
        have hlog4_nn : 0 ≤ Real.log (4 * (h : ℝ)) := Real.log_nonneg (by linarith)
        have hlog42_le : Real.log (4 * (h : ℝ)) ^ 2 ≤ 9 * Real.log (h : ℝ) ^ 2 := by
          nlinarith only [hlog4_le, hlog4_nn]
        have hsq_ge1 : 1 ≤ Real.sqrt (m + (n : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hterm1 : (h : ℝ) * Real.log (4 * (h : ℝ)) ^ 2 * Real.sqrt (m + (n : ℝ)) ≤
            9 * ((h : ℝ) * Real.log (h : ℝ) ^ 2 * Real.sqrt (m + (n : ℝ))) := by
          have hnn : 0 ≤ (h : ℝ) * Real.sqrt (m + (n : ℝ)) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
          nlinarith only [mul_le_mul_of_nonneg_right hlog42_le hnn]
        have hterm2 : Real.log (4 * (h : ℝ)) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) ≤
            6 * ((h : ℝ) * Real.log (h : ℝ) ^ 2 * Real.sqrt (m + (n : ℝ))) := by
          rw [hnd, mul_one]
          have hL2_nn : 0 ≤ Real.log (h : ℝ) ^ 2 := sq_nonneg _
          have h1 : 1 ≤ (h : ℝ) * Real.sqrt (m + (n : ℝ)) := by nlinarith only [hh_ge2, hsq_ge1]
          have h2 : Real.log (h : ℝ) ≤ 2 * Real.log (h : ℝ) ^ 2 := by nlinarith only [hL_ge_half]
          nlinarith only [hlog4_le, h2, mul_le_mul_of_nonneg_left h1 hL2_nn]
        have hhb : (sepSize G S : ℝ) ≤
            C₀ * ((h : ℝ) * Real.log (4 * (h : ℝ)) ^ 2 * Real.sqrt (m + (n : ℝ))) +
              C₀ * (Real.log (4 * (h : ℝ)) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ)))) := by
          linarith only [hb]
        have ht1_nn : 0 ≤ (h : ℝ) * Real.log (4 * (h : ℝ)) ^ 2 * Real.sqrt (m + (n : ℝ)) :=
          mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.sqrt_nonneg _)
        have ht2_nn : 0 ≤ Real.log (4 * (h : ℝ)) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) :=
          mul_nonneg hlog4_nn (by rw [hnd]; norm_num)
        have hstep1 := hC0_mul ht1_nn hterm1
        have hstep2 := hC0_mul ht2_nn hterm2
        have htarget_nn : 0 ≤ (h : ℝ) * Real.log (h : ℝ) ^ 2 * Real.sqrt (m + (n : ℝ)) :=
          mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.sqrt_nonneg _)
        linarith only [hhb, hstep1, hstep2, htarget_nn]
  exact ⟨max (64 * C₀) 64, c, by positivity, hc, hall⟩

theorem boundedGenusBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
        c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
        ∀ g : ℕ, GraphClasses.OrientableGenusAtMost G g →
          (sepSize G S : ℝ) ≤ C * Real.sqrt ((g + 1) * n)) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparatorBridge spec fun C c x output h =>
    hspec C c x output fun hn => let ⟨S, hEq, hbal, h1, _⟩ := h hn; ⟨S, hEq, hbal, h1⟩

theorem cliqueMinorFreeBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
        c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
        ∀ h : ℕ, CliqueMinorFree G h →
          (sepSize G S : ℝ) ≤ C * h * Real.log h * Real.sqrt n) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparatorBridge spec fun C c x output h =>
    hspec C c x output fun hn => let ⟨S, hEq, hbal, _, h2, _⟩ := h hn; ⟨S, hEq, hbal, h2⟩

theorem mixedBallSphereBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
        let m : ℝ := G.edgeSet.ncard
        c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
        ∀ d : ℕ, 2 ≤ d → GraphClasses.IsMixedBallSphereGraph d G →
          (sepSize G S : ℝ) ≤ C * (m + n) ^ ((1 : ℝ) / d) * n ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (2 + m / n))) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparatorBridge spec fun C c x output h =>
    hspec C c x output fun hn => let ⟨S, hEq, hbal, _, _, h3, _⟩ := h hn; ⟨S, hEq, hbal, h3⟩

theorem knnBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
        c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
        ∀ d k : ℕ, 2 ≤ d → IsKNNSubgraph d k G →
          (sepSize G S : ℝ) ≤ C * Real.sqrt (Real.log (k + 2)) * (k + 1) ^ ((1 : ℝ) / d) *
            n ^ (1 - (1 : ℝ) / d)) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparatorBridge spec fun C c x output h =>
    hspec C c x output fun hn => let ⟨S, hEq, hbal, _, _, _, h4, _⟩ := h hn; ⟨S, hEq, hbal, h4⟩

theorem plyBallBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
        c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
        ∀ d p : ℕ, 2 ≤ d → IsPlyBallSubgraph d p G →
          (sepSize G S : ℝ) ≤ C * Real.sqrt (d + Real.log p) * p ^ ((1 : ℝ) / d) *
            n ^ (1 - (1 : ℝ) / d)) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparatorBridge spec fun C c x output h =>
    hspec C c x output fun hn => let ⟨S, hEq, hbal, _, _, _, _, h5, _⟩ := h hn; ⟨S, hEq, hbal, h5⟩

theorem inducedMinorFreeBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
        let m : ℝ := G.edgeSet.ncard
        c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
        ∀ (h : ℕ) (H : SimpleGraph (Fin h)), GraphClasses.IsInducedMinorFree H G →
          let e : ℝ := H.edgeSet.ncard
          (sepSize G S : ℝ) ≤ C * Real.sqrt (h + e + 1) * Real.log (h + e + 2) ^ 2 *
            Real.sqrt (m + n)) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparatorBridge spec fun C c x output h =>
    hspec C c x output fun hn => let ⟨S, hEq, hbal, _, _, _, _, _, h6, _⟩ := h hn; ⟨S, hEq, hbal, h6⟩

theorem regionIntersectionBridge
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c (x : PubInput) output,
      let ⟨n, G⟩ := x
      (2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
        let m : ℝ := G.edgeSet.ncard
        c * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
        ∀ (N h : ℕ) (H : SimpleGraph (Fin N)),
          CliqueMinorFree H h → GraphClasses.IsRegionIntersectionGraph H G →
          (sepSize G S : ℝ) ≤ C * h * Real.log h ^ 2 * Real.sqrt (m + n)) →
      (spec C c).valid x output) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparatorBridge spec fun C c x output h =>
    hspec C c x output fun hn => let ⟨S, hEq, hbal, _, _, _, _, _, _, h7⟩ := h hn; ⟨S, hEq, hbal, h7⟩

end Formalgo.Algorithms.GraphSeparators.LLMUnchecked
