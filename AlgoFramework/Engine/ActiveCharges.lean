import Engine.ActiveSet
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bounds for active-set potentials with local changes. The cost of a
step can be bounded by summing charges over any finite support of increases,
even when contributions outside the support decrease. -/

namespace Engine.ActiveSet

open scoped BigOperators

variable {ι : Type*} {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
  {w z : ι → Nat} {u v : ι}

/-- Only active indices contribute weight, so bounds on their weights suffice. -/
theorem contribution_le_of_active {i : ι} {bound : Nat}
    (bounded : P i → w i ≤ bound) : contribution P w i ≤ bound := by
  by_cases hp : P i
  · simpa [contribution, hp] using bounded hp
  · simp [contribution, hp]

/-- Every contribution is bounded by the corresponding weight. -/
theorem contribution_le_weight (i : ι) : contribution P w i ≤ w i :=
  contribution_le_of_active (fun _ => le_rfl)

/-- A contribution increases monotonically with activation and weight.
The weight comparison is needed only at indices active before the change. -/
theorem contribution_mono {i : ι} (active : P i → Q i)
    (weight : P i → w i ≤ z i) : contribution P w i ≤ contribution Q z i := by
  by_cases hp : P i
  · simpa [contribution, hp, active hp] using weight hp
  · simp [contribution, hp]

variable [Fintype ι]

/-- Pointwise bounds on the active weights yield a bound by their total budget. -/
theorem potential_le_sum {bound : ι → Nat} (bounded : ∀ i, P i → w i ≤ bound i) :
    potential P w ≤ ∑ i, bound i :=
  Finset.sum_le_sum (fun i _ => contribution_le_of_active (bounded i))

/-- The potential is at most the total weight of the entire index type. -/
theorem potential_le_total : potential P w ≤ ∑ i, w i :=
  potential_le_sum (fun _ _ => le_rfl)

/-- A uniform bound on active weights bounds the potential by the size of the
index type times the bound. -/
theorem potential_le_card {fee : Nat} (bounded : ∀ i, P i → w i ≤ fee) :
    potential P w ≤ Fintype.card ι * fee := by
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using
    potential_le_sum (P := P) (w := w) bounded

/-- A pointwise contribution comparison transfers directly to the potential. -/
theorem potential_mono_of_contribution_le
    (pointwise : ∀ i, contribution P w i ≤ contribution Q z i) :
    potential P w ≤ potential Q z :=
  Finset.sum_le_sum (fun i _ => pointwise i)

/-- Monotonicity in both activation and active weights. -/
theorem potential_mono (active : ∀ i, P i → Q i)
    (weight : ∀ i, P i → w i ≤ z i) : potential P w ≤ potential Q z :=
  potential_mono_of_contribution_le (fun i => contribution_mono (active i) (weight i))

/-- One-sided version of potential_balance, permitting decreases outside the
specified support. -/
theorem potential_balance_le (changed : Finset ι)
    (frame : ∀ i, i ∉ changed → contribution Q z i ≤ contribution P w i) :
    potential Q z + (∑ i ∈ changed, contribution P w i) ≤
      potential P w + (∑ i ∈ changed, contribution Q z i) := by
  classical
  have old := Finset.sum_sdiff (f := contribution P w) (Finset.subset_univ changed)
  have new := Finset.sum_sdiff (f := contribution Q z) (Finset.subset_univ changed)
  have rest : (∑ i ∈ Finset.univ \ changed, contribution Q z i) ≤
      ∑ i ∈ Finset.univ \ changed, contribution P w i :=
    Finset.sum_le_sum (fun i hi => frame i (Finset.mem_sdiff.mp hi).2)
  rw [potential, potential, ← old, ← new]
  omega

/-- Local balance inequality for one possibly increasing contribution. -/
theorem potential_balance_le_one
    (frame : ∀ i, i ≠ u → contribution Q z i ≤ contribution P w i) :
    potential Q z + contribution P w u ≤ potential P w + contribution Q z u := by
  classical
  simpa using potential_balance_le (P := P) (Q := Q) (w := w) (z := z) {u}
    (fun i hi => frame i (by simpa using hi))

/-- Local balance inequality for two distinct possibly increasing contributions. -/
theorem potential_balance_le_pair (different : u ≠ v)
    (frame : ∀ i, i ≠ u → i ≠ v → contribution Q z i ≤ contribution P w i) :
    potential Q z + contribution P w u + contribution P w v ≤
      potential P w + contribution Q z u + contribution Q z v := by
  classical
  have h := potential_balance_le (P := P) (Q := Q) (w := w) (z := z) {u, v}
    (fun i hi => frame i (fun eq => hi (by simp [eq])) (fun eq => hi (by simp [eq])))
  simpa only [Finset.sum_pair different, add_assoc] using h

/-- Each supported index can increase by its own charge. The total increase
is bounded by the sum of these charges. -/
theorem potential_gain_le (changed : Finset ι) (charge : ι → Nat)
    (frame : ∀ i, i ∉ changed → contribution Q z i ≤ contribution P w i)
    (gain : ∀ i ∈ changed, contribution Q z i ≤ contribution P w i + charge i) :
    potential Q z ≤ potential P w + ∑ i ∈ changed, charge i := by
  have balance := potential_balance_le changed frame
  have localBound : (∑ i ∈ changed, contribution Q z i) ≤
      (∑ i ∈ changed, contribution P w i) + ∑ i ∈ changed, charge i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum gain
  omega

/-- A uniform charge on the support bounds the increase by its cardinality
times the charge. -/
theorem potential_gain_le_uniform (changed : Finset ι) (fee : Nat)
    (frame : ∀ i, i ∉ changed → contribution Q z i ≤ contribution P w i)
    (gain : ∀ i ∈ changed, contribution Q z i ≤ contribution P w i + fee) :
    potential Q z ≤ potential P w + changed.card * fee := by
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
    potential_gain_le changed (fun _ => fee) frame gain

omit [Fintype ι] in
private theorem sum_toFinset_le_list_sum [DecidableEq ι]
    (xs : List ι) (charge : ι → Nat) :
    (∑ i ∈ xs.toFinset, charge i) ≤ (xs.map charge).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hi : i ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hi]
      omega
    · rw [Finset.sum_insert hi]
      omega

/-- A list of affected indices can be used directly as a budget, with
repeated indices allowed and charged every time they occur. -/
theorem potential_gain_le_list (changed : List ι) (charge : ι → Nat)
    (frame : ∀ i, i ∉ changed → contribution Q z i ≤ contribution P w i)
    (gain : ∀ i ∈ changed, contribution Q z i ≤ contribution P w i + charge i) :
    potential Q z ≤ potential P w + (changed.map charge).sum := by
  classical
  have h := potential_gain_le changed.toFinset charge
    (fun i hi => frame i (by simpa using hi))
    (fun i hi => gain i (by simpa using hi))
  exact h.trans (Nat.add_le_add_left (sum_toFinset_le_list_sum changed charge) _)

/-- A uniform charge per list entry bounds the increase by length times
charge, without a distinctness assumption. -/
theorem potential_gain_le_list_uniform (changed : List ι) (fee : Nat)
    (frame : ∀ i, i ∉ changed → contribution Q z i ≤ contribution P w i)
    (gain : ∀ i ∈ changed, contribution Q z i ≤ contribution P w i + fee) :
    potential Q z ≤ potential P w + changed.length * fee := by
  classical
  have h := potential_gain_le_uniform changed.toFinset fee
    (fun i hi => frame i (by simpa using hi))
    (fun i hi => gain i (by simpa using hi))
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right fee (List.toFinset_card_le changed)) _)

/-- An increase at only one index can be bounded by its local gain. -/
theorem potential_gain_le_one {fee : Nat}
    (frame : ∀ i, i ≠ u → contribution Q z i ≤ contribution P w i)
    (gain : contribution Q z u ≤ contribution P w u + fee) :
    potential Q z ≤ potential P w + fee := by
  have h := potential_balance_le_one frame
  omega

/-- Distinct changed indices may each have a separate bound on their gain. -/
theorem potential_gain_le_pair {feeU feeV : Nat} (different : u ≠ v)
    (frame : ∀ i, i ≠ u → i ≠ v → contribution Q z i ≤ contribution P w i)
    (gainU : contribution Q z u ≤ contribution P w u + feeU)
    (gainV : contribution Q z v ≤ contribution P w v + feeV) :
    potential Q z ≤ potential P w + feeU + feeV := by
  have h := potential_balance_le_pair different frame
  omega

/-- A specified loss at a single index gives at least that much global loss
when all other contributions are nonincreasing. -/
theorem potential_loss_one {loss : Nat}
    (frame : ∀ i, i ≠ u → contribution Q z i ≤ contribution P w i)
    (drop : contribution Q z u + loss ≤ contribution P w u) :
    potential Q z + loss ≤ potential P w := by
  have h := potential_balance_le_one frame
  omega

/-- A strict drop at one index implies a strict drop in the potential if
all other contributions are nonincreasing. -/
theorem potential_lt_of_contribution_lt
    (frame : ∀ i, i ≠ u → contribution Q z i ≤ contribution P w i)
    (drop : contribution Q z u < contribution P w u) :
    potential Q z < potential P w := by
  have h := potential_loss_one (loss := 1) frame (by omega)
  omega

/-- For unchanged weights, a list containing every newly activated index
bounds the gain by the sum of its weights. -/
theorem potential_gain_le_newly_active_list (changed : List ι)
    (support : ∀ i, Q i → ¬ P i → i ∈ changed) :
    potential Q w ≤ potential P w + (changed.map w).sum := by
  apply potential_gain_le_list changed w
  · intro i hi
    apply contribution_mono (fun hq => ?_) (fun _ => le_rfl)
    by_contra hp
    exact hi (support i hq hp)
  · intro i _
    exact (contribution_le_weight (P := Q) (w := w) i).trans (Nat.le_add_left _ _)

/-- Only newly activated weights need be bounded to charge a uniform fee
per entry in a list covering all new activations. -/
theorem potential_gain_le_newly_active_list_uniform (changed : List ι) (fee : Nat)
    (support : ∀ i, Q i → ¬ P i → i ∈ changed)
    (bound : ∀ i, Q i → ¬ P i → w i ≤ fee) :
    potential Q w ≤ potential P w + changed.length * fee := by
  apply potential_gain_le_list_uniform changed fee
  · intro i hi
    apply contribution_mono (fun hq => ?_) (fun _ => le_rfl)
    by_contra hp
    exact hi (support i hq hp)
  · intro i _
    by_cases hp : P i
    · by_cases hq : Q i <;> simp [contribution, hp, hq]
    · by_cases hq : Q i
      · simpa [contribution, hp, hq] using bound i hq hp
      · simp [contribution, hp, hq]

/-- With fixed weights, the old and new potentials balance against the
weights of the newly disabled and newly enabled indices. -/
theorem potential_activation_balance :
    potential Q w + potential (fun i => P i ∧ ¬ Q i) w =
      potential P w + potential (fun i => Q i ∧ ¬ P i) w := by
  unfold potential
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [contribution, hp, hq]

/-- Unit weights count the active indices. -/
theorem potential_one_eq_card :
    potential P (fun _ => 1) = (Finset.univ.filter P).card := by
  rw [potential, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

/-- Changes in active counts are accounted for by the newly enabled and
newly disabled predicates. -/
theorem potential_count_balance :
    potential Q (fun _ => 1) + (Finset.univ.filter (fun i => P i ∧ ¬ Q i)).card =
      potential P (fun _ => 1) + (Finset.univ.filter (fun i => Q i ∧ ¬ P i)).card := by
  simpa only [potential_one_eq_card] using
    (potential_activation_balance (P := P) (Q := Q) (w := fun _ => 1))

/-- The count increases by at most the number of newly enabled indices. -/
theorem potential_count_gain_le :
    potential Q (fun _ => 1) ≤
      potential P (fun _ => 1) + (Finset.univ.filter (fun i => Q i ∧ ¬ P i)).card := by
  have h := potential_count_balance (P := P) (Q := Q)
  omega

/-- With no new activations, the number of newly disabled indices is the
exact loss in the active count. -/
theorem potential_count_loss (noNew : ∀ i, Q i → P i) :
    potential Q (fun _ => 1) + (Finset.univ.filter (fun i => P i ∧ ¬ Q i)).card =
      potential P (fun _ => 1) := by
  have h := potential_count_balance (P := P) (Q := Q)
  have empty : Finset.univ.filter (fun i => Q i ∧ ¬ P i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h => h.2 (noNew i h.1)
  simpa [empty] using h

/-- If newly enabled indices all belong to a list, the cardinality of the
active set grows by at most the list length. -/
theorem potential_count_gain_le_list (changed : List ι)
    (support : ∀ i, Q i → ¬ P i → i ∈ changed) :
    potential Q (fun _ => 1) ≤ potential P (fun _ => 1) + changed.length := by
  simpa only [Nat.mul_one] using
    potential_gain_le_newly_active_list_uniform (w := fun _ => 1) changed 1 support
      (fun _ _ _ => le_rfl)

end Engine.ActiveSet
