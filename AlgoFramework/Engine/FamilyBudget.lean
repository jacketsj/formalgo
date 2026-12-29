import Engine.PathBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite-family accounting on a single nondeterministic path. The set
of charges, their weights, and their budgets may all depend on the
original input. -/

namespace Engine.Dynamics
open scoped BigOperators

variable {I S O J : Type*} {d : Dynamics S O} {init : I → S} {fee : S → S → Nat}

/-- Decompose a path into the same path measured separately by each
charge. The weighted sum bounds its original fee. No comparison is
required outside the states reachable from the specified start. -/
theorem Path.weightedFamily {s t start : S} {k : Nat} (p : d.Path fee s t k)
    (indices : Finset J) (charge : J → S → S → Nat) (weight : J → Nat)
    (reach : d.Reach start s)
    (localStep : ∀ x y, d.Reach start x → d.step x y →
      fee x y ≤ ∑ j ∈ indices, weight j * charge j x y) :
    ∃ paid : J → Nat, (∀ j ∈ indices, d.Path (charge j) s t (paid j)) ∧
      k ≤ ∑ j ∈ indices, weight j * paid j := by
  induction p with
  | nil => exact ⟨fun _ => 0, fun _ _ => .nil _, by simp⟩
  | @cons s t u n move _ ih =>
    obtain ⟨paid, paths, tail⟩ := ih (reach.tail move)
    refine ⟨fun j => charge j s t + paid j, fun j hj => .cons move (paths j hj), ?_⟩
    simp only [Nat.mul_add, Finset.sum_add_distrib]
    exact Nat.add_le_add (localStep s t reach move) tail

namespace Budget

/-- Charge each reachable edge to an input-dependent finite family of
weighted fees. Every member must have a prefix bound for that input. -/
theorem weightedFamily (indices : I → Finset J) (weight : I → J → Nat)
    (charge : I → J → S → S → Nat) (caps : I → J → Nat)
    (each : ∀ i j, j ∈ indices i → ∀ ⦃t k⦄,
      d.Path (charge i j) (init i) t k → k ≤ caps i j)
    (localStep : ∀ i s t, d.Reach (init i) s → d.step s t →
      fee s t ≤ ∑ j ∈ indices i, weight i j * charge i j s t) :
    d.Budget init fee (fun i => ∑ j ∈ indices i, weight i j * caps i j) := by
  intro i t k p
  obtain ⟨paid, paths, hbound⟩ :=
    p.weightedFamily (indices i) (charge i) (weight i) .refl (localStep i)
  exact Nat.le_trans hbound (Finset.sum_le_sum fun j hj =>
    Nat.mul_le_mul_left (weight i j) (each i j hj (paths j hj)))

/-- Unweighted input-dependent family accounting. -/
theorem family (indices : I → Finset J) (charge : I → J → S → S → Nat)
    (caps : I → J → Nat)
    (each : ∀ i j, j ∈ indices i → ∀ ⦃t k⦄,
      d.Path (charge i j) (init i) t k → k ≤ caps i j)
    (localStep : ∀ i s t, d.Reach (init i) s → d.step s t →
      fee s t ≤ ∑ j ∈ indices i, charge i j s t) :
    d.Budget init fee (fun i => ∑ j ∈ indices i, caps i j) := by
  simpa only [Nat.one_mul] using weightedFamily indices (fun _ _ => 1) charge caps each
    (fun i s t reach move => by simpa only [Nat.one_mul] using localStep i s t reach move)

/-- Sum a fixed finite family of already established budget proofs. -/
theorem sum (indices : Finset J) (charge : J → S → S → Nat) (caps : J → I → Nat)
    (each : ∀ j ∈ indices, d.Budget init (charge j) (caps j)) :
    d.Budget init (fun s t => ∑ j ∈ indices, charge j s t)
      (fun i => ∑ j ∈ indices, caps j i) :=
  family (fun _ => indices) (fun _ j => charge j) (fun i j => caps j i)
    (fun _ j hj _ _ p => each j hj p) (fun _ _ _ _ _ => le_rfl)

/-- Charge calls at a uniform price for each input, allowing that price
to vary across inputs. The local bound is needed only on reachable edges. -/
theorem variableScale {f : S → S → Nat} {cap : I → Nat}
    (h : d.Budget init f cap) (unitPrice : I → Nat)
    (le : ∀ i s t, d.Reach (init i) s → d.step s t → fee s t ≤ unitPrice i * f s t) :
    d.Budget init fee (fun i => unitPrice i * cap i) := by
  have bound := weightedFamily (d := d) (init := init) (fee := fee)
    (fun _ => ({()} : Finset Unit)) (fun i _ => unitPrice i)
    (fun _ _ => f) (fun i _ => cap i) (fun _ _ _ _ _ p => h p)
    (fun i s t reach move => by simpa using le i s t reach move)
  simpa using bound

/-- Establish the per-index prefix bounds by potential decreases, and
then account for their weighted sum on the same path. -/
theorem weightedPotential (indices : I → Finset J) (weight : I → J → Nat)
    (charge : I → J → S → S → Nat) (potential : I → J → S → Nat)
    (drop : ∀ i j, j ∈ indices i → ∀ s t, d.Reach (init i) s → d.step s t →
      charge i j s t + potential i j t ≤ potential i j s)
    (localStep : ∀ i s t, d.Reach (init i) s → d.step s t →
      fee s t ≤ ∑ j ∈ indices i, weight i j * charge i j s t) :
    d.Budget init fee (fun i => ∑ j ∈ indices i, weight i j * potential i j (init i)) := by
  apply weightedFamily indices weight charge (fun i j => potential i j (init i)) _ localStep
  intro i j hj t k p
  have zero : d.Budget (fun _ : Unit => init i) (fun _ _ => 0) (fun _ => 0) :=
    (d.byCredit (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => by simp)).fromInit
      (fun _ : Unit => init i)
  have bound := zero.amortize (g := charge i j) (fun _ s => potential i j s)
    (fun _ s t reach move => by simpa using drop i j hj s t reach move)
  simpa using bound (i := ()) p

end Budget
end Engine.Dynamics
