import Engine.IncidenceWalk

/-! Local updates of signed vertex balances and the cache of net inflows
for bounded, nonnegative coordinates on a finite incidence system. -/

open scoped BigOperators

namespace Engine.Incidence

section DebitCredit

variable {V R : Type*} [DecidableEq V] [AddCommGroup R]

/-- Debit one coordinate and credit another by the same amount. The credit
reads the debited vector, so equal endpoints cancel. -/
def debitCredit (z : V → R) (u v : V) (d : R) : V → R :=
  let z' := Function.update z u (z u - d)
  Function.update z' v (z' v + d)

theorem debitCredit_apply (z : V → R) (u v : V) (d : R) (i : V) :
    debitCredit z u v d i = z i - transfer u v d i := by
  by_cases hu : i = u
  · subst i
    by_cases huv : u = v
    · subst v
      simp [debitCredit]
    · simp [debitCredit, transfer, huv, Ne.symm huv]
  · by_cases hv : i = v
    · subst i
      simp [debitCredit, transfer, hu, Ne.symm hu]
    · simp [debitCredit, transfer, hu, hv, Ne.symm hu, Ne.symm hv]

@[simp] theorem debitCredit_self (z : V → R) (u : V) (d : R) :
    debitCredit z u u d = z := by
  funext i
  simp [debitCredit_apply]

@[simp] theorem debitCredit_zero (z : V → R) (u v : V) :
    debitCredit z u v 0 = z := by
  funext i
  simp [debitCredit_apply]

theorem debitCredit_tail (z : V → R) (u v : V) (d : R) (h : u ≠ v) :
    debitCredit z u v d u = z u - d := by
  simp [debitCredit_apply, transfer, Ne.symm h]

theorem debitCredit_head (z : V → R) (u v : V) (d : R) (h : u ≠ v) :
    debitCredit z u v d v = z v + d := by
  simp [debitCredit_apply, transfer, h]

theorem debitCredit_other (z : V → R) (u v : V) (d : R) (i : V)
    (hu : i ≠ u) (hv : i ≠ v) : debitCredit z u v d i = z i := by
  simp [debitCredit_apply, transfer, Ne.symm hu, Ne.symm hv]

theorem sum_debitCredit (z : V → R) (u v : V) (d : R) (S : Finset V) :
    ∑ i ∈ S, debitCredit z u v d i =
      (∑ i ∈ S, z i) - ((if u ∈ S then d else 0) - (if v ∈ S then d else 0)) := by
  simp_rw [debitCredit_apply, Finset.sum_sub_distrib]
  rw [sum_transfer]

theorem sum_debitCredit_univ [Fintype V] (z : V → R) (u v : V) (d : R) :
    ∑ i, debitCredit z u v d i = ∑ i, z i := by
  rw [sum_debitCredit]
  simp

end DebitCredit

/-- On a protected set, the debit may consume at most the available balance.
The credit and every untouched coordinate preserve nonnegativity. -/
theorem debitCredit_nonneg {V : Type*} [DecidableEq V] (z : V → Int)
    (u v : V) (d : Nat) (P : V → Prop)
    (hz : ∀ i, P i → 0 ≤ z i) (hd : P u → u ≠ v → (d : Int) ≤ z u) :
    ∀ i, P i → 0 ≤ debitCredit z u v (d : Int) i := by
  intro i hi
  by_cases huv : u = v
  · subst v
    simpa using hz i hi
  by_cases hu : i = u
  · subst i
    rw [debitCredit_tail z u v (d : Int) huv]
    exact sub_nonneg.mpr (hd hi huv)
  by_cases hv : i = v
  · subst i
    rw [debitCredit_head z u v (d : Int) huv]
    have := hz v hi
    omega
  rw [debitCredit_other z u v (d : Int) i hu hv]
  exact hz i hi

section Inflow

variable {V E : Type*} [DecidableEq V] [Fintype E] (g : Incidence V E)

/-- Signed incoming quantity minus outgoing quantity at each vertex. -/
def inflow (x : E → Nat) (i : V) : Int :=
  -g.net (fun e => (x e : Int)) i

@[simp] theorem inflow_zero (i : V) : g.inflow (fun _ => 0) i = 0 := by
  simp [inflow]

theorem inflow_move [DecidableEq E] (cap x : E → Nat) (a : Direction E)
    (d : Nat) (hd : d ≤ slack cap x a) :
    g.inflow (move x a d) = debitCredit (g.inflow x) (g.tail a) (g.head a) (d : Int) := by
  funext i
  rw [debitCredit_apply]
  simp only [inflow, g.net_move cap x a d hd i]
  abel

end Inflow

section Slack

variable {E : Type*}

/-- Two directions with the same edge identifier are equal or reversed. -/
theorem direction_eq_or_flip (a b : Direction E) (h : b.1 = a.1) :
    b = a ∨ b = flip a := by
  rcases a with ⟨e, ba⟩
  rcases b with ⟨f, bb⟩
  change f = e at h
  subst f
  cases ba <;> cases bb <;> simp [flip]

variable [DecidableEq E]

/-- Every direction except the reversal of the moved direction has
nonincreasing slack. -/
theorem slack_move_le_of_ne_flip (cap x : E → Nat) (a b : Direction E)
    (d : Nat) (h : b ≠ flip a) :
    slack cap (move x a d) b ≤ slack cap x b := by
  by_cases he : b.1 = a.1
  · rcases direction_eq_or_flip a b he with rfl | hb
    · rw [slack_move]
      exact Nat.sub_le _ _
    · exact False.elim (h hb)
  rw [slack_move_other cap x a b d he]

/-- A direction becoming positive when it was previously zero must be the
reversal of the moved direction. -/
theorem eq_flip_of_new_slack_pos (cap x : E → Nat) (a b : Direction E)
    (d : Nat) (hz : slack cap x b = 0)
    (hp : 0 < slack cap (move x a d) b) : b = flip a := by
  by_contra h
  have hl := slack_move_le_of_ne_flip cap x a b d h
  omega

omit [DecidableEq E] in
/-- The two oriented slacks of a bounded coordinate sum to its capacity. -/
theorem slack_add_flip (cap x : E → Nat) (a : Direction E)
    (hx : x a.1 ≤ cap a.1) :
    slack cap x a + slack cap x (flip a) = cap a.1 := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [slack, flip] at * <;> omega

end Slack

/-- Coordinates and a cached vector of their signed net inflows. -/
structure TransferState (V E : Type*) where
  vector : E → Nat
  balance : V → Int

namespace TransferState

variable {V E : Type*} [DecidableEq V]

/-- Edit one bounded coordinate and update the balance cache at its endpoints. -/
def move [DecidableEq E] (s : TransferState V E) (g : Incidence V E)
    (a : Direction E) (d : Nat) : TransferState V E :=
  ⟨Incidence.move s.vector a d, debitCredit s.balance (g.tail a) (g.head a) (d : Int)⟩

@[simp] theorem move_vector [DecidableEq E] (s : TransferState V E) (g : Incidence V E)
    (a : Direction E) (d : Nat) : (s.move g a d).vector = Incidence.move s.vector a d := rfl

@[simp] theorem move_balance [DecidableEq E] (s : TransferState V E) (g : Incidence V E)
    (a : Direction E) (d : Nat) :
    (s.move g a d).balance = debitCredit s.balance (g.tail a) (g.head a) (d : Int) := rfl

theorem move_balance_other [DecidableEq E] (s : TransferState V E) (g : Incidence V E)
    (a : Direction E) (d : Nat) (i : V) (ht : i ≠ g.tail a) (hh : i ≠ g.head a) :
    (s.move g a d).balance i = s.balance i :=
  debitCredit_other s.balance (g.tail a) (g.head a) (d : Int) i ht hh

theorem move_balance_nonneg [DecidableEq E] (s : TransferState V E) (g : Incidence V E)
    (a : Direction E) (d : Nat) (P : V → Prop)
    (hz : ∀ i, P i → 0 ≤ s.balance i)
    (hd : P (g.tail a) → g.tail a ≠ g.head a → (d : Int) ≤ s.balance (g.tail a)) :
    ∀ i, P i → 0 ≤ (s.move g a d).balance i :=
  debitCredit_nonneg s.balance (g.tail a) (g.head a) d P hz hd

variable [Fintype E] (g : Incidence V E) (cap : E → Nat)

/-- The coordinates respect their capacities and the balance cache is exact. -/
def Valid (s : TransferState V E) : Prop :=
  (∀ e, s.vector e ≤ cap e) ∧ s.balance = g.inflow s.vector

/-- Initialize an exact cache from given coordinate values. -/
def ofVector (x : E → Nat) : TransferState V E := ⟨x, g.inflow x⟩

theorem ofVector_valid (x : E → Nat) (hx : ∀ e, x e ≤ cap e) :
    Valid g cap (ofVector g x) := ⟨hx, rfl⟩

variable {g cap} {s : TransferState V E}

theorem Valid.move [DecidableEq E] (h : Valid g cap s)
    (a : Direction E) (d : Nat) (hd : d ≤ slack cap s.vector a) :
    Valid g cap (s.move g a d) := by
  refine ⟨move_le cap s.vector a d h.1 hd, ?_⟩
  change debitCredit s.balance (g.tail a) (g.head a) (d : Int) =
    g.inflow (Incidence.move s.vector a d)
  rw [h.2, g.inflow_move cap s.vector a d hd]

end TransferState

end Engine.Incidence
