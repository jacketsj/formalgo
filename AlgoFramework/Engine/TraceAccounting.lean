import Engine.BatchKernel
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Relate observables on a whole interaction by checking a single move.
The units in this account need not be the units of running time. -/
namespace Engine.Protocol

variable {I O M : Type} {R : Type*} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
  {spec : Protocol I O M} {m n : M} {xs : List I} {ys : List O}

/-- Local charges, deposits, receipts and reserves telescope along a legal
trace, retaining both the invariant and the final reserve. -/
theorem TraceTo.telescopeOn (h : spec.TraceTo m xs n ys) (inv : M → Prop)
    (charge : O → R) (deposit : I → R) (receive : O → R) (reserve : M → R)
    (initial : inv m)
    (pay : ∀ i ∈ xs, ∀ m o n, inv m → spec.step i m o n → inv n ∧
      charge o + reserve n ≤ deposit i + receive o + reserve m) :
    inv n ∧ (ys.map charge).sum + reserve n ≤
      (xs.map deposit).sum + (ys.map receive).sum + reserve m := by
  induction h with
  | nil => exact ⟨initial, by simp⟩
  | @cons m n r i o is os hm _ ih =>
    obtain ⟨hn, hp⟩ := pay i (List.mem_cons_self) m o n initial hm
    obtain ⟨hr, ht⟩ := ih hn (fun j hj => pay j (List.mem_cons_of_mem i hj))
    refine ⟨hr, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    calc
      charge o + (os.map charge).sum + reserve r =
          charge o + ((os.map charge).sum + reserve r) := by ac_rfl
      _ ≤ charge o + ((is.map deposit).sum + (os.map receive).sum + reserve n) :=
        IsOrderedAddMonoid.add_le_add_right _ _ ht _
      _ = (is.map deposit).sum + (os.map receive).sum + (charge o + reserve n) := by ac_rfl
      _ ≤ (is.map deposit).sum + (os.map receive).sum +
          (deposit i + receive o + reserve m) :=
        IsOrderedAddMonoid.add_le_add_right _ _ hp _
      _ = deposit i + (is.map deposit).sum + (receive o + (os.map receive).sum) +
          reserve m := by ac_rfl

theorem TraceTo.telescope (h : spec.TraceTo m xs n ys) (inv : M → Prop)
    (charge : O → R) (deposit : I → R) (receive : O → R) (reserve : M → R)
    (initial : inv m)
    (pay : ∀ i m o n, inv m → spec.step i m o n → inv n ∧
      charge o + reserve n ≤ deposit i + receive o + reserve m) :
    inv n ∧ (ys.map charge).sum + reserve n ≤
      (xs.map deposit).sum + (ys.map receive).sum + reserve m :=
  h.telescopeOn inv charge deposit receive reserve initial (fun i _ => pay i)

/-- Every trace has a final logical state. -/
theorem Trace.exists_traceTo (h : spec.Trace m xs ys) : ∃ n, spec.TraceTo m xs n ys := by
  induction h with
  | nil m => exact ⟨m, .nil m⟩
  | cons move _ ih =>
    obtain ⟨n, ht⟩ := ih
    exact ⟨n, .cons move ht⟩

/-- Recover the final reserve and invariant when the trace does not
explicitly record its last state. -/
theorem Trace.telescope (h : spec.Trace m xs ys) (inv : M → Prop)
    (charge : O → R) (deposit : I → R) (receive : O → R) (reserve : M → R)
    (initial : inv m)
    (pay : ∀ i m o n, inv m → spec.step i m o n → inv n ∧
      charge o + reserve n ≤ deposit i + receive o + reserve m) :
    ∃ n, spec.TraceTo m xs n ys ∧ inv n ∧ (ys.map charge).sum + reserve n ≤
      (xs.map deposit).sum + (ys.map receive).sum + reserve m := by
  obtain ⟨n, ht⟩ := h.exists_traceTo
  exact ⟨n, ht, ht.telescope inv charge deposit receive reserve initial pay⟩

/-- Restrict local accounting to requests that actually occur. -/
theorem Trace.accountOn (h : spec.Trace m xs ys)
    (cost receive : O → Nat) (reserve : M → Nat)
    (pay : ∀ i ∈ xs, ∀ m o n, spec.step i m o n →
      cost o + reserve n ≤ receive o + reserve m) :
    (ys.map cost).sum ≤ (ys.map receive).sum + reserve m := by
  obtain ⟨n, path⟩ := h.exists_traceTo
  obtain ⟨_, ht⟩ := path.telescopeOn (fun _ => True) cost (fun _ => 0) receive reserve
    trivial (fun i hi m o n _ hm => ⟨trivial, by simpa using pay i hi m o n hm⟩)
  have hzero : (xs.map (fun _ => (0 : Nat))).sum = 0 := by simp [List.map_const']
  rw [hzero, zero_add] at ht
  exact (Nat.le_add_right _ _).trans ht

/-- Use a potential to compare two observables of the replies. -/
theorem Trace.account (h : spec.Trace m xs ys)
    (cost receive : O → Nat) (reserve : M → Nat)
    (pay : ∀ i m o n, spec.step i m o n →
      cost o + reserve n ≤ receive o + reserve m) :
    (ys.map cost).sum ≤ (ys.map receive).sum + reserve m :=
  h.accountOn cost receive reserve (fun i _ => pay i)

end Engine.Protocol
