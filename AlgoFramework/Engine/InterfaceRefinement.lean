import Engine.Interface
import Mathlib.Data.Nat.Find

/-! Substitution with changes of both semantic model and price.
A private credit account can cross the boundary in either direction
without becoming part of the client state. -/
namespace Engine

/-- Eliminate a logical witness while retaining a sufficient balance.
Only the proof uses the minimum. No search is added to an operation. -/
theorem leastReserve {X W : Type} (rel : X → W → Prop) (cost : X → W → Nat) :
    ∃ best : X → Nat,
      (∀ x, (∃ w, rel x w) → ∃ w, rel x w ∧ cost x w = best x) ∧
      (∀ x w, rel x w → best x ≤ cost x w) := by
  classical
  let existsAt (x : X) (n : Nat) := ∃ w, rel x w ∧ cost x w = n
  let best (x : X) := if h : ∃ n, existsAt x n then Nat.find h else 0
  refine ⟨best, ?_, ?_⟩
  · rintro x ⟨w, hw⟩
    have h : ∃ n, existsAt x n := ⟨cost x w, w, hw, rfl⟩
    obtain ⟨v, hv, eq⟩ := Nat.find_spec h
    exact ⟨v, hv, by simpa [best, h] using eq⟩
  · intro x w hw
    have h : ∃ n, existsAt x n := ⟨cost x w, w, hw, rfl⟩
    simpa [best, h] using (Nat.find_min' h (show existsAt x (cost x w) from ⟨w, hw, rfl⟩))

namespace Interface
variable {P I O M N W : Type} {a : Interface P I O M} {b : Interface P I O N}
    {c : Interface P I O W} {d : Component P I O}

/-- Every implementation can be substituted directly. Clients of the
outer interface need neither the inner model nor its price proof. -/
def Refines (a : Interface P I O M) (b : Interface P I O N) : Prop :=
  ∀ d, a.Accepts d → b.Accepts d

theorem Refines.refl (a : Interface P I O M) : a.Refines a :=
  fun _ h => h

theorem Refines.trans (h : a.Refines b) (g : b.Refines c) : a.Refines c :=
  fun d hd => g d (h d hd)

theorem Accepts.refine (h : a.Accepts d) (g : a.Refines b) : b.Accepts d := g d h

/-- Match one logical request. The relation may be many-to-many.
Stored credit pays for occasional expensive calls. One comparison of
setup costs covers both the initial credit and construction. -/
theorem amortizes (rel : P → M → N → Prop) (bank : P → M → N → Nat) (factor : Nat)
    (init : ∀ p, let m := (a.spec p).initial
      let n := (b.spec p).initial
      rel p m n ∧ a.build p + 1 + bank p m n ≤ factor * (b.build p + 1))
    (allow : ∀ p m n i, rel p m n → b.legal p n i → a.legal p m i)
    (move : ∀ p m n i o u, rel p m n → b.legal p n i → (a.spec p).step i m o u →
      ∃ v, (b.spec p).step i n o v ∧ rel p u v ∧
        a.fee p m i + 1 + bank p u v ≤ factor * (b.fee p n i + 1) + bank p m n) :
    a.Refines b := by
  rintro impl ⟨K, h⟩
  refine ⟨K * factor, fun p => ?_⟩
  obtain ⟨rep, credit, s, k, op, setup, related, paid⟩ := h p
  let view (x : impl.State × N) (m : M) := rep x.1 m ∧ rel p m x.2
  let total (x : impl.State × N) (m : M) := credit x.1 m + K * bank p m x.2
  obtain ⟨cost, least, le⟩ := leastReserve view total
  obtain ⟨first, budget⟩ := init p
  refine ⟨fun t n => ∃ m, view (t, n) m, fun t n => cost (t, n), s, k, ?_,
    setup, ⟨_, related, first⟩, ?_⟩
  · intro i t n hx legal
    obtain ⟨m, ⟨hr, hr'⟩, eq⟩ := least (t, n) hx
    obtain ⟨r, o, j, u, run, step, hu, hc⟩ :=
      op i t m hr (allow p m n i hr' legal)
    obtain ⟨v, hs, hv, hp⟩ := move p m n i o u hr' legal step
    have hle := le (r, v) u ⟨hu, hv⟩
    have charge := Nat.mul_le_mul_left K hp
    rw [Nat.mul_add, Nat.mul_add K (factor * _), ← Nat.mul_assoc] at charge
    refine ⟨r, o, j, v, run, hs, ⟨u, hu, hv⟩, ?_⟩
    dsimp only [total] at hle hc eq ⊢
    omega
  · have hle := le (s, (b.spec p).initial) _ ⟨related, first⟩
    have charge := Nat.mul_le_mul_left K budget
    rw [Nat.mul_add, ← Nat.mul_assoc] at charge
    dsimp only [total] at hle paid ⊢
    omega

/-- For constant-time interfaces plain protocol refinement is sufficient. -/
theorem flat_refines {s : P → Protocol I O M} {t : P → Protocol I O N}
    (h : ∀ p, (s p).Refines (t p)) : (flat s).Refines (flat t) := by
  refine amortizes (fun p => (h p).choose) (fun _ _ _ => 0) 1
    (fun p => ⟨(h p).choose_spec.1, le_rfl⟩) (fun _ _ _ _ _ _ => trivial) ?_
  intro p m n i o u related _ step
  obtain ⟨v, ok, next⟩ := (h p).choose_spec.2 i m n o u related step
  exact ⟨v, ok, next, le_rfl⟩

end Interface
end Engine
