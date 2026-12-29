import Engine.Balance

/-! A local potential argument can use an invariant. Both observations
in the progress estimate can depend on the step number. -/
namespace Engine.History.Contracts

theorem along {v g : Nat → Nat} {k : Nat} (hk : 0 < k)
    (progress : ∀ t, v (t + 1) + g t ≤ v t) (rate : ∀ t, v t ≤ k * g t) :
    Contracts v k := by
  refine ⟨hk, fun t => ?_⟩
  have h := Nat.mul_le_mul_left k (progress t)
  rw [Nat.mul_add] at h
  have := rate t
  omega

theorem of_gain_on {S : Type*} (next : S → S) (init : S)
    (P : S → Prop) (value gain : S → Nat) {k : Nat} (hk : 0 < k)
    (start : P init) (keep : ∀ s, P s → P (next s))
    (progress : ∀ s, P s → value (next s) + gain s ≤ value s)
    (rate : ∀ s, P s → value s ≤ k * gain s) :
    Contracts (fun t => value (atStep next init t)) k := by
  have inv (t : Nat) : P (atStep next init t) := by
    induction t with
    | zero => exact start
    | succ t ih => rw [atStep_succ]; exact keep _ ih
  refine along (g := fun t => gain (atStep next init t)) hk ?_ (fun t => rate _ (inv t))
  intro t
  rw [atStep_succ]
  exact progress _ (inv t)

end Engine.History.Contracts
