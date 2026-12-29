import Engine.ServiceStream
import Engine.PrefixEdit

/-! An unchanged projection of a private state can determine which public
interface the service provides. Prove the observation and accounting laws
independently, without carrying a redundant configuration equality. -/
namespace Engine

variable {P I O M S A : Type}

namespace service

variable {start : P → Charged S} {step : S → I → Charged (S × O)}
    {spec : P → Protocol I O M} {size : P → Nat}

/-- A fixed configuration can be recovered from the state. The public
operation law is stated at exactly that configuration. -/
theorem indexed (fee : Nat) (config : S → P) (view : S → M) (credit : S → Nat)
    (init : ∀ p, let z := start p; config z.value = p ∧
      view z.value = (spec p).initial ∧ z.cost + credit z.value ≤ size p)
    (keep : ∀ s i, config (step s i).value.1 = config s)
    (pay : ∀ s i, (step s i).cost + credit (step s i).value.1 ≤ fee + credit s)
    (move : ∀ s i, let r := (step s i).value
      (spec (config s)).step i (view s) r.2 (view r.1)) :
    (service start step).Provides spec (fun p => size p + 1) (fun _ _ => fee + 1) := by
  refine amortized (build := size) (fee := fun _ => fee) (fun _ => view)
    (fun p s => config s = p) (fun _ => credit) init ?_
  rintro _ s i rfl
  exact ⟨keep s i, move s i, pay s i⟩

end service

/-- Additive credit stored in items plus an allowance for the current
control state. On an early stop, no credit from the suffix is spent. -/
theorem editPrefix.amortized (visit : S → A → A × S × Bool)
    (weight : A → Nat) (allowance : S → Nat)
    (pay : ∀ s a, let t := visit s a
      1 + weight t.1 + (if t.2.2 then allowance t.2.1 else 0) ≤ allowance s + weight a)
    (s : S) (xs : List A) :
    (editPrefix visit s xs).cost + ((editPrefix visit s xs).value.1.map weight).sum ≤
      allowance s + (xs.map weight).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    have hp := pay s a
    have h := ih (visit s a).2.1
    cases e : (visit s a).2.2 <;> simp only [editPrefix.cons, e, Bool.false_eq_true,
      if_true, if_false, Charged.pay_value, Charged.pay_cost, List.map_cons,
      List.sum_cons] at hp ⊢ <;> omega

end Engine
