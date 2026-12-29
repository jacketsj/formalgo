import Engine.Device

/-! A state-dependent price may be described by the actual sequence of
states visited during a run. A coarse envelope certifies how fast these
prices can grow while the cost in the result remains the original sum. -/

namespace Engine

/-- A polynomial bound in a mathematical size parameter. -/
class PolynomialIn {A : Type} (size cost : A → Nat) : Prop where
  bound : ∃ c d : Nat, ∀ x, cost x ≤ c * (size x + 1) ^ d

/-- A change of the item representation preserves every polynomial
envelope in the length of the history, as well as the exact work. -/
instance PolynomialIn.map {I J : Type} (g : I → J) (f : List J → Nat)
    [h : PolynomialIn List.length f] :
    PolynomialIn List.length (fun xs => f (xs.map g)) := by
  obtain ⟨c,d,le⟩ := h.bound
  exact ⟨c,d,fun xs => by simpa only [List.length_map] using le (xs.map g)⟩

namespace respond
variable {I O S : Type} {start : S} {step : I → S → S × O} {price : I → S → Nat}

/-- Bound the sum of local prices under a bound on size increase.
The size need only control the price on reachable states. -/
theorem work_size (size : S → Nat) (increase : Nat) (inv : S → Prop)
    (init : inv start)
    (move : ∀ i s, inv s → inv (step i s).1 ∧ price i s ≤ size s ∧
      size (step i s).1 ≤ size s + increase) (xs : List I) :
    work start step price xs ≤ (size start + increase * xs.length + 1) * xs.length := by
  induction xs generalizing start with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi, hp, hs⟩ := move i start init
    rw [work_cons, List.length_cons, Nat.mul_succ (size start + _ + 1), Nat.mul_succ]
    have le := Nat.le_trans (ih hi) (Nat.mul_le_mul_right xs.length
      (show size (step i start).1 + increase * xs.length + 1 ≤
        size start + (increase * xs.length + increase) + 1 by omega))
    omega

/-- Local control on size yields a polynomial envelope without changing
the statement or evaluating the price before processing the requests. -/
theorem controlled (size : S → Nat) (increase : Nat) (inv : S → Prop)
    (init : inv start)
    (move : ∀ i s, inv s → inv (step i s).1 ∧ price i s ≤ size s ∧
      size (step i s).1 ≤ size s + increase) :
    PolynomialIn List.length (work start step price) := by
  refine ⟨size start + increase + 1, 2, fun xs => ?_⟩
  rw [Nat.pow_two, ← Nat.mul_assoc]
  apply Nat.le_trans (work_size size increase inv init move xs)
  apply Nat.mul_le_mul _ (Nat.le_succ _)
  rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul]
  omega

/-- The most common case is that the price itself is a size. -/
theorem gradual (size : S → Nat) (increase : Nat)
    (move : ∀ i s, size (step i s).1 ≤ size s + increase) :
    PolynomialIn List.length (work start step (fun _ s => size s)) :=
  controlled size increase (fun _ => True) trivial fun i s _ => ⟨trivial, le_rfl, move i s⟩

end respond
end Engine
