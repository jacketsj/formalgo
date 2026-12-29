import Engine.Charged

/-! A loop may process a stream until it has no items. Each user-defined
action replaces the entire unconsumed suffix, which permits inserting,
discarding or reordering future items. No order policy is imposed. -/

namespace Engine
variable {I S A B : Type} [Inhabited A]

def consume (start : I → Charged (S × List A))
    (step : I → S → A → List A → Charged (S × List A)) (finish : S → B) :
    Kernel I B :=
  repeatWhile start (fun p => p.2.length ≠ 0)
    (fun x p => step x p.1 (p.2.headD default) p.2.tail)
    (fun p => finish p.1)

namespace consume

variable {start : I → Charged (S × List A)}
  {step : I → S → A → List A → Charged (S × List A)} {finish : S → B}
  {goal : I → B → Prop} {time : I → Nat} {valid : I → Prop} {sample : Subtype valid}

/-- Destroy the first item in the proof context as in the procedure.
Neither head/tail equations nor an input-preservation invariant are needed. -/
theorem assuming (inv : I → S → List A → Prop) (credit : I → S → List A → Nat)
    (initial : ∀ i, valid i →
      inv i (start i).value.1 (start i).value.2 ∧
      (start i).cost + credit i (start i).value.1 (start i).value.2 ≤ time i)
    (move : ∀ i, valid i → ∀ s a rest, inv i s (a :: rest) →
      let t := step i s a rest
      inv i t.value.1 t.value.2 ∧
      t.cost + 1 + credit i t.value.1 t.value.2 ≤ credit i s (a :: rest))
    (done : ∀ i, valid i → ∀ s, inv i s [] → goal i (finish s)) :
    (consume start step finish).RunsOn (Domain.subtype valid sample)
      (fun i => goal i.val) time := by
  refine repeatWhile.assuming (fun i p => inv i p.1 p.2)
    (fun i p => credit i p.1 p.2) initial ?_ ?_
  · rintro i hi ⟨s, _ | ⟨a, rest⟩⟩ h hg
    · exact absurd rfl hg
    · exact move i hi s a rest h
  · rintro i hi ⟨s, _ | ⟨a, rest⟩⟩ h hg
    · exact done i hi s h
    · exact absurd (Nat.succ_ne_zero rest.length) hg

/-- The same local proof for a program accepting every input. -/
theorem prove (inv : I → S → List A → Prop) (credit : I → S → List A → Nat)
    (initial : ∀ i, inv i (start i).value.1 (start i).value.2 ∧
      (start i).cost + credit i (start i).value.1 (start i).value.2 ≤ time i)
    (move : ∀ i s a rest, inv i s (a :: rest) →
      let t := step i s a rest
      inv i t.value.1 t.value.2 ∧
      t.cost + 1 + credit i t.value.1 t.value.2 ≤ credit i s (a :: rest))
    (done : ∀ i s, inv i s [] → goal i (finish s)) :
    (consume start step finish).RunsIn goal time := by
  refine repeatWhile.prove (fun i p => inv i p.1 p.2)
    (fun i p => credit i p.1 p.2) initial ?_ ?_
  · rintro i ⟨s, _ | ⟨a, rest⟩⟩ h hg
    · exact absurd rfl hg
    · exact move i s a rest h
  · rintro i ⟨s, _ | ⟨a, rest⟩⟩ h hg
    · exact done i s h
    · exact absurd (Nat.succ_ne_zero rest.length) hg

end consume
end Engine
