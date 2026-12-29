import Engine.Funding
import Engine.TripleDomain

/-! A mathematical input promise needs no chosen valid example. A
decoder and its default can be selected later, when a represented
input domain is needed. -/
namespace Engine.Kernel

variable {A B C : Type} {p : Kernel A B} {valid : A → Prop}
  {goal : A → B → Prop} {time : A → Nat}

/-- A uniform time theorem on precisely the promised inputs. -/
def RunsFor (p : Kernel A B) (valid : A → Prop) (goal : A → B → Prop)
    (time : A → Nat) : Prop :=
  p.Triple (fun x a => x = a ∧ valid x) goal time

namespace RunsFor

theorem onSample (h : p.RunsFor valid goal time) (sample : Subtype valid) :
    p.RunsOn (Domain.subtype valid sample) (fun x => goal x.val) time :=
  Triple.restrict h sample

theorem onDomain (h : p.RunsFor valid goal time) [Nonempty (Subtype valid)] :
    p.RunsOn (Domain.subtype valid (Classical.choice inferInstance)) (fun x => goal x.val) time :=
  h.onSample (Classical.choice inferInstance)

theorem of_sample {sample : Subtype valid}
    (h : p.RunsOn (Domain.subtype valid sample) (fun x => goal x.val) time) :
    p.RunsFor valid goal time := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  rintro x _ ⟨rfl, hx⟩
  exact hk ⟨x, hx⟩

/-- A promise may be empty. Its theorem is then vacuous; when it is
nonempty, any one sample theorem supplies the uniform coefficient. -/
theorem of_samples
    (h : ∀ sample : Subtype valid, p.RunsOn (Domain.subtype valid sample)
      (fun x => goal x.val) time) : p.RunsFor valid goal time := by
  classical
  by_cases hv : Nonempty (Subtype valid)
  · exact of_sample (h (Classical.choice hv))
  · exact ⟨0, fun x _ hp => (hv ⟨⟨x, hp.2⟩⟩).elim⟩

/-- Require a stronger promise to invoke the same implementation. -/
theorem weaken {valid' : A → Prop} (h : p.RunsFor valid goal time)
    (imp : ∀ x, valid' x → valid x) : p.RunsFor valid' goal time :=
  Triple.use h (fun x _ ha => ⟨x, ⟨ha.1, imp x ha.2⟩, le_rfl, fun _ hb => hb⟩)

theorem bound {larger : A → Nat} (h : p.RunsFor valid goal time)
    (le : ∀ x, valid x → time x ≤ larger x) : p.RunsFor valid goal larger := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, fun x a ha => (hk x a ha).weaken (fun _ hy => hy)
    (Nat.mul_le_mul_left K (Nat.add_le_add_right (le x ha.2) 1))⟩

theorem refine {target : A → B → Prop} (h : p.RunsFor valid goal time)
    (post : ∀ x y, valid x → goal x y → target x y) : p.RunsFor valid target time :=
  Triple.use h (fun x _ ha => ⟨x, ha, le_rfl, fun y hy => post x y ha.2 hy⟩)

private theorem retaining (h : p.RunsFor valid goal time) :
    p.Triple (fun x a => x = a ∧ valid x) (fun x y => valid x ∧ goal x y) time := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, fun x a ha => (hk x a ha).weaken (fun _ hy => ⟨ha.2, hy⟩) le_rfl⟩

/-- Compose two promised operations. The first result must satisfy the
second's promise, and its price must fit the caller's estimate. -/
theorem thenDo {q : Kernel B C} {admit : B → Prop} {result : B → C → Prop}
    {cost : B → Nat} {estimate : A → Nat}
    (h : p.RunsFor valid goal time) (next : q.RunsFor admit result cost)
    (legal : ∀ x y, valid x → goal x y → admit y)
    (price : ∀ x y, valid x → goal x y → cost y ≤ estimate x) :
    (p.thenDo q).RunsFor valid (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) := by
  have second : q.Triple (fun x y => valid x ∧ goal x y)
      (fun x z => ∃ y, goal x y ∧ result y z) estimate :=
    Triple.use next (fun x y hy =>
      ⟨y, ⟨rfl, legal x y hy.1 hy.2⟩, price x y hy.1 hy.2, fun z hz => ⟨y, hy.2, hz⟩⟩)
  exact h.retaining.thenDo second

theorem map {target : A → C → Prop} (h : p.RunsFor valid goal time) (f : B → C)
    (post : ∀ x y, valid x → goal x y → target x (f y)) :
    (p.map f).RunsFor valid target time :=
  h.retaining.map f (fun x y hy => post x y hy.1 hy.2)

end RunsFor
end Engine.Kernel

namespace Engine.repeatWhile

variable {I S B : Type} {start : I → Charged S} {more : S → Prop}
  {step : I → S → Charged S} {finish : S → B} {goal : I → B → Prop}
  {time : I → Nat} {valid : I → Prop}

/-- A priced recurrence on promised inputs, without a chosen valid input. -/
theorem proveFor (inv : I → S → Prop) (credit : I → S → Nat)
    (initial : ∀ x, valid x → inv x (start x).value ∧
      (start x).cost + credit x (start x).value ≤ time x)
    (move : ∀ x, valid x → ∀ s, inv x s → more s → inv x (step x s).value ∧
      (step x s).cost + 1 + credit x (step x s).value ≤ credit x s)
    (done : ∀ x, valid x → ∀ s, inv x s → ¬ more s → goal x (finish s)) :
    (repeatWhile start more step finish).RunsFor valid goal time :=
  Kernel.RunsFor.of_samples (fun sample => assuming (sample := sample) inv credit initial move done)

end Engine.repeatWhile

namespace Engine.consume

variable {I S A B : Type} [Inhabited A] {start : I → Charged (S × List A)}
  {step : I → S → A → List A → Charged (S × List A)} {finish : S → B}
  {goal : I → B → Prop} {time allowance : I → Nat} {valid : I → Prop}

/-- A consuming recurrence whose input is subject to a promise. -/
theorem proveFor (inv : I → S → List A → Prop) (credit : I → S → List A → Nat)
    (initial : ∀ i, valid i →
      inv i (start i).value.1 (start i).value.2 ∧
      (start i).cost + credit i (start i).value.1 (start i).value.2 ≤ time i)
    (move : ∀ i, valid i → ∀ s a rest, inv i s (a :: rest) →
      let t := step i s a rest
      inv i t.value.1 t.value.2 ∧
      t.cost + 1 + credit i t.value.1 t.value.2 ≤ credit i s (a :: rest))
    (done : ∀ i, valid i → ∀ s, inv i s [] → goal i (finish s)) :
    (consume start step finish).RunsFor valid goal time :=
  Kernel.RunsFor.of_samples (fun sample => assuming (sample := sample) inv credit initial move done)

/-- Fund a stream-consuming procedure on promised inputs without choosing
an example or fixing a decoder. -/
theorem fundedFor (inv : I → S → List A → Prop) (bank : I → S → Nat)
    (initial : ∀ i, valid i →
      inv i (start i).value.1 (start i).value.2 ∧ bank i (start i).value.1 ≤ allowance i)
    (move : ∀ i, valid i → ∀ s a rest, inv i s (a :: rest) →
      let t := step i s a rest
      inv i t.value.1 t.value.2 ∧ Funded (bank i) s rest t)
    (done : ∀ i, valid i → ∀ s, inv i s [] → goal i (finish s)) :
    (consume start step finish).RunsFor valid goal (estimate start allowance) :=
  Kernel.RunsFor.of_samples (fun sample => funded (sample := sample) inv bank initial move done)

end Engine.consume
