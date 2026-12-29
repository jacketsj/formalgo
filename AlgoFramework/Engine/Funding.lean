import Engine.Consume

/-! A stream-consuming action may insert new items by paying from a
separate bank. The number of pending items accounts for their eventual
processing; the bank accounts for both insertion and that additional work. -/
namespace Engine

variable {S A : Type}

/-- An action's bank decrease covers its price, and the price bounds
the number of newly introduced items. -/
def Funded (bank : S → Nat) (s : S) (rest : List A) (t : Charged (S × List A)) : Prop :=
  t.cost + bank t.value.1 ≤ bank s ∧ t.value.2.length ≤ rest.length + t.cost

namespace Funded

variable {bank : S → Nat} {s next : S} {rest : List A} {t : Charged (S × List A)}

theorem of_le (paid : t.cost + bank t.value.1 ≤ bank s)
    (length : t.value.2.length ≤ rest.length + t.cost) : Funded bank s rest t :=
  ⟨paid, length⟩

theorem keep : Funded bank s rest (Charged.free (s, rest)) :=
  ⟨by simp, by simp⟩

theorem appendMap {R : Type} {items : List R} {f : R → A}
    (paid : bank s = items.length + bank next) :
    Funded bank s rest ⟨(next, rest ++ items.map f), items.length⟩ :=
  ⟨by simpa only [paid] using le_rfl, by simp⟩

theorem prependMap {R : Type} {items : List R} {f : R → A}
    (paid : bank s = items.length + bank next) :
    Funded bank s rest ⟨(next, items.map f ++ rest), items.length⟩ :=
  ⟨by simpa only [paid] using le_rfl, by simp [Nat.add_comm]⟩

/-- Consuming the current item also pays the control test. Counting
each bank unit twice covers any work introduced by the insertion. -/
private theorem consume_credit (h : Funded bank s rest t) (a : A) :
    t.cost + 1 + (t.value.2.length + 2 * bank t.value.1) ≤
      (a :: rest).length + 2 * bank s := by
  have paid := h.1
  have length := h.2
  simp only [List.length_cons]
  omega

end Funded

namespace consume

variable {I B : Type}

/-- The public price accounts for construction, initial items and
the available insertion bank. -/
def estimate (start : I → Charged (S × List A)) (allowance : I → Nat) : I → Nat :=
  fun i => (start i).cost + (start i).value.2.length + allowance i

variable [Inhabited A] {start : I → Charged (S × List A)}
  {step : I → S → A → List A → Charged (S × List A)} {finish : S → B}
  {goal : I → B → Prop} {allowance : I → Nat} {valid : I → Prop} {sample : Subtype valid}

omit [Inhabited A] in
private theorem initial_credit (bank : I → S → Nat) (i : I)
    (h : bank i (start i).value.1 ≤ allowance i) :
    (start i).cost + ((start i).value.2.length + 2 * bank i (start i).value.1) ≤
      2 * estimate start allowance i := by
  unfold estimate
  omega

private theorem absorb (K n : Nat) : K * (2 * n + 1) ≤ (2 * K) * (n + 1) := by
  rw [Nat.mul_comm 2 K, Nat.mul_assoc]
  exact Nat.mul_le_mul_left K (by omega)

/-- Fund a stream-consuming procedure on the restricted input domain.
Local actions need only establish their invariant and funding law. -/
theorem funded (inv : I → S → List A → Prop) (bank : I → S → Nat)
    (initial : ∀ i, valid i →
      inv i (start i).value.1 (start i).value.2 ∧ bank i (start i).value.1 ≤ allowance i)
    (move : ∀ i, valid i → ∀ s a rest, inv i s (a :: rest) →
      let t := step i s a rest
      inv i t.value.1 t.value.2 ∧ Funded (bank i) s rest t)
    (done : ∀ i, valid i → ∀ s, inv i s [] → goal i (finish s)) :
    (consume start step finish).RunsOn (Domain.subtype valid sample)
      (fun x => goal x.val) (estimate start allowance) := by
  obtain ⟨K, h⟩ := assuming (sample := sample) (time := fun i => 2 * estimate start allowance i)
    inv (fun i s q => q.length + 2 * bank i s)
    (fun i hi => ⟨(initial i hi).1, initial_credit bank i (initial i hi).2⟩)
    (fun i hi s a rest hs =>
      ⟨(move i hi s a rest hs).1, (move i hi s a rest hs).2.consume_credit a⟩)
    done
  exact ⟨2 * K, h.bound (fun x => absorb K (estimate start allowance x.val))⟩

/-- The corresponding funding proof for an unrestricted input domain. -/
theorem fundedAll (inv : I → S → List A → Prop) (bank : I → S → Nat)
    (initial : ∀ i,
      inv i (start i).value.1 (start i).value.2 ∧ bank i (start i).value.1 ≤ allowance i)
    (move : ∀ i s a rest, inv i s (a :: rest) →
      let t := step i s a rest
      inv i t.value.1 t.value.2 ∧ Funded (bank i) s rest t)
    (done : ∀ i s, inv i s [] → goal i (finish s)) :
    (consume start step finish).RunsIn goal (estimate start allowance) := by
  obtain ⟨K, h⟩ := prove (time := fun i => 2 * estimate start allowance i)
    inv (fun i s q => q.length + 2 * bank i s)
    (fun i => ⟨(initial i).1, initial_credit bank i (initial i).2⟩)
    (fun i s a rest hs => ⟨(move i s a rest hs).1, (move i s a rest hs).2.consume_credit a⟩)
    done
  exact ⟨2 * K, h.bound (fun x => absorb K (estimate start allowance x))⟩

end consume
end Engine
