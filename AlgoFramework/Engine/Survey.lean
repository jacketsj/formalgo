import Engine.BatchKernel

/-! A bounded survey of a service's work retains its input list and discards replies. -/
namespace Engine.Kernel

variable {S I O : Type} [Inhabited I]

private def surveyStep (q : Kernel ((S × I) × Nat) ((S × O) × Nat)) :
    Kernel ((List I × Nat) × (S × Nat)) ((List I × Nat) × (S × Nat)) :=
  (act (fun x => (x.1, ((x.2.1, (x.1.1[x.1.2]?).getD default), x.2.2)))).thenDo
    ((q.second (List I × Nat)).thenDo
      (act (fun x => ((x.1.1, x.1.2 + 1), (x.2.1.1, x.2.2 - 1)))))

private def surveyMore (x : (List I × Nat) × (S × Nat)) : Prop :=
  x.1.2 < x.1.1.length ∧ x.2.2 ≠ 0

/-- Survey the requests in order, using the remaining allowance for each
call, and retain the original request list. Each loop test consumes one
unit of allowance, including the final test. -/
def survey (q : Kernel ((S × I) × Nat) ((S × O) × Nat)) :
    Kernel ((List I × S) × Nat) ((List I × S) × Nat) :=
  (act (fun x => ((x.1.1, 0), (x.1.2, x.2)))).thenDo
    ((loop surveyMore (surveyStep q)).thenDo
      (act (fun x => ((x.1.1, x.2.1), x.2.2 - 1))))

private theorem surveyStep_run {q : Kernel ((S × I) × Nat) ((S × O) × Nat)}
    {s : S} {i : I} {n m j : Nat} {z : S × O} (pre rest : List I)
    (h : q.run ((s, i), n) (z, m) j) :
    (surveyStep q).run ((pre ++ i :: rest, pre.length), (s, n))
      ((pre ++ i :: rest, pre.length + 1), (z.1, m - 1)) (1 + (j + 1)) := by
  have hget : ((pre ++ i :: rest)[pre.length]?).getD default = i := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  refine ⟨((pre ++ i :: rest, pre.length), ((s, i), n)), 1, j + 1, ⟨?_, rfl⟩,
    ⟨((pre ++ i :: rest, pre.length), (z, m)), j, 1, ⟨h, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  simp only [hget]

private theorem surveyRepeat {p : Kernel (S × I) (S × O)}
    {q : Kernel ((S × I) × Nat) ((S × O) × Nat)} {factor : Nat}
    (localRun : ∀ {x y k}, p.run x y k → ∀ n : Nat,
      ∃ z j, q.run (x, n) (z, n - k) j ∧ (k < n → z = y) ∧ j ≤ factor * (min n k + 1))
    {s t : S} {xs : List I} {ys : List O} {k : Nat} (h : Conversation p s xs t ys k)
    (pre : List I) (n : Nat) :
    ∃ u idx j, Repeat surveyMore (surveyStep q) ((pre ++ xs, pre.length), (s, n))
        ((pre ++ xs, idx), (u, n - (k - 1))) j ∧ j ≤ (2 * factor + 3) * n + 1 := by
  induction h generalizing pre n with
  | nil s =>
    simp only [List.append_nil, Nat.sub_self, Nat.sub_zero]
    exact ⟨s, pre.length, 1, Repeat.stop (by simp [surveyMore]), by omega⟩
  | @cons s t u i o xs ys k j hm ht ih =>
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_sub]
      exact ⟨s, pre.length, 1, Repeat.stop (by simp [surveyMore]), by omega⟩
    have hg : surveyMore ((pre ++ i :: xs, pre.length), (s, n)) := by
      simp [surveyMore, hn]
    obtain ⟨z, cost, hr, he, hc⟩ := localRun hm n
    have hstep := surveyStep_run pre xs hr
    by_cases hk : k < n
    · have hz := he hk
      subst z
      obtain ⟨v, idx, tailCost, htail, hbound⟩ := ih (pre ++ [i]) (n - k - 1)
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at htail
      have hfuel : n - k - 1 - (j - 1) = n - (1 + k + j - 1) := by
        have hj : 0 < j := by cases ht <;> omega
        omega
      rw [hfuel] at htail
      refine ⟨v, idx, 1 + (1 + (cost + 1)) + tailCost, Repeat.step hg hstep htail, ?_⟩
      rw [Nat.min_eq_right (Nat.le_of_lt hk)] at hc
      have hsplit : n = (k + 1) + (n - k - 1) := by omega
      have hpay : factor * (k + 1) + 3 ≤ (2 * factor + 3) * (k + 1) := by
        have h := Nat.mul_le_mul_right (k + 1) (show factor + 3 ≤ 2 * factor + 3 by omega)
        rw [Nat.add_mul] at h
        omega
      have hsum : (2 * factor + 3) * n =
          (2 * factor + 3) * (k + 1) + (2 * factor + 3) * (n - k - 1) :=
        (congrArg (fun a => (2 * factor + 3) * a) hsplit).trans (Nat.mul_add _ _ _)
      omega
    · have hzero : n - k - 1 = 0 := by omega
      rw [hzero] at hstep
      have hdry : n - (1 + k + j - 1) = 0 := by omega
      refine ⟨z.1, pre.length + 1, 1 + (1 + (cost + 1)) + 1, ?_, ?_⟩
      · rw [hdry]
        exact Repeat.step hg hstep (Repeat.stop (by simp [surveyMore]))
      · rw [Nat.min_eq_left (by omega)] at hc
        have hle : factor * (n + 1) ≤ 2 * factor * n := by
          calc
            _ ≤ factor * (2 * n) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm factor 2]
        rw [Nat.add_mul]
        omega

/-- A survey consumes exactly the truncated work of the conversation, with
linear overhead in the supplied allowance. Its final service state need
not agree with the complete conversation once the allowance is exhausted. -/
theorem Conversation.survey {p : Kernel (S × I) (S × O)}
    {q : Kernel ((S × I) × Nat) ((S × O) × Nat)} {factor : Nat}
    (localRun : ∀ {x y k}, p.run x y k → ∀ n : Nat,
      ∃ z j, q.run (x, n) (z, n - k) j ∧ (k < n → z = y) ∧ j ≤ factor * (min n k + 1))
    {s t : S} {xs : List I} {ys : List O} {k : Nat} (h : Conversation p s xs t ys k)
    (n : Nat) : ∃ u j, (Kernel.survey q).run ((xs, s), n) ((xs, u), n - k) j ∧
      j ≤ (2 * factor + 3) * (n + 1) := by
  obtain ⟨u, idx, j, hr, hb⟩ := surveyRepeat localRun h [] n
  simp only [List.nil_append, List.length_nil] at hr
  refine ⟨u, 1 + (j + 1), ?_, ?_⟩
  · refine ⟨((xs, 0), (s, n)), 1, j + 1, ⟨rfl, rfl⟩,
      ⟨((xs, idx), (u, n - (k - 1))), j, 1, hr, ⟨?_, rfl⟩, rfl⟩, rfl⟩
    have hk : 0 < k := by cases h <;> omega
    change ((xs, u), n - k) = ((xs, u), n - (k - 1) - 1)
    congr 1
    omega
  · rw [Nat.mul_add, Nat.mul_one]
    omega

end Engine.Kernel
