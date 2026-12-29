import Engine.MapCalls

/-! Uniform per-item estimates for a batch of certified calls. The
list may be empty, and both the framing overhead and final projection
remain charged on that branch. -/

namespace Engine.Algorithm

theorem mapCaptured_cost_le {X A B : Type} {op : X → A → B}
    (inner : Algorithm (fun z : X × A => op z.1 z.2))
    (x : List A × X) (cap : Nat)
    (h : ∀ a ∈ x.1, inner.cost (x.2, a) ≤ cap) :
    (mapCaptured op inner).cost x ≤ x.1.length * (cap + 3) + 2 := by
  change (x.1.map (fun a => inner.cost (x.2, a) + 3)).sum + 2 ≤ _
  suffices (x.1.map (fun a => inner.cost (x.2, a) + 3)).sum ≤ x.1.length * (cap + 3) by
    omega
  generalize x.1 = xs at h ⊢
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

end Engine.Algorithm
