import Engine.Library.MergeSort.Refine
import Engine.Library.Radix.Correct

/-!
# Agreement of stable radix and opaque merge sort

The opaque algorithm compares an earlier list item to a later
one. Giving equal keys their original order therefore leaves every
branch unchanged. The same ordering characterizes the radix output.
-/

namespace Engine.Library.Radix

variable {Q X : Type} {R : Q → Type} {n : ℕ}

def stable (f : Nat → Nat) (i j : Nat) : Prop :=
  f i < f j ∨ (f i = f j ∧ i ≤ j)

private def before (f : Nat → Nat) (i j : Fin n) : Bool :=
  decide (f i.val < f j.val ∨ (f i.val = f j.val ∧ i.val ≤ j.val))

-- Sketch: The refined merge comparator orders equal-key items
-- by increasing index. Two permutations in this order must agree.
theorem order_eq_sort (len bound : X → Nat) (key : X → Nat → Nat) (x : X)
    (hn : len x = n) (hk : ∀ i, i < len x → key x i ≤ bound x)
    (cmp : Fin n → Fin n → Method R Bool) (reply : ∀ q, R q)
    (hc : ∀ i j, (cmp i j).interpret (M := Id) reply =
      decide (key x i.val ≤ key x j.val)) :
    order len bound key x =
      (((Method.sortM cmp (List.finRange n)).interpret (M := Id) reply).map Fin.val) := by
  have agree : ∀ i j : Fin n, i < j →
      (cmp i j).interpret (M := Id) reply = before (key x) i j := by
    intro i j h
    rw [hc,before]
    exact decide_eq_decide.mpr (by omega)
  have trans : ∀ i j k : Fin n, before (key x) i j = true →
      before (key x) j k = true → before (key x) i k = true := by
    simp only [before,decide_eq_true_eq]
    intros
    omega
  have full : ∀ i j : Fin n, (before (key x) i j || before (key x) j i) = true := by
    simp only [before,Bool.or_eq_true,decide_eq_true_eq]
    intros
    omega
  obtain ⟨hp,hs⟩ := Method.sortM_interpret_refined cmp reply (· < ·) (before (key x))
    agree trans full _ (List.pairwise_lt_finRange n)
  refine List.Perm.eq_of_pairwise (le := stable (key x)) ?_ ?_ ?_ ?_
  · intro i j _ _ a b
    unfold stable at *
    omega
  · apply (order_sorted len bound key x hk).imp
    intro a b h
    unfold Prior at h
    unfold stable
    omega
  · rw [List.pairwise_map]
    simpa only [before,decide_eq_true_eq,stable] using hs
  · have he : (List.finRange n).map Fin.val = List.range (len x) := by
      rw [hn]
      apply List.ext_getElem <;> simp
    have h := hp.map Fin.val
    rw [he] at h
    exact (order_perm len bound key x).trans h.symm

end Engine.Library.Radix
