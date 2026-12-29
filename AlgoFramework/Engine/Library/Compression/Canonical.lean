import Engine.Library.Compression.Correct
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn

/-!
# Identification of compressed coordinates

Any strictly increasing enumeration with the correct image determines
both inverse labels and every rank. This is the interface for clients
which have specified their own canonical mathematical numbering.
-/

namespace Engine.Library.Compression

open Radix

variable {n d : Nat} {f : Nat → Nat} {ys rs : List Nat} {labels : Fin d → Nat}

-- Sketch: Every rank is in range, so it witnesses the corresponding
-- key in the dictionary. For the converse use the insertion invariant.
theorem Ready.mem_iff (h : Ready n f [] ys rs) (a : Nat) :
    a ∈ ys ↔ ∃ i < n, f i = a := by
  refine ⟨h.real a, ?_⟩
  rintro ⟨i, hi, rfl⟩
  obtain ⟨hr, he⟩ := h.rank i hi (by simp)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some] at he
  exact he ▸ List.getElem_mem hr

-- Sketch: The strictly sorted lists have the same elements and hence
-- agree position by position.
theorem Ready.canonical (h : Ready n f [] ys rs) (hm : StrictMono labels)
    (hc : ∀ a, (∃ i < n, f i = a) ↔ ∃ j, labels j = a) :
    ys = List.ofFn labels := by
  have hs : (List.ofFn labels).Pairwise (· < ·) := List.pairwise_ofFn.mpr hm
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => by omega) h.sorted hs
  apply (List.perm_ext_iff_of_nodup h.sorted.nodup hs.nodup).mpr
  intro a
  rw [h.mem_iff, hc, List.mem_ofFn]

-- Sketch: Read the assigned finite rank in the canonical list and
-- use injectivity of its labels to identify the rank uniquely.
theorem Ready.rank_eq (h : Ready n f [] (List.ofFn labels) rs)
    (hm : StrictMono labels) {i : Nat} (hi : i < n) (j : Fin d) (he : f i = labels j) :
    rs.getD i 0 = j.val := by
  obtain ⟨hr, hv⟩ := h.rank i hi (by simp)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
    Option.getD_some, List.getElem_ofFn] at hv
  exact congrArg Fin.val (hm.injective (hv.trans he))

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

-- Sketch: Apply the invariant after the sorted permutation has
-- been completely consumed.
theorem canonical (x : X) (hk : ∀ i, i < len x → key x i ≤ bound x)
    (hm : StrictMono labels)
    (hc : ∀ a, (∃ i < len x, key x i = a) ↔ ∃ j, labels j = a) :
    (compress len bound key x).1 = padded (len x) (List.ofFn labels) ∧
    ∀ i, i < len x → ∀ j, key x i = labels j →
      (compress len bound key x).2.getD i 0 = j.val := by
  obtain ⟨zs, ts, hz, ht⟩ := compress_spec len bound key x hk
  obtain rfl := ht.canonical hm hc
  rw [hz]
  exact ⟨rfl, fun _ hi => ht.rank_eq hm hi⟩

end Engine.Library.Compression
