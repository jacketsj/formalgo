import Engine.InclusionLaws
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Basic

/-! Represent finite sets by dense Boolean membership tables. Set updates
become list operations on the encoded coordinates. -/

namespace Engine.Inclusion

variable {n : Nat}

/-- Encode a finite set by its membership bit at each index. -/
def members (n : Nat) : Inclusion (Finset (Fin n)) (List Bool) where
  encode s := Coordinates.materialize (fun i => decide (i ∈ s))
  injective := by
    intro s t h
    have he := (coords n Bool).injective h
    apply Finset.ext
    intro i
    have hi := congrFun he i
    exact ⟨fun hs => of_decide_eq_true (hi.symm.trans (decide_eq_true hs)),
      fun ht => of_decide_eq_true (hi.trans (decide_eq_true ht))⟩

@[simp] theorem length_members (s : Finset (Fin n)) :
    ((members n).encode s).length = n :=
  Coordinates.length_materialize _

/-- The membership test can be evaluated by reading a single coordinate. -/
theorem decide_mem_members (s : Finset (Fin n)) (i : Fin n) :
    decide (i ∈ s) = Coordinates.read ((members n).encode s) i.val := by
  change _ = Coordinates.vector n (Coordinates.materialize _) i
  rw [Coordinates.vector_materialize]

theorem mem_members (s : Finset (Fin n)) (i : Fin n) :
    (i ∈ s) = (Coordinates.read ((members n).encode s) i.val = true) := by
  rw [← decide_mem_members, decide_eq_true_eq]

@[simp] theorem members_empty (n : Nat) :
    (members n).encode ∅ = List.replicate n false := by
  change Coordinates.materialize (fun i : Fin n => decide (i ∈ (∅ : Finset (Fin n)))) = _
  simp [Coordinates.materialize_const]

@[simp] theorem members_univ (n : Nat) :
    (members n).encode Finset.univ = List.replicate n true := by
  change Coordinates.materialize (fun i : Fin n => decide (i ∈ (Finset.univ : Finset (Fin n)))) = _
  simp [Coordinates.materialize_const]

@[simp] theorem members_insert (s : Finset (Fin n)) (i : Fin n) :
    (members n).encode (insert i s) = ((members n).encode s).set i.val true := by
  change Coordinates.materialize (fun j => decide (j ∈ insert i s)) =
    (Coordinates.materialize (fun j => decide (j ∈ s))).set i.val true
  rw [← Coordinates.materialize_update]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem members_singleton (i : Fin n) :
    (members n).encode {i} = (List.replicate n false).set i.val true := by
  rw [← members_empty]
  exact members_insert ∅ i

@[simp] theorem members_erase (s : Finset (Fin n)) (i : Fin n) :
    (members n).encode (s.erase i) = ((members n).encode s).set i.val false := by
  change Coordinates.materialize (fun j => decide (j ∈ s.erase i)) =
    (Coordinates.materialize (fun j => decide (j ∈ s))).set i.val false
  rw [← Coordinates.materialize_update]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem members_filter (p : Fin n → Prop) [DecidablePred p] :
    (members n).encode (Finset.univ.filter p) =
      Coordinates.materialize (fun i => decide (p i)) := by
  change Coordinates.materialize (fun i => decide (i ∈ Finset.univ.filter p)) = _
  simp

theorem members_filter_set (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (members n).encode (s.filter p) =
      Coordinates.materialize (fun i => decide (i ∈ s) && decide (p i)) := by
  change Coordinates.materialize (fun i => decide (i ∈ s.filter p)) = _
  simp

/-- Filter an encoded set pointwise against a table of predicate values. -/
theorem members_filter_zipWith (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (members n).encode (s.filter p) =
      List.zipWith (· && ·) ((members n).encode s)
        (Coordinates.materialize (fun i => decide (p i))) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [members, Coordinates.materialize, List.getElem_zipWith]

theorem members_union (s t : Finset (Fin n)) :
    (members n).encode (s ∪ t) =
      List.zipWith (· || ·) ((members n).encode s) ((members n).encode t) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [members, Coordinates.materialize, List.getElem_zipWith]

theorem members_inter (s t : Finset (Fin n)) :
    (members n).encode (s ∩ t) =
      List.zipWith (· && ·) ((members n).encode s) ((members n).encode t) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [members, Coordinates.materialize, List.getElem_zipWith]

end Engine.Inclusion
