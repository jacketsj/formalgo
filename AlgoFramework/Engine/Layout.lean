import Mathlib.Data.Fintype.Card
import Engine.Linked
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Canonical finite representation of a table of lists. Each occurrence has
a separate position, even if two successive entries have the same value. -/
namespace Engine.Access.Linked
open scoped BigOperators
variable {n : ℕ} (rows : Fin n → List (Fin n))

def slots := (List.finRange n).flatMap fun v =>
  (List.range (rows v).length).map (v, ·)

theorem slots_length : (slots rows).length = ∑ v, (rows v).length := by
  have e : (List.finRange n).toFinset = Finset.univ := by ext; simp
  simp only [slots, List.length_flatMap, List.length_map, List.length_range]
  rw [← List.sum_toFinset (fun v => (rows v).length) (List.nodup_finRange n), e]

def capacity := 3*n+2 + 2*(slots rows).length

def pointer (v : Fin n) (k : ℕ) :=
  if k < (rows v).length then 3*n+3 + 2*(slots rows).idxOf (v,k) else 0

def contents (tag : Fin n → ℕ) (header j : ℕ) : ℕ :=
  if j < 3*n+2 then
    if j = 1 then header
    else if h : (j-2)/3 < n then
      let v : Fin n := ⟨(j-2)/3, h⟩
      if j % 3 = 1 then pointer rows v 0 else if j % 3 = 0 then tag v else 0
    else 0
  else
    let i := j - (3*n+2)
    match (slots rows)[i/2]? with
    | none => 0
    | some (v,k) =>
      if i % 2 = 0 then pointer rows v (k+1) else ((rows v)[k]?.map addr).getD 0

variable {rows} {tag : Fin n → ℕ} {header : ℕ} {a : Array ℕ}

def Represents (a : Array ℕ) (rows : Fin n → List (Fin n)) (tag : Fin n → ℕ) (header : ℕ) :=
  ∀ j, j ≠ 0 → j < capacity rows → cell a j = contents rows tag header j

theorem Represents.record (h : Represents a rows tag header) (v : Fin n) :
    cell a (addr v) = pointer rows v 0 ∧ cell a (addr v-1) = tag v ∧
    cell a (addr v-1-1) = 0 := by
  have get (j : ℕ) (lo : addr v - 2 ≤ j) (hi : j ≤ addr v) :
      cell a j = if j % 3 = 1 then pointer rows v 0 else if j % 3 = 0 then tag v else 0 := by
    unfold addr at *
    rw [h j (by omega) (by unfold capacity; omega)]
    unfold contents
    rw [if_pos (by omega), if_neg (by omega), dif_pos (by omega)]
    have he : (⟨(j-2)/3, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
    simp only [he]
  unfold addr at *
  rw [get _ (by omega) (by omega), get _ (by omega) (by omega), get _ (by omega) (by omega)]
  split_ifs <;> omega

theorem Represents.first (h : Represents a rows tag header) : cell a 1 = header := by
  rw [h _ (by decide) (by unfold capacity; omega)]
  simp [contents, show 1 < 3*n+2 by omega]

private theorem Represents.entry (h : Represents a rows tag header)
    (v : Fin n) (k : ℕ) (hk : k < (rows v).length) :
    3*n+3 ≤ pointer rows v k ∧ cell a (pointer rows v k) = addr (rows v)[k] ∧
      cell a (pointer rows v k-1) = pointer rows v (k+1) := by
  have hm : (v,k) ∈ slots rows :=
    List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
  let i := (slots rows).idxOf (v,k)
  have hi : i < (slots rows).length := List.idxOf_lt_length_iff.mpr hm
  have he : (slots rows)[i]? = some (v,k) := List.getElem?_idxOf hm
  rw [pointer, if_pos hk]
  change 3*n+3 ≤ 3*n+3+2*i ∧ cell a (3*n+3+2*i) = _ ∧ cell a (3*n+3+2*i-1) = _
  refine ⟨by omega, ?_, ?_⟩
  · rw [h _ (by omega) (by unfold capacity; omega), contents, if_neg (by omega)]
    simp only [show 3*n+3+2*i - (3*n+2) = 2*i+1 by omega, show (2*i+1)/2 = i by omega,
      he, if_neg (show (2*i+1)%2 ≠ 0 by omega), List.getElem?_eq_getElem hk]
    rfl
  · rw [h _ (by omega) (by unfold capacity; omega), contents, if_neg (by omega)]
    simp only [show 3*n+3+2*i-1 - (3*n+2) = 2*i by omega, show 2*i/2 = i by omega,
      he, if_pos (show 2*i%2 = 0 by omega)]

theorem Represents.table (h : Represents a rows tag header) : Table a rows := by
  intro v
  rw [(h.record v).1]
  let rec suffix (k : ℕ) : Chain a (pointer rows v k) ((rows v).drop k) := by
    by_cases hk : k < (rows v).length
    · obtain ⟨lo, val, next⟩ := h.entry v k hk
      rw [List.drop_eq_getElem_cons hk]
      exact .cons lo val (next.symm ▸ suffix (k+1))
    · rw [List.drop_eq_nil_of_le (by omega), pointer, if_neg hk]
      exact .nil
  termination_by (rows v).length - k
  exact suffix 0

end Engine.Access.Linked
