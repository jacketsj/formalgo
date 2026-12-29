import Engine.Library.FlatRuns.Plan

/-! Compact the singleton-frequency entries of a sorted run table.
One cursor fills the prefix of a bounded temporary array, and
one final indexed copy emits precisely the selected keys. -/

namespace Engine.Library.FlatRuns
open Engine MachineKit.Control

/-- Select a key if it occurs exactly once. -/
def singleStep (s : Nat × List ℕ) (r : ℕ × ℕ) : Nat × List ℕ :=
  if r.2=1 then (s.1+1,s.2.set s.1 r.1) else s

def selected (xs : List (ℕ × ℕ)) : Nat × List ℕ :=
  xs.foldl singleStep (0,List.replicate xs.length 0)

def singles (xs : List (ℕ × ℕ)) : List ℕ :=
  (List.range (selected xs).1).map (Coordinates.read (selected xs).2)

/-- Initialize the temporary array, fill its prefix, then copy
exactly the selected slots to the final primitive array. -/
def singlePlan : Algorithm singles :=
  let alloc := (Algorithm.appendRowsNat (fun xs : List (ℕ × ℕ) => xs.length)
    (fun _ => 0)).map (fun z => (z.1,0,z.2))
  (alloc.thenDo (Algorithm.foldFrom singleStep)).thenDo
    (Algorithm.tabulateAction Prod.fst (fun z => Coordinates.read z.2))

/-- The selected cursor can never exceed the original run count. -/
-- Sketch: Every visited run adds at most one output slot.
theorem selected_size (xs : List (ℕ × ℕ)) : (selected xs).1≤xs.length := by
  have h (ys : List (ℕ × ℕ)) (s : ℕ × List ℕ) :
      (ys.foldl singleStep s).1 ≤ s.1+ys.length := by
    induction ys generalizing s with
    | nil => simp
    | cons r ys ih =>
      rw [List.foldl_cons]
      have hs : (singleStep s r).1 ≤ s.1+1 := by unfold singleStep; split <;> omega
      have hl := ih (singleStep s r)
      simp only [List.length_cons]
      omega
  simpa [selected] using h xs (0,List.replicate xs.length 0)

-- Sketch: One bounded array initialization and scatter, plus
-- one copy of at most the full input length.
theorem singlePlan_cost (xs : List (ℕ × ℕ)) : singlePlan.cost xs ≤ 5*xs.length+9 := by
  change (xs.length+1+1)+(xs.length+1+1)+
    ((selected xs).1+1+(2*(selected xs).1+3)+1) ≤ _
  have := selected_size xs
  omega

/-- The cursor and padded prefix contain exactly the singleton
run keys in their original sorted order. -/
-- Sketch: Use the same padded-prefix insertion law as the radix
-- scan, with a branch that skips non-singleton rows.
theorem selected_eq (xs : List (ℕ × ℕ)) :
    selected xs = Radix.padded xs.length ((xs.filter (fun r => r.2==1)).map Prod.fst) := by
  have h (ys : List (ℕ × ℕ)) (zs : List ℕ) (N : ℕ)
      (hfit : zs.length+ys.length≤N) :
      ys.foldl singleStep (Radix.padded N zs)=
        Radix.padded N (zs++(ys.filter (fun r => r.2==1)).map Prod.fst) := by
    induction ys generalizing zs with
    | nil => simp
    | cons r ys ih =>
      rw [List.foldl_cons]
      by_cases hr : r.2=1
      · have h' : singleStep (Radix.padded N zs) r=Radix.padded N (zs++[r.1]) := by
          unfold singleStep
          rw [if_pos hr]
          exact Radix.write_one (fun _ => true) N r.1 zs rfl (by simp at hfit; omega)
        rw [h',ih _ (by simp at hfit ⊢; omega)]
        simp [hr,List.append_assoc]
      · have h' : singleStep (Radix.padded N zs) r=Radix.padded N zs := by simp [singleStep,hr]
        rw [h',ih _ (by simp at hfit; omega)]
        simp [hr]
  exact (h xs [] xs.length (by simp)).trans (by simp)

/-- The actual compacted primitive output is the filtered key list. -/
-- Sketch: Read only the occupied prefix of the initialized table.
theorem singles_eq (xs : List (ℕ × ℕ)) :
    singles xs=(xs.filter (fun r => r.2==1)).map Prod.fst := by
  unfold singles
  rw [selected_eq]
  let ys := (xs.filter (fun r => r.2==1)).map Prod.fst
  change (List.range ys.length).map (Coordinates.read (Radix.padded xs.length ys).2)=ys
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map,List.getElem_range]
    change (Radix.padded xs.length ys).2.getD i 0=ys[i]
    rw [Compression.padded_read _ _ _ hi',List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi',Option.getD_some]

theorem singleSolves : singlePlan.kernel.Solves
    (fun x y => y=(x.filter (fun r => r.2==1)).map Prod.fst) (fun x => 5*x.length+9) :=
  (singlePlan.solves singles_eq).bound singlePlan_cost

build_word singleCompiled from singleSolves

end Engine.Library.FlatRuns
