import Engine.Library.FlagFilter

/-! # Stable compaction from an indexed membership test

The input stays available for subsequent passes. Produce the
selected indices in increasing order using only linear storage.
-/

namespace Engine.Library.IndexFilter
open Engine

variable {A : Type} (size : A → Nat) (flag : A → Nat → Nat)

def selected (x : A) := (List.range (size x)).filter (fun i => decide (flag x i = 0))

private def table (x : A) : FlagFilter.Input :=
  (List.range (size x),(List.range (size x)).map (flag x))

theorem table_eq (x : A) : FlagFilter.output (table size flag x) = selected size flag x := by
  rw [FlagFilter.output_eq]
  unfold table selected
  simp only [List.length_range]
  have he : (List.range (size x)).filter
      (FlagFilter.keep (List.range (size x),(List.range (size x)).map (flag x))) =
      (List.range (size x)).filter (fun i => decide (flag x i = 0)) := by
    apply List.filter_congr
    intro i hi
    simp [FlagFilter.keep,Coordinates.read,List.mem_range.mp hi]
  rw [he]
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
  intro i hi
  have hl := List.mem_range.mp (List.mem_filter.mp hi).1
  simp [Coordinates.read,hl]

def fill : Algorithm (fun x : A => (x,table size flag x)) :=
  (((Algorithm.fillRows size (fun _ i => i)).thenDo
    (Algorithm.fillRows (fun z : A × List Nat => size z.1) (fun z => flag z.1))).map
    (fun z => (z.1.1,z.1.2,z.2))).congr (fun _ => by simp [table])

def plan : Algorithm (fun x => (x,selected size flag x)) :=
  ((fill size flag).thenDo (FlagFilter.plan.second A)).congr
    (fun _ => Prod.ext rfl (table_eq size flag _))

def work (x : A) := 12*size x+20

theorem plan_cost (x : A) : (plan size flag).cost x ≤ work size x := by
  have h := FlagFilter.plan_cost (table size flag x)
  change (size x+1+(2*size x+3)+(size x+1+(2*size x+3))+1) +
    FlagFilter.plan.cost (table size flag x) ≤ _
  simp only [FlagFilter.work,table,List.length_range] at h
  unfold work table
  omega

-- Sketch: Restrict the physical flag to valid indices and apply
-- the finite enumeration in its original order.
theorem selected_eq {n : Nat} (x : A) (p : Fin n → Bool)
    (hs : size x = n) (hf : ∀ i : Fin n, decide (flag x i.val = 0) = p i) :
    selected size flag x = ((List.finRange n).filter p).map Fin.val := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [selected,hs,← h,List.filter_map]
  exact congrArg (List.map Fin.val) (List.filter_congr (fun i _ => hf i))

end Engine.Library.IndexFilter
