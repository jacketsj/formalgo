import Engine.NaturalMassTreeUpdateModel
import Engine.NaturalMassTreeUpdatePlan
import Engine.PlanAllocation
import Engine.CallRange

/-! Charged initialization of a padded natural sum tree. Allocate the
zero heap once and insert each original weight by the checked point
update. Its cost is linear in padded storage plus one logarithmic
point update per input weight. -/

namespace Engine.NaturalMassTree

private theorem fold_change_length (p : List Nat) (t : List Nat) (old new cap : Nat) :
    (p.foldl (changeNode old new cap) t).length=t.length := by
  induction p generalizing t with
  | nil => rfl
  | cons a rest ih => simp [changeNode,ih]

theorem replace_length (x : ReplaceInput) : (replace x).length=x.2.2.1.length := by
  unfold replace
  rw [refresh_fold,fold_change_length]

private theorem read_zeros (N a : Nat) : read (List.replicate N 0) a=0 := by
  unfold read
  rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> rfl

theorem valid_zeros (N h a s : Nat) : Valid (List.replicate N 0) (fun _ => 0) h a s := by
  induction h generalizing a s with
  | zero => exact read_zeros N a
  | succ h ih => exact ⟨by simp [read_zeros],ih _ _,ih _ _⟩

/-- Height, padded leaf count, and the original unpadded weights. -/
abbrev LoadInput := Nat × Nat × List Nat

def loadStep (x : LoadInput) (t : List Nat) (j : Nat) : List Nat :=
  replace (x.1,x.2.1,t,j,read x.2.2 j)

def load (x : LoadInput) : List Nat :=
  (List.range x.2.2.length).foldl (loadStep x) (List.replicate (2*x.2.1) 0)

private theorem load_prefix_length (x : LoadInput) (k : Nat) :
    ((List.range k).foldl (loadStep x) (List.replicate (2*x.2.1) 0)).length=2*x.2.1 := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.range_succ,List.foldl_append,loadStep,replace_length] using ih

theorem load_length (x : LoadInput) : (load x).length=2*x.2.1 := load_prefix_length x _

/-- Loading all weights establishes the complete tree invariant. -/
theorem load_valid (x : LoadInput) (hN : x.2.1=2^x.1) (hfit : x.2.2.length ≤ x.2.1) :
    Valid (load x) (read x.2.2) x.1 1 0 := by
  let weights (k j : Nat) := if j<k then read x.2.2 j else 0
  have h (k : Nat) (hk : k ≤ x.2.2.length) :
      Valid ((List.range k).foldl (loadStep x) (List.replicate (2*x.2.1) 0))
        (weights k) x.1 1 0 := by
    induction k with
    | zero => simpa [weights] using valid_zeros (2*x.2.1) x.1 1 0
    | succ k ih =>
      let t := (List.range k).foldl (loadStep x) (List.replicate (2*x.2.1) 0)
      have ht : Valid t (weights k) x.1 1 0 := ih (by omega)
      have hnew := replace_valid (x.1,x.2.1,t,k,read x.2.2 k) (weights k) hN
        (by omega : k<x.2.1) (by simpa [t] using (load_prefix_length x k).ge) ht
      have he : Function.update (weights k) k (read x.2.2 k) = weights (k+1) := by
        funext j
        by_cases hj : j=k
        · subst j; simp [weights]
        · rw [Function.update_of_ne hj]
          unfold weights
          by_cases hlt : j<k
          · simp [hlt,show j<k+1 by omega]
          · simp [hlt,show ¬j<k+1 by omega]
      rw [he] at hnew
      simpa [List.range_succ,List.foldl_append,t,loadStep] using hnew
  have he : weights x.2.2.length = read x.2.2 := by
    funext j
    unfold weights
    by_cases hj : j<x.2.2.length
    · simp [hj]
    · rw [if_neg hj]
      unfold read
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      rfl
  have ht := h x.2.2.length le_rfl
  rw [he] at ht
  exact ht

/-- Compose the allocated zero heap with the certified point update. -/
def loadPlan : Algorithm load :=
  let alloc := Algorithm.appendRowsNat (fun x : LoadInput => 2*x.2.1) (fun _ => 0)
  let body := replacePlan.prepare (fun z : LoadInput × List Nat × Nat =>
    (z.1.1,z.1.2.1,z.2.1,z.2.2,read z.1.2.2 z.2.2))
  let loop := Algorithm.rangeCallsBounded (fun x : LoadInput => x.2.2.length) loadStep body
    (fun x _ => 2*(x.1+1)+7) (by
      intro z
      change 1+replacePlan.cost (z.1.1,z.1.2.1,z.2.1,z.2.2,read z.1.2.2 z.2.2) ≤ _
      have h := replacePlan_cost_le (z.1.1,z.1.2.1,z.2.1,z.2.2,read z.1.2.2 z.2.2)
      change replacePlan.cost (z.1.1,z.1.2.1,z.2.1,z.2.2,read z.1.2.2 z.2.2) ≤ 2*(z.1.1+1)+6 at h
      omega)
  (alloc.thenDo loop).map Prod.snd

def loadWork (x : LoadInput) : Nat := 2*x.2.1+5+x.2.2.length*(2*(x.1+1)+10)

theorem loadPlan_cost_le (x : LoadInput) : loadPlan.cost x ≤ loadWork x := by
  change 2*x.2.1+1+(((List.range x.2.2.length).map (fun _ => 2*(x.1+1)+7+3)).sum+3)+1 ≤ _
  rw [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id]
  unfold loadWork
  have he : 2*(x.1+1)+7+3=2*(x.1+1)+10 := by omega
  rw [he]
  omega

theorem loadSolves : loadPlan.kernel.Solves (fun x y => y=load x) loadWork :=
  loadPlan.correct.bound loadPlan_cost_le

build_word loadCompiled from loadSolves

end Engine.NaturalMassTree
