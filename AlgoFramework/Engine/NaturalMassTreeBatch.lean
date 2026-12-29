import Engine.NaturalMassTreeLoad
import Engine.CallRange

/-! Sparse leaf replacement requests share the same mutable heap.
The point-update correctness composes over any ordered batch, even
if the same leaf appears repeatedly. -/

namespace Engine.NaturalMassTree

abbrev Patch := Nat × Nat
abbrev BatchInput := List Patch × Nat × Nat × List Nat

def patchStep (h N : Nat) (t : List Nat) (p : Patch) : List Nat := replace (h,N,t,p.1,p.2)

def patchWeights (w : Nat → Nat) (p : List Patch) : Nat → Nat :=
  p.foldl (fun w z => Function.update w z.1 z.2) w

def batch (x : BatchInput) : List Nat := x.1.foldl (patchStep x.2.1 x.2.2.1) x.2.2.2

/-- Exact invariant after a sequence of sparse point writes. -/
theorem batch_valid (x : BatchInput) (w : Nat → Nat) (hN : x.2.2.1=2^x.2.1)
    (hsize : 2*x.2.2.1  ≤  x.2.2.2.length) (hv : Valid x.2.2.2 w x.2.1 1 0)
    (hfit : ∀ p∈x.1, p.1<x.2.2.1) :
    Valid (batch x) (patchWeights w x.1) x.2.1 1 0 := by
  obtain ⟨ps,h,N,t⟩ := x
  change N=2^h at hN
  change 2*N ≤ t.length at hsize
  change Valid t w h 1 0 at hv
  change ∀ p∈ps, p.1<N at hfit
  unfold batch patchWeights
  dsimp only
  induction ps generalizing t w with
  | nil => exact hv
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hh : p.1<N := hfit p (by simp)
    have hs : 2*N ≤ (replace (h,N,t,p.1,p.2)).length := by rw [replace_length]; exact hsize
    have he := replace_valid (h,N,t,p.1,p.2) w hN hh hsize hv
    exact ih _ _ hs he (fun z hz => hfit z (by simp [hz]))

private theorem fold_lookup (x : BatchInput) :
    (List.range x.1.length).foldl (fun t i => patchStep x.2.1 x.2.2.1 t (x.1.getD i (0,0))) x.2.2.2=
      batch x := by
  have h : (List.range x.1.length).map (fun i => x.1.getD i (0,0))=x.1 := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  unfold batch
  calc
    _ = ((List.range x.1.length).map (fun i => x.1.getD i (0,0))).foldl
        (patchStep x.2.1 x.2.2.1) x.2.2.2 := by rw [List.foldl_map]
    _ = _ := by rw [h]


abbrev BatchParams := List Patch × Nat × Nat

def batchPlan : Algorithm batch :=
  let move (x : BatchParams) (t : List Nat) (i : Nat) := patchStep x.2.1 x.2.2 t (x.1.getD i (0,0))
  let body := replacePlan.prepare (fun z : BatchParams × List Nat × Nat =>
    (z.1.2.1,z.1.2.2,z.2.1,(z.1.1.getD z.2.2 (0,0)).1,(z.1.1.getD z.2.2 (0,0)).2))
  let loop := Algorithm.rangeCallsBounded (fun x : BatchParams => x.1.length) move body
    (fun x _ => 2*(x.2.1+1)+7) (by
      intro z
      let arg : ReplaceInput := (z.1.2.1,z.1.2.2,z.2.1,
        (z.1.1.getD z.2.2 (0,0)).1,(z.1.1.getD z.2.2 (0,0)).2)
      change 1+replacePlan.cost arg ≤ _
      have h := replacePlan_cost_le arg
      change replacePlan.cost arg ≤ 2*(z.1.2.1+1)+6 at h
      omega)
  ((loop.prepare (fun x : BatchInput => ((x.1,x.2.1,x.2.2.1),x.2.2.2))).map Prod.snd).congr fold_lookup

def batchWork (x : BatchInput) : Nat := x.1.length*(2*(x.2.1+1)+10)+5

theorem batchPlan_cost_le (x : BatchInput) : batchPlan.cost x ≤ batchWork x := by
  change 1+(((List.range x.1.length).map (fun _ => 2*(x.2.1+1)+7+3)).sum+3)+1 ≤ _
  rw [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id]
  unfold batchWork
  have he : 2*(x.2.1+1)+7+3=2*(x.2.1+1)+10 := by omega
  rw [he]
  omega

theorem batchSolves : batchPlan.kernel.Solves (fun x y => y=batch x) batchWork :=
  batchPlan.correct.bound batchPlan_cost_le

build_word batchCompiled from batchSolves

end Engine.NaturalMassTree
