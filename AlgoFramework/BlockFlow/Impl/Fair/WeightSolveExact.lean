import BlockFlow.Impl.Fair.WeightDivision

/-!
# Exact cut or averaged directed flow from initialized state

The only inputs are the problem data and the number of rounds. The
initial weights, empty cut and zero edge totals are constructed by
the program and the final divisor is the retained initial count.
-/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m L d l v r B : ℕ} (j : Job n m L)

def sourceSolve (k : ℕ) :=
  solveWeightsM j.graph j.rows j.transpose j.box j.demand 0 1 j.rate j.inv k

def decode (y : Sum (Vector Bool n) (Fin m → ℚ)) (s : Output) : Prop :=
  match y with
  | .inl S => s.1.1 ≠ 0 ∧ s.1.2 = SweepWords.marks S
  | .inr f => s.1.1 = 0 ∧ s.2 = List.ofFn (encode ∘ f)

theorem start (k : ℕ) :
    (init (k,layout j)).1 = pack j (fun _ => (1,1)) 0 k (0,[]) := by
  have hm : (layout j).1.1.1.length = m := List.length_ofFn
  have hl : rowCount (layout j) = L := rfl
  simp only [init,pack,hm,hl,table,Function.comp_def,Pi.zero_apply,List.ofFn_const]
  rfl

variable {j} (h : Valid j d l v r B)
include h

theorem actions_valid (k : ℕ) (hb : 1 + k * growth j d l v ≤ B)
    {xs : List (Fin m → ℚ)}
    (he : evalRat (source j k (fun _ => (1,1))) = some (.inr xs)) :
    ∀ f ∈ xs, Trace.Cells j.D j.w f := by
  have hw : Trace.weightBits d l j.w v r 1 k ≤ j.W := by
    have hu := h.potential
    unfold growth at hb
    unfold Trace.weightBits Trace.responseBits
    unfold Trace.responseBits at hu
    refine le_trans ?_ hu
    gcongr
  have hz : ∀ _ : Fin L, Trace.Pair 1 (1,1) := fun _ => ⟨RatWidth.one,RatWidth.one⟩
  have ht := Trace.actions j.graph j.rows j.transpose h.box h.demand h.inverse h.grid
    h.vertices h.edges h.backward h.rate h.forward k (z := fun _ => (1,1)) hz hw
  exact (ht.post _ he xs rfl).2

-- Sketch: Identify the actual count and zero accumulator before
-- invoking the loop. On success divide precisely the sum it returned.
theorem exact_result (k : ℕ) (hk : k ≤ 2 ^ l) (hb : 1 + k * growth j d l v ≤ B) :
    ∃ y, evalRat (sourceSolve j k) = some y ∧ decode y (result (k,layout j)) := by
  have hz : ∀ _ : Fin L, Trace.Pair 1 (1,1) := fun _ => ⟨RatWidth.one,RatWidth.one⟩
  have hm : Running j 0 0 := fun _ => GridBound.zero _ _
  obtain ⟨y,he,hy⟩ := h.run_exact k (z := fun _ => (1,1)) hz hb hm (by simpa) []
  let s := WeightLoop.output (init (k,layout j)).1
  have ho : Outcome 0 k y s := by
    unfold s
    rw [start]
    exact hy
  have hs : s.1.2.1 = layout j := run_static k (init (k,layout j)).1
  have hr : result (k,layout j) = finish (s,k) := rfl
  rw [hr,sourceSolve,solveWeightsM,evalRat_bind]
  unfold source at he
  rw [he,Option.bind_some]
  cases y with
  | inl S => exact ⟨.inl S,rfl,ho⟩
  | inr xs =>
    obtain ⟨hflag,hlen,ht⟩ := ho
    rw [zero_add] at ht
    have hf := actions_valid h k hb he
    have hp := finish_mean h hf (hlen.trans_le hk) s hs ht
    rw [hlen] at hp
    refine ⟨.inr (mean xs),?_,hflag,hp⟩
    simp only [evalRat_bind,mean_eval,Option.bind_some]
    rfl

end BlockFlow.Impl.Fair.WeightLoop.Solve
