import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatchLoop

/-!
# Complete native sparse sampler column initialization

The actual outer controls point to the materialized cumulative
end, key and weight arrays and the assigned output reservations.
Initialize the offset and fixed scalar controls, then traverse
the columns once to produce the exact read-only ColumnsRep
consumed by the two-level native draw.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear.Cache BlockFlow.Rbcd SaddleSystem

/-- The six input controls point to the original actual arrays
and their public output reservations. -/
structure Inputs (r p : Nat) (a : Layout) (t : Memory) : Prop where
  count : t.read r=(p:ℝ)
  ends : t.read (r+1)=(a.ends:ℝ)
  keys : t.read (r+2)=(a.keys:ℝ)
  weights : t.read (r+3)=(a.weights:ℝ)
  table : t.read (r+4)=(a.table:ℝ)
  heaps : t.read (r+5)=(a.heaps:ℝ)

def init : Sampler.Lines :=
  [.literal 6 0, .literal 7 1, .literal 8 0, .literal 9 2]

def build (r : Nat) : Engine.NativeReal.Code := (emit init r).thenDo (code r)

-- Sketch: Four actual constant writes supply the initial zero
-- offset and fixed arithmetic controls. The input pointers and
-- column count are retained.
theorem initialized (r : Nat) {p q : Nat} (a : Layout) (cols : Fin p → ColumnTree ℝ q)
    (t : Memory) (h : Inputs r p a t) :
    ∃ u, (emit init r).Runs sem t u 4 ∧ Ready r a cols 0 u ∧
      PreservesOutside t u (registers r).contains := by
  let s : State := fun k => t.read (r+k.val)
  have hs : (registers r).Rep s t := fun _ => rfl
  have h₀ : s 0=(p:ℝ) := h.count
  have h₁ : s 1=(a.ends:ℝ) := h.ends
  have h₂ : s 2=(a.keys:ℝ) := h.keys
  have h₃ : s 3=(a.weights:ℝ) := h.weights
  have h₄ : s 4=(a.table:ℝ) := h.table
  have h₅ : s 5=(a.heaps:ℝ) := h.heaps
  obtain ⟨u,hu,hstate,hframe⟩ := emit_runs init s r t hs
  refine ⟨u,hu,?_,hframe⟩
  refine ⟨(hstate (0:Fin 16)).trans ?_,(hstate (1:Fin 16)).trans ?_,
      (hstate (2:Fin 16)).trans ?_,(hstate (3:Fin 16)).trans ?_,
      (hstate (4:Fin 16)).trans ?_,(hstate (5:Fin 16)).trans ?_,
      (hstate (6:Fin 16)).trans ?_,(hstate (7:Fin 16)).trans ?_,
      (hstate (8:Fin 16)).trans ?_,(hstate (9:Fin 16)).trans ?_⟩ <;>
    simp +decide [init,Descend.read_step,Step.target,Step.value,h₀,h₁,h₂,h₃,h₄,h₅,volume,span]

-- Sketch: Run the actual initialization and one sparse scan.
-- Each descriptor and heap was published once. The retained
-- source key storage supplies the final compact key maps,
-- so the complete result is exactly the selector's ColumnsRep.
theorem build_runs (r : Nat) {S : SaddleSystem} (a : Layout)
    (cols : Fin S.p → ColumnTree ℝ S.q) (hc : ∀ j, (cols j).Rep S j)
    (t : Memory) (h : Inputs r S.p a t) (hf : Fits r a cols) (hsrc : SourceRep a cols t) :
    ∃ u n, (build r).Runs sem t u n ∧ n  ≤  35*volume cols S.p+112*S.p+5 ∧
      Selection.ColumnsRep (colLayout a cols) cols (fun j => S.colTotal j) u ∧
      SourceRep a cols u ∧ PreservesOutside t u (writes r a cols) := by
  obtain ⟨v,hv,hready,hframe⟩ := initialized r a cols t h
  have hkeep := hframe.mono (Q:=writes r a cols) (by
    intro i hi
    left
    change r ≤ i ∧ i<r+16 at hi
    omega)
  obtain ⟨u,n,hu,hcost,hbuilt,hsource,hrest⟩ :=
    loop_runs r a cols hc 0 S.p v (by simp) hready hf (hsrc.frame hf hkeep)
      (fun l hl => (Nat.not_lt_zero l.val hl).elim)
  refine ⟨u,4+n,hv.thenDo hu,?_,?_,hsource,fun i hi => (hrest i hi).trans (hkeep i hi)⟩
  · have hz : volume cols 0=0 := prefix_zero (fun j => (cols j).len)
    omega
  · constructor
    · intro j
      exact (hbuilt j j.isLt).2
    · intro j
      exact (hbuilt j j.isLt).1
    · intro j k
      exact hsource.keys j k

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
