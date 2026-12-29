import BlockFlow.Impl.Finite.TrialRep

namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

structure Buffers (S : SaddleSystem) (z : Mutable) : Prop where
  primals : z.1.1.length = S.N
  columns : z.1.2.1.length = S.p
  norm : NormValid z.1

noncomputable def observe (S : SaddleSystem) (n : ℕ) (z : Mutable) :=
  decoded n (readState S z)

-- Sketch: materialize both tables by Coordinates.ext and use absNumerator_value.
theorem Buffers.norm_value (hz : Buffers S z) (n : ℕ) :
    (z.1.2.2 : ℝ)/(n : ℝ) =
      (∑ c, |(observe S n z).1 c|) + ∑ j, |(observe S n z).2 j| := by
  have hp : z.1.1 = List.ofFn (readState S z).1 := by
    apply Engine.Coordinates.ext hz.primals List.length_ofFn
    funext c
    change read z.1.1 c.val = Engine.Coordinates.vector S.N (List.ofFn (readState S z).1) c
    exact (congrFun (Engine.Coordinates.vector_materialize (readState S z).1) c).symm
  have hc : z.1.2.1 = List.ofFn (fun j : Fin S.p => read z.1.2.1 j.val) := by
    apply Engine.Coordinates.ext hz.columns List.length_ofFn
    funext j
    change read z.1.2.1 j.val = Engine.Coordinates.vector S.p
      (List.ofFn (fun l : Fin S.p => read z.1.2.1 l.val)) j
    exact (congrFun (Engine.Coordinates.vector_materialize (fun l : Fin S.p => read z.1.2.1 l.val)) j).symm
  have h := hz.norm
  unfold NormValid normSum at h
  rw [h,hp,hc]
  simp only [List.map_ofFn,List.sum_ofFn,Nat.cast_add,Nat.cast_sum,add_div,
    Finset.sum_div,Function.comp_apply,absNumerator_value,observe,decoded,readState]

-- Sketch: clear the positive denominator after Nat.ceil_le.
theorem Buffers.stopped (hz : Buffers S z) (hn : 0 < n) (U : ℝ) :
    ceilReal n (cutoff U) ≤ z.1.2.2 ↔
      cutoff U ≤ (∑ c, |(observe S n z).1 c|) + ∑ j, |(observe S n z).2 j| := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [← hz.norm_value n,ceilReal,Nat.ceil_le,le_div_iff₀ hnR,mul_comm]

end BlockFlow.Ipm.Nonlinear.Words.Runtime
