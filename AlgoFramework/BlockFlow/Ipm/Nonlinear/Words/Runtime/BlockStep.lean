import BlockFlow.Ipm.Nonlinear.Words.Runtime.Scatter
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Selector
import BlockFlow.Ipm.Nonlinear.Words.Sampler.Patch

/-! One arbitrary vector-block transaction in the stored trial. Its
finite target is a proof parameter; the machine writes only the actual
emitted member and column buffers. Heap weights are proof-only views of
the same sparse writes. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Rbcd SaddleSystem BlockFlow.Impl.Finite BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear.Cap.Stored Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- Semantic contract of a supplied block transaction. Both the old
state and target are interpreted at the actual common grid. In particular
zero-rounded columns may be written, provided the emitted mass and decoded
price agree with the target. -/
structure BlockValid (q : Precision t) (n : ℕ) (z : Mutable) (i : Fin S.q)
    (us : List Update.Entry) (out : Updates.BlockOutput) (target : FiniteState S) : Prop where
  primal_written : ∀ u ∈ us, ∀ c : Fin S.N, u.1=c.val → u.2=target.1 c
  price_written : ∀ u ∈ out.1, ∀ j : Fin S.p, u.1=j.val → u.2.1=target.2 j
  primal_off : ∀ c : Fin S.N, c.val ∉ us.map Prod.fst → (readState S z).1 c=target.1 c
  price_off : ∀ j : Fin S.p, j.val ∉ out.1.map Prod.fst → (readState S z).2 j=target.2 j
  response : (decoded n target).1 = t.approx (observe S n z).1 (observe S n z).2 i
  off_block : ∀ c, S.blk c ≠ i → (decoded n target).1 c = (observe S n z).1 c
  price_error : ∑ j, |(decoded n target).2 j - (S.blockStep
    (observe S n z).1 (observe S n z).2 i (t.approx (observe S n z).1 (observe S n z).2 i)).2 j| ≤ q.p
  cover : ∀ j, q.mag.system.mBlock i j ≠ 0 → ∃ u ∈ out.1, u.1=j.val
  keys : ∀ u ∈ out.1, u.1 < S.p
  block_mass : (out.2:ℝ)/(n:ℝ)^2 = 200*(q.mag.system.bCoef (decoded n target).1 i +
    ∑ c with q.mag.system.blk c=i, |q.mag.system.F 0 c|)
  column_mass : ∀ u ∈ out.1, ∀ j : Fin S.p, u.1=j.val →
    (u.2.2.2.1:ℝ)/(n:ℝ)^2 = q.mag.system.priceRate (decoded n target).1 (decoded n target).2 j ∧
    (u.2.2.2.2:ℝ)/(n:ℝ)^2 = 200*q.mag.system.aCoef (decoded n target).2 j*q.mag.system.colTotal j

-- Sketch: The actual scatter laws preserve the arrays and norm and
-- identify the decoded target. The absence of a column write implies that
-- its price is unchanged, including for zero-rounded entries. Apply the
-- generalized heap law to the actual emitted leaf batch and transport its
-- invariant through the exact observation equation.
theorem block_transaction {q : Precision t} {n : ℕ} {a : Layout} {z : Mutable}
    (hz : State q n a z) (i : Fin S.q) (us : List Update.Entry) (out : Updates.BlockOutput)
    (hvalid : ∃ target, BlockValid q n z i us out target) :
    let z' := Update.apply (a.shape S.p S.q,i.val,us,out,z)
    State q n a z' ∧
      (observe S n z').1 = t.approx (observe S n z).1 (observe S n z).2 i ∧
      (∑ j, |(observe S n z').2 j - (S.blockStep (observe S n z).1 (observe S n z).2 i
        (t.approx (observe S n z).1 (observe S n z).2 i)).2 j|) ≤ q.p := by
  intro z'
  obtain ⟨target,h⟩ := hvalid
  let x : Update.Input := (a.shape S.p S.q,i.val,us,out,z)
  have hread : readState S z'=target := apply_read x hz.toBuffers target h.primal_written
    h.price_written h.primal_off h.price_off
  have hobs : observe S n z'=decoded n target := by unfold observe; rw [hread]
  refine ⟨⟨apply_buffers x hz.toBuffers,?_⟩,?_,?_⟩
  · obtain ⟨w,ht⟩ := hz.top
    have hv (j : Fin S.p) (hn : ∀ u ∈ out.1,u.1≠j.val) :
        (decoded n target).2 j=(observe S n z).2 j := by
      have hno : j.val ∉ out.1.map Prod.fst := by
        intro hj
        obtain ⟨u,hu,he⟩ := List.mem_map.mp hj
        exact hn u hu he
      exact congrArg (value n) (h.price_off j hno).symm
    let ps := blockLeaves (a.shape S.p S.q) i.val out
    have htop := Sampler.block_heap_rep_written ht i out h.off_block hv h.cover h.keys h.block_mass h.column_mass
    have hheap : tree (a.shape S.p S.q) z' = Sampler.patchTop (tree (a.shape S.p S.q) z) ps := by
      unfold tree Sampler.patchTop
      change ((a.shape S.p S.q).2.2.1,(a.shape S.p S.q).2.2.2,(Update.apply x).2)=_
      rw [Update.heap]
    refine ⟨Sampler.patchedMasses w ps,?_⟩
    rw [hobs,hheap]
    exact htop
  · rw [hobs]
    exact h.response
  · rw [hobs]
    exact h.price_error

end BlockFlow.Ipm.Nonlinear.Words.Runtime
