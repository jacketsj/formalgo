import BlockFlow.Ipm.Nonlinear.Words.Runtime.Provider
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockCache
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Handlers

/-! # Install the stored price and vector-block handlers
The price branch is the verified finite-grid provider. A supplied
vector-block routine needs local equations for the emitted columns
and the finite target relation of its block transaction. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

abbrev BlockHandler := Mutable → ℕ → List Update.Entry × Updates.BlockOutput

def handlers (pt : PriceTable) (n : ℕ) (block : BlockHandler) : Handlers :=
  ⟨pt.update n,block⟩

/-- The local block provider certifies its actual emitted records.
The global signed-dot, block-weight and sampler invariants are then
preserved by the existing sparse transaction theorems. -/
def BlockReady (q : Precision t) (n : ℕ) (a : Layout) (block : BlockHandler) : Prop :=
  ∀ z, Retained q n a (CacheRep q n) z → Live S n a z → ∀ i : Fin S.q,
    let out := block z i.val
    ∃ target, BlockValid q n z i out.1 out.2 target ∧
      (∀ j : Fin S.p, S.mBlock i j≠0 → ∃ u∈out.2.1,u.1=j.val) ∧
      (∀ u∈out.2.1, ∀ j : Fin S.p, u.1=j.val →
        Dot.dotValue n u.2.2.1 =
          Dot.dotValue n (Storage.read z.1.2.1 j.val).2 +
            gridDelta S n (observe S n z).1 (decoded n target).1 i j ∧
        Dot.weightValue n u.2.2.1 =
          Dot.weightValue n (Storage.read z.1.2.1 j.val).2 +
            q.mag.system.mBlock i j*
              Cache.deltaB S (observe S n z).1 (decoded n target).1 i)

-- Sketch: apply the installed bounded-grid predictor on the price
-- branch and extract the supplied block transaction on the block
-- branch. CacheRep.price and block_of_delta preserve the common
-- retained-cache invariant under the actual respective scatters.
theorem handlers_correct (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits ≤ n) (hp : 2^t.predictBits ≤ n)
    {pt : PriceTable} (ht : pt.Rep t n)
    {a : Layout} (ha : Config (t.grid n hs) n a)
    {block : BlockHandler} (hb : BlockReady (t.grid n hs) n a block) :
    Correct (t.grid n hs) n a (CacheRep (t.grid n hs) n) (handlers pt n block) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz hl j
    exact PriceTable.update_live t hs hp ht ha hz hl j
  · intro z hz hl i
    obtain ⟨target,h,_,_⟩ := hb z hz hl i
    exact ⟨target,h⟩
  · intro z hz hl l
    induction l using Fin.addCases with
    | left j =>
      simpa only [Handlers.act,Fin.addCases_left,handlers] using
        PriceTable.update_cache (t.grid n hs) pt hz.1.toBuffers hz.2 (a.shape S.p S.q) j
    | right i =>
      obtain ⟨target,h,hcover,hd⟩ := hb z hz hl i
      simpa only [Handlers.act,Fin.addCases_right,handlers] using
        hz.2.block_of_delta hz.1.toBuffers (a.shape S.p S.q) i _ _ target h hcover hd

end BlockFlow.Ipm.Nonlinear.Words.Runtime
