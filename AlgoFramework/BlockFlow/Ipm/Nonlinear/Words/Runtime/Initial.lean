import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceCache
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Load
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Retry

/-! # Initial state of a capped trial

Both the weighted cache and the sampler are checked against the
same rounded system. Only the input weights need to be supplied. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

structure InitialData (q : Precision t) (n : ℕ) (a : Layout) (x : Reset.Input) : Prop where
  size : x.1 = S.N
  cols : x.2.1.length = S.p
  height : x.2.2.1 = a.h
  capacity : x.2.2.2.1 = a.N
  power : a.N = 2^a.h
  fit : S.p + S.q + S.p ≤ a.N
  leaves : x.2.2.2.2.length = S.p + S.q + S.p
  masses : ∀ l : Fin (S.p + S.q + S.p),
    ((Storage.read x.2.2.2.2 l.val : ℕ) : ℝ)/(n:ℝ)^2 = q.mag.system.leafWeight 0 0 l
  cache : ∀ j : Fin S.p, ((Storage.read x.2.1 j.val : ℕ) : ℝ)/(n:ℝ)^2 =
    ∑ i, q.mag.system.mBlock i j*q.mag.system.bCoef 0 i

variable {a : Layout} {q : Precision t} {x : Reset.Input}

theorem InitialData.reset (hx : InitialData q n a x) (hn : 0 < n) :
    Retained q n a (CacheRep q n) (Reset.reset x) ∧
      observe S n (Reset.reset x) = (0,0) := by
  have hz := Reset.observe_zero x n hx.size hx.cols
  refine ⟨⟨⟨Reset.buffers x hx.size hx.cols,?_⟩,
    Reset.cacheRep q n x hx.size hx.cols hx.cache⟩,hz⟩
  rw [hz]
  have he : tree (a.shape S.p S.q) (Reset.reset x) =
      (a.h,a.N,Engine.NaturalMassTree.load (a.h,a.N,x.2.2.2.2)) := by
    unfold tree Layout.shape
    rw [← hx.height,← hx.capacity]
    rfl
  rw [he]
  exact top_load hn hx.power hx.fit _ hx.leaves hx.masses

end BlockFlow.Ipm.Nonlinear.Words.Runtime
