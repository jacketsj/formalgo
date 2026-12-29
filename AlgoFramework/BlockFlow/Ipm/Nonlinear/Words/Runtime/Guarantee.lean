import BlockFlow.Ipm.Nonlinear.Words.Runtime.Funded
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualProvider

/-! # Assemble the providers for a numerical call

This is a source-level theorem for one scheduled saddle solve. The
block provider must return a finite response and its sparse corrections.
The residual provider supplies primal coordinates only. Both are charged
on the actual live state. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

open Engine.Independent Engine.Stochastic BlockFlow.Gen BlockFlow.Algo

def assemble (p q n : ℕ) (a : Layout) (x : Reset.Input) (fuel threshold : ℕ)
    (table : PriceTable) (block : BlockHandler) (primal : FinalCheck.Provider) : Program :=
  ⟨p,q,n,a,x,fuel,threshold,table,block,FinalCheck.withPrices table n primal⟩

theorem assemble_installed (t : Trial S D K) {a : Layout} {x : Reset.Input}
    (hs : 2^t.sampleBits ≤ n) (hp : 2^t.predictBits ≤ n)
    (hr : 2^t.priceResidualBits ≤ n)
    (ha : Config (t.grid n hs) n a) (hx : InitialData (t.grid n hs) n a x)
    {table : PriceTable} (ht : table.Rep t n)
    {block : BlockHandler} (hb : BlockReady (t.grid n hs) n a block)
    {primal : FinalCheck.Provider} (hc : FinalCheck.PrimalAccurate (t.grid n hs) n a primal) :
    Installed t (assemble S.p S.q n a x (Cap.limit K (2/t.k))
      (FinalCheck.threshold t n) table block primal) :=
  ⟨rfl,rfl,hs,hp,rfl,rfl,ht,ha,hx,hb,FinalCheck.withPrices_accurate_grid t hs hr ha ht hc⟩

variable {p : Program} {c : Charges} {B R : ℕ} {h : Installed t p}

theorem Funded.guarantee [NeZero D] (hc : Funded h c B R) (r : ℕ) :
    (∀ gs : List (Fin K → Draw D),
      (p.charged c gs).2 ≤ gs.length * h.attemptWork B R + 1 ∧
      ∀ y, (p.charged c gs).1 = some y → Passes S t.η (observe S p.grid y)) ∧
    Almost ((tapePMF (Law.uniform (Fin K → Draw D)) (2*r)).map
      (fun gs => (p.charged c gs).1)) (fun o => o ≠ none)
      (ENNReal.ofReal ((1/4 : ℝ)^r)) := by
  constructor
  · intro gs
    refine ⟨hc.total gs,?_⟩
    rw [Program.charged_eq]
    exact fun _ hy => h.sound gs hy
  · simp_rw [Program.charged_eq]
    exact h.almost r

end BlockFlow.Ipm.Nonlinear.Words.Runtime
