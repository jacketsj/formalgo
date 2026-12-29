import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup.Controls

/-! # Assemble the packed trial from proof-independent controls

Materialize the same integer static tables, initial image and
local transaction handlers used by Setup.program. In particular
the builder does not construct a Trial or an invariant witness. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Gen BlockFlow.Gen.NaturalSampler
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Nonlinear.Raw
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Numbers

variable (u : Numbers) (S : SaddleSystem) (n : Nat)

noncomputable def priceTable : PriceTable :=
  (⌈2*(1+priceBound u.U)⌉₊,truncateReal n S.mu,List.ofFn (PriceTable.column S n))

noncomputable def layout : Layout :=
  ⟨height (S.p+S.q+S.p),paddedCount (S.p+S.q+S.p),
    ceilReal (n*n) (rate u.U (u.s*u.k)),height S.q,
    ceilReal n (cutoff u.U),(Sampler.ColumnMasses.canonicalGrid S n).tables⟩

noncomputable def initial : Reset.Input :=
  Seed.image S n (u.layout S n) (u.priceTable S n)
    (Sampler.ColumnMasses.canonicalGrid S n) (Setup.members S) (Setup.offset S n)

noncomputable def threshold : Nat := ⌊(n:ℝ)*(u.η-u.halfTolerance)⌋₊

noncomputable def program (slot : LocalBlock.Slots S) (f : LocalBlock.Oracle)
    (g : FinalCheck.Provider) : Program :=
  assemble S.p S.q n (u.layout S n) (u.initial S n) (Cap.limit u.K (2/u.k))
    (u.threshold n) (u.priceTable S n)
    (LocalBlock.handler (u.priceTable S n) n (LocalBlock.rows S n slot) f)
    (FinalCheck.fromF (PrimalTable.canonical S n) n (truncateReal n S.mu) g)

-- Sketch: all setup arrays are constructed by the same original
-- table functions on exactly the same numerical fields.
theorem program_eq {D K : Nat} (t : Trial S D K) (slot : LocalBlock.Slots S)
    (f : LocalBlock.Oracle) (g : FinalCheck.Provider) :
    (ofTrial t).program S n slot f g =
      Setup.program t n (PrimalTable.canonical S n)
        (LocalBlock.handler (PriceTable.ofGrid t n) n (LocalBlock.rows S n slot) f) g := rfl

end Numbers

variable {I : BlockInstance} (d : Problem I) (a : Nat)
  {s : IpmState I} (h : Ready d s) (cs : Cuts I)

/-- The raw builder accepts the application-specific local answer
and F-evaluation providers at its common grid. All other program
construction uses the existing generic packed trial. -/
noncomputable def program (slot : LocalBlock.Slots (saddle d a h cs))
    (f : LocalBlock.Oracle) (g : FinalCheck.Provider) : Program :=
  (numbers d a h cs).program (saddle d a h cs) (denominator d a h cs) slot f g

-- Sketch: for a genuine driver call the numerical settings and
-- denominator coincide with Mount, irrespective of the selected
-- response and its correctness proof.
theorem program_good {d a} (c : Work.ActiveJob d a) (hk : BlockWidth I (width I))
    (resp : Response c.toCall.saddle) (slot : LocalBlock.Slots c.toCall.saddle)
    (f : LocalBlock.Oracle) (g : FinalCheck.Provider)
    (hr : GroupedImplementation c.toCall (width I) (BlockFlow.Ipm.Nonlinear.Cache.Live.storedTolerance c.toCall (width I)) resp) :
    program d a (ready d c.active) c.cuts slot f g=(CallSetup.mount c.toCall hk resp slot f g hr).program := rfl

end BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
