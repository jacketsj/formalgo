import BlockFlow.Impl.BuildWords.PayloadProjection
import Engine.WordMetricRows
import MachineKit.QuoteInvariantProgram

/-! The final projection reads only stored words at bounded
indices. Each output word is written by one physical indexed fill. -/

namespace BlockFlow.Impl.BuildWords.PayloadProjection
open Engine Engine.RationalWords Engine.Library MachineKit.Control Formalgo.Lib.IR

instance : Growth work := by
  refine ⟨⟨70,1,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2≤T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hp := (WordMetric.prod_iff _ _ _).mp hx.1
  have hs := (WordMetric.prod_iff _ _ _).mp hp.1
  have ht := (WordMetric.prod_iff _ _ _).mp hs.1
  have hq : q x≤T := ((WordMetric.nat_iff _ _).mp ht.1).trans (by unfold T; omega)
  have hu := (WordMetric.prod_iff _ _ _).mp ht.2
  have hP : p x≤T := ((WordMetric.nat_iff _ _).mp hu.1).trans (by unfold T; omega)
  have hv := (WordMetric.prod_iff _ _ _).mp hu.2
  have hn : (store x).1.2.2.2.length≤T := ((WordMetric.list_iff _ _).mp hv.2).1.trans (by unfold T; omega)
  have hz := (WordMetric.prod_iff _ _ _).mp hs.2
  have hr := (WordMetric.prod_iff _ _ _).mp hz.1
  have hc := (WordMetric.prod_iff _ _ _).mp hz.2
  have hR : rowCells x≤T := ((WordMetric.list_iff _ _).mp hr.2).1.trans (by unfold T; omega)
  have hC : colCells x≤T := ((WordMetric.list_iff _ _).mp hc.2).1.trans (by unfold T; omega)
  have ha := (WordMetric.prod_iff _ _ _).mp hx.2
  have hb := (WordMetric.prod_iff _ _ _).mp ha.2
  have hcols : x.2.1.length≤T := ((WordMetric.list_iff _ _).mp ha.1).1.trans (by unfold T; omega)
  have hcoef : x.2.2.1.length≤T := ((WordMetric.list_iff _ _).mp hb.1).1.trans (by unfold T; omega)
  unfold work flagCount
  simp only [pow_one]
  change _ ≤ 70*T
  omega

-- The solver input and all projected arrays use deeply nested tuple layouts.
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Compile the final seven fixed-size projections and the flag pass.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.PayloadProjection
