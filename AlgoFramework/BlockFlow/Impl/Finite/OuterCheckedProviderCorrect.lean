import BlockFlow.Impl.Finite.OuterCheckedProviderData
import BlockFlow.Impl.Finite.OuterGuardedFamilyLaw
import BlockFlow.Impl.Finite.OuterGuardedFamilyWork
import BlockFlow.Impl.Finite.OuterGuardedFamilyWithin
import BlockFlow.Impl.Finite.OuterGraphWork
import BlockFlow.Impl.Finite.OuterGraphGuard

/-! Actual checked refinement provider. It reuses the installed
rounded hierarchy and exact numerical callbacks with the public
pre-execution guards. Both success probability and unconditional
pathwise work apply to the same adaptive method. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid.Storage
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep
open BlockFlow.Impl BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Sampling BlockFlow.Impl.Services
open scoped ENNReal

variable (P : Input)

set_option maxHeartbeats 2000000 in
/-- The conditional law holds on the same abstract live states as
the original provider. Every public guard passes at a good family. -/
-- Sketch: Apply the actual installed graph law to the represented
-- post-trim inputs, then apply the checked finite numerical law
-- at the resulting actual sparse rows.
theorem checkedProviderCore_correct (hcap : ∀ e, 0<P.cap e) (a g : ℕ) :
    FiniteProvider.Correct P hcap a g (P.checkedProviderCore a g) finiteRandomProvide (P.providerRisk a) := by
  intro F hF b hb S hS hW c q r hl hs ht
  let w := P.weightsPlan q S
  let G := P.graphInput b
  obtain ⟨hB,hn,hm,hlo,hhi⟩ := P.graphInput_envelope F hF hcap a g S b hb c q hs ht
  have hgraph := P.finiteGraphCall_correct G (Method.readVector w.value) b.ell a hB hn hm hlo hhi
  have hrep := P.graphInput_rep F hcap b hb q S
  let δ := ENNReal.ofReal ((1/4:ℝ)^((a+15)*b.ell))
  have hδ : P.providerRisk a =
      ENNReal.ofReal (1/((Online.bound b.ell:ℝ)+1)^(a+1)) + δ := by
    unfold providerRisk δ cutRisk
    rw [hb.bits]
    rfl
  rw [hδ]
  change Almost (((P.finiteGraphCall G (Method.readVector w.value) b.ell a >>= fun z =>
    let prep := w.work+z.work
    match z.value with
    | none => pure ⟨none,prep⟩
    | some f => do
      let out ← P.familyCheckedM b S a g c q f.rows finiteBit
      pure (out.prepend prep)).interpret finiteRandomProvide)) _ _
  rw [Method.interpret_bind]
  apply hgraph.bind
  intro z _ hz
  obtain ⟨cuts,rows,hz,hrow,hgood⟩ := hz
  rw [hz]
  have hcut : P.FamilySparse F hF hcap a S q cuts := by
    unfold FamilySparse
    change CutCoords.SparseGuarantee (splitGraph (P.reduced F hcap).G)
      (splitWeights (P.reduced F hcap) (q.primal S)) cuts _ _
    rw [←hrep.1,←hrep.2]
    unfold G w at hgood
    rw [hb.bits] at hgood
    exact hgood
  have hf := P.familyCheckedM_almost F hF hcap a g S b hb c q cuts rows hrow r hl hs ht hS hW hcut
    finiteBit finiteRandomProvide finiteBit_law
  rw [Method.interpret_bind]
  change Almost (((P.familyCheckedM b S a g c q rows finiteBit).interpret finiteRandomProvide).map
    (FiniteMeter.prepend (w.work+z.work))) _ _
  exact Almost.map _ hf

/-- A valid finite trimmed split point passes the graph envelope
guard and retains the conditional numerical provider law. -/
-- Sketch: The exact trim's input envelope makes the guard true.
-- Mapping the additional work field preserves successful points.
theorem checkedProvider_correct (hcap : ∀ e, 0<P.cap e) (a g : ℕ) :
    FiniteProvider.Correct P hcap a g (P.checkedProvider a g) finiteRandomProvide (P.providerRisk a) := by
  intro F hF b hb S hS hW c q r hl hs ht
  have hg := P.splitGuard_valid F hF hcap a g S b hb c q hs ht hS
  have hc := P.checkedProviderCore_correct hcap a g F hF b hb S hS hW c q r hl hs ht
  unfold checkedProvider
  dsimp only
  rw [if_pos hg,Method.interpret_bind]
  change Almost (((P.checkedProviderCore a g F b S c q).interpret finiteRandomProvide).map
    (FiniteMeter.prepend ⟨0,0,(splitGuardPlan q S b.ell).cost⟩)) _ _
  exact Almost.map _ hc

end BlockFlow.MaxFlow.Input
