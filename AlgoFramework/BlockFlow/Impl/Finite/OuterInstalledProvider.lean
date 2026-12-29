import BlockFlow.Impl.Finite.OuterProvider
import BlockFlow.Impl.Services.RationalGraphSplitMeasure
import Engine.Assembly

/-! The actual finite provider uses only independent sign tapes
for the rounded rational hierarchy and fair binary digits for
the numerical retry solver. Both graph work counts and the
numerical work are retained by the outer controller. -/

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.Impl BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Sampling BlockFlow.Impl.Services
open scoped ENNReal

/-- The remaining two external requests are sign tapes and one
binary digit, with their original finite reply types. -/
abbrev FiniteRandomRet := Both Level.SignRet (fun _ : Unit => Fin 2)

/-- The exact independent random service. -/
noncomputable def finiteRandomProvide : ∀ q, PMF (FiniteRandomRet q)
  | .inl q => Level.signProvide q
  | .inr _ => PMF.uniformOfFintype (Fin 2)

/-- Ask for one independent numerical tape digit. -/
def finiteBit : Method FiniteRandomRet (Fin 2) := Method.ask (R:=FiniteRandomRet) (Sum.inr ())

-- Sketch: The injected bit query uses exactly the fair-digit law.
theorem finiteBit_law : finiteBit.interpret finiteRandomProvide=PMF.uniformOfFintype (Fin 2) :=
  Method.interpret_ask (R:=FiniteRandomRet) (Sum.inr ()) finiteRandomProvide

variable (P : Input)

/-- Install the eager rounded rational hierarchy with both actual
work fields retained in the outer structural/arithmetic meter. -/
def finiteGraphCall : P.FiniteGraphCall FiniteRandomRet :=
  fun G w ell a => (fun z => (⟨z.1,⟨z.2.1,z.2.2,0⟩⟩ :
    FiniteMeter (Option (Family (P.n+P.redEdges))))) <$>
      (finiteGraphSplitMeasuredM G w ell a).left

/-- The actual installed callback's projected graph law follows
from the bounded finite hierarchy. -/
-- Sketch: Erasing the two graph counters recovers exactly the
-- existing finite graph. Left-injection preserves all sign laws.
theorem finiteGraphCall_correct : FiniteGraphCall.Correct P P.finiteGraphCall finiteRandomProvide := by
  intro G w ell a hB hn hm hc hcap
  let f : Option (Family (P.n+P.redEdges)) × ℕ × ℕ →
      FiniteMeter (Option (Family (P.n+P.redEdges))) := fun z => ⟨z.1,⟨z.2.1,z.2.2,0⟩⟩
  let m := finiteGraphSplitMeasuredM G w ell a
  have he : m.left.interpret finiteRandomProvide = m.interpret Level.signProvide := by
    unfold Method.left
    rw [Method.interpret_link]
    congr 1
    funext j
    exact Method.interpret_ask (.inl j) finiteRandomProvide
  have hf : (Prod.fst <$> m).interpret Level.signProvide =
      (finiteGraphM G w ell a).interpret Level.signProvide := by
    rw [finiteGraphSplitMeasuredM_value]
  have hg := finiteGraph_almost_of_fair G w ell a (Hierarchy.fairLink (Online.bound ell) (BlockFlow.Approx.Level.gameExponent (a+1))) hB hn hm hc hcap
  have hmap : (m.interpret Level.signProvide).map Prod.fst =
      (finiteGraphM G w ell a).interpret Level.signProvide := by
    rw [← hf]
    change (m.interpret Level.signProvide).map Prod.fst =
      ((m >>= fun z => pure z.1).interpret Level.signProvide)
    rw [Method.interpret_bind]
    rfl
  rw [←hmap] at hg
  change Almost ((m.left >>= fun z => pure (f z)).interpret finiteRandomProvide) _ _
  rw [Method.interpret_bind,he]
  change Almost ((m.interpret Level.signProvide).map f) _ _
  unfold Almost at hg
  rw [PMF.toOuterMeasure_map_apply] at hg
  apply Almost.map
  exact hg

/-- The fully instantiated finite numerical callback. No hierarchy
or numerical response service is supplied by the caller. -/
def installedProvider (a : ℕ) : P.FiniteProvider FiniteRandomRet :=
  P.providerM a P.finiteGraphCall finiteBit

/-- The actual finite provider enjoys the sum conditional risk. -/
-- Sketch: Compose the now instantiated graph law and unbiased bit law.
theorem installedProvider_correct (hcap : ∀ e, 0<P.cap e) (a g : ℕ) :
    FiniteProvider.Correct P hcap a g (P.installedProvider a) finiteRandomProvide (P.providerRisk a) :=
  P.providerM_correct hcap a g P.finiteGraphCall finiteBit _ P.finiteGraphCall_correct finiteBit_law

end BlockFlow.MaxFlow.Input
