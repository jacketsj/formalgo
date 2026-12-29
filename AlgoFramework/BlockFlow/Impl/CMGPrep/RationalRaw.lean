import BlockFlow.Impl.CMGPrep.Raw
import BlockFlow.Impl.CMGPrep.RationalWeights

/-!
# Rational preparation of a matching decomposition

The clipped original flow uses one common scalar scale. Its incidence
scan and signed imbalance split preserve exact casting of each
represented source and sink amount.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Approx

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: A blocked edge yields related zeros. A retained edge
-- multiplies its related amount by the common related scale.
theorem rawEdge_rat {f : Fin (m+(n+(n+n))) → ℚ} {g : Fin (m+(n+(n+n))) → ℝ}
    (hf : IndexedRep ScalarRep f g) (blocked : Fin n → Bool)
    {a b z w : _} (h : ScalarRep a b) (hz : ScalarRep z w) (e : Fin m) :
    RatLink ScalarRep (rawEdge G f blocked a z e) (rawEdge G g blocked b w e) := by
  unfold rawEdge
  split
  · exact RatLink.pure hz
  · exact ratLink_mul h (hf _)

-- Sketch: Shared constants and scale give the related original
-- edge flow gather.
theorem rawFlowM_rat {φ ψ : _} (hφ : ScalarRep φ ψ)
    {f : Fin (m+(n+(n+n))) → ℚ} {g : Fin (m+(n+(n+n))) → ℝ}
    (hf : IndexedRep ScalarRep f g) (blocked : Fin n → Bool) :
    RatLink (IndexedRep ScalarRep) (rawFlowM G φ f blocked) (rawFlowM G ψ g blocked) := by
  unfold rawFlowM
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (ratLink_const 1).bind fun a b hab => ?_
  refine (ratLink_const 12).bind fun c d hcd => ?_
  refine (ratLink_mul hcd hφ).bind fun den den' hd => ?_
  exact (ratLink_div hab hd).bind fun sc sc' hsc => RatLink.gather scalarRep_default
    (fun e => rawEdge_rat G hf blocked hsc hz e)

-- Sketch: The exact sign comparison selects the same source/sink
-- branch, and a required sign reversal is related subtraction.
theorem imbalanceParts_rat {a b z w : _} (ha : ScalarRep a b) (hz : ScalarRep z w) :
    RatLink (ProductRep ScalarRep ScalarRep) (imbalanceParts z a) (imbalanceParts w b) := by
  unfold imbalanceParts
  refine (ratLink_le hz ha).bind_eq fun (test : Bool) => ?_
  cases test with
  | true => exact RatLink.pure ⟨hz, ha⟩
  | false => exact (ratLink_sub hz ha).bind fun x y hxy => RatLink.pure ⟨hxy, hz⟩

-- Sketch: The sparse signed incidence scan and the paired imbalance
-- gather give the same source and sink vectors under casting.
theorem supplyM_rat {f : Fin m → ℚ} {g : Fin m → ℝ} (hf : IndexedRep ScalarRep f g) :
    RatLink (ProductRep (IndexedRep ScalarRep) (IndexedRep ScalarRep)) (supplyM G f) (supplyM G g) := by
  unfold supplyM
  refine (inflowM_rat G hf).bind fun a b hab => ?_
  refine (ratLink_const 0).bind fun z w hz => ?_
  exact (RatLink.gather (rep := ProductRep ScalarRep ScalarRep) ⟨scalarRep_default, scalarRep_default⟩
    (fun v => imbalanceParts_rat (hab v) hz)).bind fun x y hxy =>
      RatLink.pure ⟨fun v => (hxy v).1, fun v => (hxy v).2⟩

/-- Related flow, source and sink arrays. -/
structure RawReply.RatRep (a : RawReply ℚ n m) (b : RawReply ℝ n m) : Prop where
  flow : IndexedRep ScalarRep a.flow b.flow
  source : IndexedRep ScalarRep a.source b.source
  sink : IndexedRep ScalarRep a.sink b.sink

-- Sketch: Compose the two successful scalar preparations.
theorem rawM_rat {φ ψ : _} (hφ : ScalarRep φ ψ)
    {f : Fin (m+(n+(n+n))) → ℚ} {g : Fin (m+(n+(n+n))) → ℝ}
    (hf : IndexedRep ScalarRep f g) (blocked : Fin n → Bool) :
    RatLink RawReply.RatRep (rawM G φ f blocked) (rawM G ψ g blocked) := by
  unfold rawM
  refine (rawFlowM_rat G hφ hf blocked).bind fun a b hab => ?_
  refine (supplyM_rat G hab).bind fun c d hcd => ?_
  cases c; cases d
  exact RatLink.pure ⟨hab, hcd.1, hcd.2⟩

end BlockFlow.Impl.CMGPrep
