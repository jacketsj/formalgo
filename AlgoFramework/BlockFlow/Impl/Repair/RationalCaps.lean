import BlockFlow.Impl.Repair.Capacities
import BlockFlow.Impl.CMGGame.RationalCaps
import BlockFlow.Impl.CMGPrep.RationalWeights

/-!
# Rational refinement of repair auxiliary capacities

The boundary scan uses identical selected edges. The three terminal
blocks use related public products and each represented boundary
and degree value, preserving the actual fair-provider input.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: The shared selected-edge scan returns related degrees,
-- then the survivor mask picks the same entry or zero.
theorem outerM_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (parent removed : Fin n → Bool) :
    RatLink (IndexedRep ScalarRep) (outerM G c parent removed) (outerM G d parent removed) := by
  unfold outerM
  refine (CMGPrep.degreeM_rat G hc (selected G parent removed)).bind fun a b h => ?_
  exact (ratLink_const 0).bind fun z w hz => RatLink.pure fun v =>
    related_ite _ (h v) hz

-- Sketch: The parent bit selects the related boundary-plus-loss
-- expression or the shared zero.
theorem sourceArm_rat {eps eps' z w a b c d : _}
    (hε : ScalarRep eps eps') (hz : ScalarRep z w) (ha : ScalarRep a b) (hc : ScalarRep c d)
    (parent : Bool) : RatLink ScalarRep (sourceArm eps z a c parent) (sourceArm eps' w b d parent) := by
  unfold sourceArm
  split
  · exact (ratLink_mul hε ha).bind fun u v huv => ratLink_add hc huv
  · exact RatLink.pure hz

-- Sketch: The outer-boundary table and shared scalar factors
-- are related, hence all three terminal gathers and assembly agree.
theorem repairCaps_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (parent removed : Fin n → Bool) {φ φ' ε ε' : _}
    (hφ : ScalarRep φ φ') (hε : ScalarRep ε ε') {a : Fin n → ℚ} {b : Fin n → ℝ}
    (hweight : IndexedRep ScalarRep a b) : RatLink (IndexedRep ScalarRep)
      (repairCaps G c parent removed φ ε a) (repairCaps G d parent removed φ' ε' b) := by
  unfold repairCaps
  refine (outerM_rat G hc parent removed).bind fun outer outer' ho => ?_
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (ratLink_const 2).bind fun t u ht => ?_
  refine (ratLink_const 12).bind fun k l hk => ?_
  refine (ratLink_mul hε hφ).bind fun eps eps' heps => ?_
  refine (ratLink_div heps ht).bind fun γ γ' hγ => ?_
  refine (ratLink_mul hk hφ).bind fun sc sc' hsc => ?_
  refine (RatLink.gather scalarRep_default (fun v => maskedMul_rat (parent v) hγ (hweight v) hz)).bind
    fun x x' hx => ?_
  refine (RatLink.gather scalarRep_default (fun v => sourceArm_rat heps hz (hweight v) (ho v)
    (parent v))).bind fun s s' hs => ?_
  exact (RatLink.gather scalarRep_default (fun v => maskedMul_rat (parent v && !removed v)
    hsc (hweight v) hz)).bind fun t t' ht => RatLink.pure (assemble_rat G hc parent hz hx hs ht)

end BlockFlow.Impl.Repair
