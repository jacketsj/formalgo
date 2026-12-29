import Engine.RationalGridFloorWord
import Engine.MapCallsBound
import MachineKit.QuoteProgram

/-! # Shared-grid floor over a normalized projection table

Each canonical rational coordinate is rounded once toward negative
infinity on the common projection grid. The list traversal retains
the grid as a single scalar and has one quotient and reduction
phase per coordinate.
-/

namespace Engine.RationalWords.FloorBatch

open Formalgo.Lib.IR

abbrev Input := List Words × Nat

def values (x : Input) : List Words := x.1.map (fun a => gridFloor (x.2,a))

def plan : Algorithm values := Algorithm.mapCaptured
  (fun D a => gridFloor (D,a)) gridFloorPlan

-- Sketch: The source rational words are canonical, so applying
-- signed grid floor to every stored coordinate gives exactly the
-- encoded pointwise floor.
theorem values_encode (D : Nat) (xs : List ℚ) :
    values (xs.map encode,D) = xs.map (fun a => encode (((⌊a*(D:ℚ)⌋ : ℤ):ℚ)/D)) := by
  simp [values,List.map_map,Function.comp_def,gridFloor_encode]

def work (x : Input) : Nat := x.1.length*(48*((inputMetric x).log2+1)+115)+2

-- Sketch: A raw signed magnitude has at most one more bit than
-- the largest source field. Use the single-item floor cost and
-- sum one fixed allowance per coordinate.
theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  let b := (inputMetric x).log2+1
  have hfit := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hm : inputMetric x ≤ 2^b := Nat.lt_log2_self.le
  have hD := ((WordMetric.nat_iff _ _).mp hfit.2).trans hm
  have hlog : x.2.log2 ≤ b := by
    have h := Nat.log_mono_right (b := 2) hD
    simpa only [← Nat.log2_eq_log_two,Nat.log2_two_pow] using h
  have hitem (a : Words) (ha : a ∈ x.1) : gridFloorPlan.cost (x.2,a) ≤ 48*b+112 := by
    have h := ((WordMetric.list_iff _ _).mp hfit.1).2 a ha
    obtain ⟨hp,hd⟩ := (WordMetric.prod_iff _ _ _).mp h
    obtain ⟨h₁,h₂⟩ := (WordMetric.prod_iff _ _ _).mp hp
    have ha₁ := ((WordMetric.nat_iff _ _).mp h₁).trans hm
    have ha₂ := ((WordMetric.nat_iff _ _).mp h₂).trans hm
    have had := ((WordMetric.nat_iff _ _).mp hd).trans hm
    have hf : SignedRatio.Fits a (b+1) := by
      refine ⟨?_,had.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
      rw [pow_succ]
      change a.1.1+a.1.2 ≤ 2^b*2
      change a.1.1 ≤ 2^b at ha₁
      change a.1.2 ≤ 2^b at ha₂
      omega
    have hb := bits_le hf
    have hcost := gridFloorPlan_cost (x.2,a)
    unfold gridFloorWork at hcost
    dsimp only at hcost
    omega
  have h := Algorithm.mapCaptured_cost_le (op := fun D a => gridFloor (D,a)) gridFloorPlan x (48*b+112) hitem
  simpa [plan,work,b,Nat.add_assoc] using h

theorem solves : plan.kernel.Solves (fun x y => y = values x) work :=
  plan.correct.bound cost_le

open MachineKit.Control
instance : Growth work := by unfold work; infer_instance

attribute [charge_atom] work

set_option maxHeartbeats 2000000 in
-- The quotient and reduction loops are nested in the list traversal.
build_word compiled from solves

end Engine.RationalWords.FloorBatch
