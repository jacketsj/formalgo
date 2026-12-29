import BlockFlow.Impl.Hierarchy.RationalBuilder
import BlockFlow.Impl.Level.RationalPublicLevel

/-!
# Rational hierarchy coupling from the D26 linkage

The only remaining external scalar linkage is the actual fair service
on each compact auxiliary graph. Given that service's cast theorem,
the public rounded levels return exactly the same labels under the
same sign tapes. Every rebuilt refinement family and the final row
layout are then identical.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.IncidentPack
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.CMGGame BlockFlow.Impl.Fair

variable {n m : ℕ} {G : Digraph n m}

/-- Public D26 rational service linkage. -/
def FairLink (B r : ℕ) : Prop := ∀ {k l u : ℕ}
    (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (rows : RowData (k + 3) (l + (k + (k + k))) u)
    {a b : ℚ} {a' b' : ℝ}, ScalarRep a a' → ScalarRep b b' →
    FairCall.RatRep (hierarchyFairCall x rows B r a b) (hierarchyFairCall x rows B r a' b')

-- Sketch: The prefix input uses the same row and incidence tables.
-- Its capacity cast is the real input supplied at the next level.
-- Compose the linked public level with the identical push operation.
theorem roundedAdvanceM_rat (inc : Incidence G) (c : Fin m → ℚ) (B r : ℕ) (hf : FairLink B r)
    (s : PrefixData n) : Level.LevelLink Eq
      (roundedAdvanceM (fun D z => pure (gridFloorRat D z)) inc c B r s)
      (roundedAdvanceM (fun D z => pure (gridFloorReal D z)) inc (fun e => (c e : ℝ)) B r s) := by
  unfold roundedAdvanceM
  let d := (refinementDataPlan s).value
  have hh : (d.input inc c).toReal = d.input inc (fun e => (c e : ℝ)) := rfl
  have h := Level.roundedPublicLevel_rat (fun D z => pure (gridFloorRat D z))
    (fun D z => pure (gridFloorReal D z)) (fun D _ _ h => RatLink.pure (gridFloor_cast D h))
    (d.input inc c) B r (fun h => Level.hierarchyProviders_rat B r h.eps h.roundQ h.repairQ hf)
  rw [hh] at h
  exact h.bind_eq fun _ => Level.LevelLink.pure rfl

-- Sketch: Every equal returned prefix may continue the same linked
-- level computation on the next slot.
theorem roundedHierarchyRunM_rat (inc : Incidence G) (c : Fin m → ℚ) (B r : ℕ) (hf : FairLink B r)
    (k : ℕ) (s : PrefixData n) : Level.LevelLink Eq
      (roundedHierarchyRunM (fun D z => pure (gridFloorRat D z)) inc c B r k s)
      (roundedHierarchyRunM (fun D z => pure (gridFloorReal D z)) inc (fun e => (c e : ℝ)) B r k s) := by
  induction k generalizing s with
  | zero => exact Level.LevelLink.pure rfl
  | succ k ih =>
    unfold roundedHierarchyRunM
    exact (roundedAdvanceM_rat inc c B r hf s).bind_eq ih

-- Sketch: The shared incidence index, schedule and initial singleton
-- prefix yield equal final prefixes. Enumerating their actual row
-- layout therefore yields the identical family.
theorem roundedBuilderRat_link_of_fair (G : Digraph n m) (c : Fin m → ℚ) (B a : ℕ)
    (hf : FairLink B (gameExponent a)) : Level.LevelLink Eq
      (roundedBuilderRat G c B a) (roundedBuilderReal G (fun e => (c e : ℝ)) B a) := by
  unfold roundedBuilderRat roundedBuilderReal roundedBuilderM roundedPrefixM
  exact (roundedHierarchyRunM_rat (Incidence.make G) c B (gameExponent a) hf
    (hierarchyStepsPlan n m B).value (PrefixData.start n)).bind_eq fun _ => Level.LevelLink.pure rfl

-- Sketch: Apply the real builder guarantee after the actual
-- signed-query-method coupling, preserving the sparse family.
theorem finiteBuilder_almost_of_fair (G : Digraph n m) (c : Fin m → ℚ) (B a : ℕ)
    (hf : FairLink B (gameExponent a)) (hB : 1 ≤ B) (hn : n ≤ B) (hm : m ≤ B)
    (hc : ∀ e, 1 ≤ c e) (hcap : ∀ e, c e ≤ (B : ℚ) + 1) :
    Almost ((finiteBuilder G c B a).interpret Level.signProvide)
      (fun x => ∃ y, x = some y ∧ BlockFlow.Impl.Services.Constructed G (fun e => (c e : ℝ)) B a y)
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) :=
  finiteBuilder_almost_of_link G c B a (roundedBuilderRat_link_of_fair G c B a hf) hB hn hm hc hcap

end BlockFlow.Impl.Hierarchy
