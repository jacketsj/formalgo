import BlockFlow.Impl.CMGSelector.RationalScan

/-!
# Rational RST cut selection

Related means and energies give the same orientation and thresholds.
The actual near/far or sign branch reads the same ordered active
vertices, returning exactly the same cut lists.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec

variable {n : ℕ} {d p : Fin n → ℚ} {e q : Fin n → ℝ}

-- Sketch: Related threshold arithmetic and the near-list fold
-- give identical branch choices. Fold the selected related scan.
theorem thresholdPhase_rat (hd : IndexedRep ScalarRep d e) (hp : IndexedRep ScalarRep p q)
    (active : List (Fin n)) {S S' Q Q' neg neg' μ μ' z z' two two' nine nine' nq nq' : _}
    (hS : ScalarRep S S') (hQ : ScalarRep Q Q') (hn : ScalarRep neg neg')
    (hμ : ScalarRep μ μ') (hz : ScalarRep z z') (ht : ScalarRep two two')
    (h9 : ScalarRep nine nine') (hnq : ScalarRep nq nq') :
    RatLink Eq (thresholdPhase d p active S Q neg μ z two nine nq)
      (thresholdPhase e q active S' Q' neg' μ' z' two' nine' nq') := by
  unfold thresholdPhase
  refine (ratLink_div hQ ht).bind fun halfQ halfQ' hh => ?_
  refine (ratLink_le hh hn).bind_eq fun (negEnough : Bool) => ?_
  refine (ratLink_mul h9 hS).bind fun den den' hden => ?_
  refine (ratLink_div hQ hden).bind fun rad rad' hrad => ?_
  have hseed : NearRep (n := n) (z, []) (z', []) := ⟨hz, rfl⟩
  refine (RatLink.foldlM_same (fun _ _ v h => nearStep_rat hd hp hμ hz hrad (!negEnough) h v)
    hseed active).bind fun a b hab => ?_
  rcases a with ⟨mass, near⟩
  rcases b with ⟨mass', near'⟩
  obtain ⟨hmass, hnear⟩ := hab
  change near = near' at hnear
  subst near'
  refine (ratLink_div hS ht).bind fun halfS halfS' hhs => ?_
  refine (ratLink_le hhs hmass).bind_eq fun (hasHalf : Bool) => ?_
  cases hasHalf with
  | true =>
    refine (ratLink_mul hnq hrad).bind fun threshold threshold' hth => ?_
    refine (RatLink.foldlM_same (rep := Eq) (fun a b v h => h ▸ farStep_rat hp hμ hz hth (!negEnough) a v)
      (rfl : ([] : List (Fin n)) = []) active).bind_eq fun far => ?_
    exact RatLink.pure rfl
  | false =>
    exact RatLink.foldlM_same (rep := Eq) (fun a b v h => h ▸ signStep_rat hp hμ hz (!negEnough) a v)
      (rfl : (⟨[], []⟩ : CutLists n) = ⟨[], []⟩) active

-- Sketch: Identical constants, related moment and energy sums, and
-- the equal zero-energy comparison reduce to the threshold theorem.
theorem select_rat (hd : IndexedRep ScalarRep d e) (hp : IndexedRep ScalarRep p q)
    (active : List (Fin n)) : RatLink Eq (select d p active) (select e q active) := by
  unfold select
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (ratLink_const 2).bind fun t u ht => ?_
  refine (ratLink_const 9).bind fun a b hab => ?_
  refine (ratLink_const (9/4)).bind fun j k hjk => ?_
  have hseed : WeightPairRep (z,z) (w,w) := ⟨hz,hz⟩
  refine (RatLink.foldlM_same (fun _ _ v h => momentStep_rat hd hp h v) hseed active).bind
    fun S S' hS => ?_
  rcases S with ⟨mass,mom⟩
  rcases S' with ⟨mass',mom'⟩
  refine (ratLink_div hS.2 hS.1).bind fun μ μ' hμ => ?_
  refine (RatLink.foldlM_same (fun _ _ v h => energyStep_rat hd hp hμ hz h v) hseed active).bind
    fun Q Q' hQ => ?_
  rcases Q with ⟨energy,neg⟩
  rcases Q' with ⟨energy',neg'⟩
  refine (ratLink_le hQ.1 hz).bind_eq fun (zeroQ : Bool) => ?_
  cases zeroQ with
  | true => exact RatLink.pure rfl
  | false => exact thresholdPhase_rat hd hp active hS.1 hQ.1 hQ.2 hμ hz ht hab hjk

end BlockFlow.Impl.CMGSelector
