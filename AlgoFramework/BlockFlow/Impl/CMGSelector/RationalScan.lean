import BlockFlow.Impl.CMGSelector.Method
import BlockFlow.Spec.RationalData

/-!
# Rational refinement of RST scalar scans

Every queried scalar product, difference and comparison respects
casting. The output vertex indices and branch decisions are thus
identical, including ties in the squared thresholds.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec

variable {n : ℕ} {d p : Fin n → ℚ} {e q : Fin n → ℝ}

abbrev WeightPairRep := ProductRep ScalarRep ScalarRep

-- Sketch: Each moment term and accumulated sum uses the related
-- weights and projection entries.
theorem momentStep_rat (hd : IndexedRep ScalarRep d e) (hp : IndexedRep ScalarRep p q)
    {a : ℚ × ℚ} {b : ℝ × ℝ} (hab : WeightPairRep a b) (v : Fin n) :
    RatLink WeightPairRep (momentStep d p a v) (momentStep e q b v) := by
  unfold momentStep
  refine (ratLink_add hab.1 (hd v)).bind fun x y hxy => ?_
  refine (ratLink_mul (hd v) (hp v)).bind fun z w hzw => ?_
  exact (ratLink_add hab.2 hzw).bind fun s t hst => RatLink.pure ⟨hxy, hst⟩

-- Sketch: Squaring and weighting commute with cast. The sign
-- comparison is identical, so the same extra negative term is added.
theorem energyStep_rat (hd : IndexedRep ScalarRep d e) (hp : IndexedRep ScalarRep p q)
    {μ ν z w : _} (hμ : ScalarRep μ ν) (hz : ScalarRep z w)
    {a : ℚ × ℚ} {b : ℝ × ℝ} (hab : WeightPairRep a b) (v : Fin n) :
    RatLink WeightPairRep (energyStep d p μ z a v) (energyStep e q ν w b v) := by
  unfold energyStep
  refine (ratLink_sub (hp v) hμ).bind fun x y hxy => ?_
  refine (ratLink_mul hxy hxy).bind fun s t hst => ?_
  refine (ratLink_mul (hd v) hst).bind fun u v' huv => ?_
  refine (ratLink_add hab.1 huv).bind fun P Q hPQ => ?_
  refine (ratLink_le hz hxy).bind_eq fun (test : Bool) => ?_
  cases test with
  | true => exact RatLink.pure ⟨hPQ, hab.2⟩
  | false => exact (ratLink_add hab.2 huv).bind fun a b hab => RatLink.pure ⟨hPQ, hab⟩

-- Sketch: Both sides subtract the same represented mean and use
-- the same reflection decision.
theorem centered_rat (hp : IndexedRep ScalarRep p q) {μ ν z w : _}
    (hμ : ScalarRep μ ν) (hz : ScalarRep z w) (reflect : Bool) (v : Fin n) :
    RatLink ScalarRep (centered p μ z reflect v) (centered q ν w reflect v) := by
  unfold centered
  refine (ratLink_sub (hp v) hμ).bind fun x y hxy => ?_
  cases reflect with
  | true => exact ratLink_sub hz hxy
  | false => exact RatLink.pure hxy

abbrev NearRep := ProductRep ScalarRep (Eq (α := List (Fin n)))

-- Sketch: The near test uses two equal comparisons. Both scans
-- add the same vertex or preserve their related accumulator.
theorem nearStep_rat (hd : IndexedRep ScalarRep d e) (hp : IndexedRep ScalarRep p q)
    {μ ν z w ρ τ : _} (hμ : ScalarRep μ ν) (hz : ScalarRep z w) (hρ : ScalarRep ρ τ)
    (reflect : Bool) {a : ℚ × List (Fin n)} {b : ℝ × List (Fin n)}
    (hab : NearRep a b) (v : Fin n) :
    RatLink NearRep (nearStep d p μ z ρ reflect a v) (nearStep e q ν w τ reflect b v) := by
  unfold nearStep
  refine (centered_rat hp hμ hz reflect v).bind fun x y hxy => ?_
  refine (ratLink_mul hxy hxy).bind fun s t hst => ?_
  refine (ratLink_le hz hxy).bind_eq fun (nonneg : Bool) => ?_
  refine (ratLink_le hst hρ).bind_eq fun (small : Bool) => ?_
  split
  · exact (ratLink_add hab.1 (hd v)).bind fun x' y' h => RatLink.pure ⟨h, congrArg (v :: ·) hab.2⟩
  · exact RatLink.pure hab

-- Sketch: Identical comparisons determine the exact same far list.
theorem farStep_rat (hp : IndexedRep ScalarRep p q) {μ ν z w ρ τ : _}
    (hμ : ScalarRep μ ν) (hz : ScalarRep z w) (hρ : ScalarRep ρ τ)
    (reflect : Bool) (acc : List (Fin n)) (v : Fin n) :
    RatLink Eq (farStep p μ z ρ reflect acc v) (farStep q ν w τ reflect acc v) := by
  unfold farStep
  refine (centered_rat hp hμ hz reflect v).bind fun x y hxy => ?_
  refine (ratLink_mul hxy hxy).bind fun s t hst => ?_
  refine (ratLink_le hz hxy).bind_eq fun (nonneg : Bool) => ?_
  exact (ratLink_le hρ hst).bind_eq fun (_ : Bool) => RatLink.pure rfl

-- Sketch: The shared nonpositive comparison appends to the same list.
theorem signStep_rat (hp : IndexedRep ScalarRep p q) {μ ν z w : _}
    (hμ : ScalarRep μ ν) (hz : ScalarRep z w) (reflect : Bool) (a : CutLists n) (v : Fin n) :
    RatLink Eq (signStep p μ z reflect a v) (signStep q ν w reflect a v) := by
  unfold signStep
  refine (centered_rat hp hμ hz reflect v).bind fun x y hxy => ?_
  exact (ratLink_le hxy hz).bind_eq fun (_ : Bool) => RatLink.pure rfl

end BlockFlow.Impl.CMGSelector
