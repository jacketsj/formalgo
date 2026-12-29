import BlockFlow.Impl.CMGGame.LocalSeedExact
import BlockFlow.Impl.Level.Node
import BlockFlow.Impl.CMGGame.RationalPreparedBound

/-! The physical mass comparisons use unsigned integer numerators.
Their exact rational counterparts evaluate the same degree sums,
including the totalized zero-round threshold. -/

namespace BlockFlow.Impl.CMGGame.LocalFlagsWords
open Engine BlockFlow.Spec CMGPrep.NaturalDegree
variable {n : Nat}

-- Sketch: Every rational sum step consumes one original-grid term.
theorem fold_sum (f : Fin n → ℚ) (xs : List (Fin n)) (a : ℚ) :
    evalRat (xs.foldlM (fun acc v => Method.ask (R := OpRet ℚ) (.add acc (f v))) a)=some (a+(xs.map f).sum) := by
  induction xs generalizing a with
  | nil => simp [List.foldlM,evalRat_pure]
  | cons v xs ih =>
    simp only [List.foldlM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,ih,List.map_cons,List.sum_cons]
    change some ((a+f v)+(xs.map f).sum)=some (a+(f v+(xs.map f).sum))
    rw [add_assoc]

-- Sketch: Cross multiplication compares the cached threshold and
-- the masked mass on their common positive grid.
theorem balance_source (p : Prepared ℚ n) (D T total : Nat) (d : Fin n → Nat) (on r : Fin n → Bool)
    (hD : 0<D) (hz : p.zero=0) (ha : ∀ v, p.weights.actual v=numValue D (d v))
    (ht : p.threshold=numValue D total/(6*T:ℚ)) :
    evalRat (balancedM p r)=some (decide (balanced T total (mass (source d on r)))) := by
  unfold balancedM
  rw [hz,funext ha,evalRat_bind,fold_sum,zero_add,← List.ofFn_eq_map,← mass_exact D d on r,ht]
  simp only [Option.bind_some,evalRat_ask,replyRat]
  change some (decide (numValue D total/(6*T:ℚ)≤numValue D (mass (source d on r))))=_
  have he := balance_eq D T total (mass (source d on r)) hD
  by_cases hh : balanced T total (mass (source d on r))
  · simp [hh,he.mp hh]
  · have hlt := lt_of_not_ge (fun h => hh (he.mpr h))
    simp [hh,hlt]

-- Sketch: The three source tests are precisely the natural mask
-- and the positive numerator test interpreted on the shared grid.
theorem active_source (p : Prepared ℚ n) (D : Nat) (d : Fin n → Nat) (on r : Fin n → Bool)
    (ha : ∀ v, p.weights.actual v=numValue D (d v)) (hpos : ∀ v, p.positive v=decide (0<p.weights.actual v)) :
    activeBit p on r=(fun v => on v && !r v && decide (0<numValue D (d v))) := by
  funext v
  simp [activeBit,hpos,ha]

end BlockFlow.Impl.CMGGame.LocalFlagsWords

namespace BlockFlow.Impl.Level
open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame CMGPrep.NaturalDegree
variable {n m : Nat}

-- Sketch: A successful preparation already contains the exact
-- degree scan used in the source zero-volume test.
theorem zeroWeight_source (G : Digraph n m) (c : Fin m → ℚ) (P : Fin n → Nat) (on : Fin n → Bool)
    (T D total : Nat) (p : Prepared ℚ n)
    (hp : evalRat (prepareWeights G c P on T)=some p)
    (hD : 0<D) (ht : p.weights.total=numValue D total) :
    evalRat (zeroWeightM G c P on)=some (decide (total=0)) := by
  unfold prepareWeights at hp
  rw [evalRat_bind] at hp
  cases hw : evalRat (CMGPrep.weightsM G c P on) with
  | none => simp [hw] at hp
  | some w =>
    have hwp : w=p.weights := by
      simp only [hw,Option.bind_some,evalRat_bind,evalRat_ask,replyRat] at hp
      generalize evalRat (Method.gather (fun v => do
        let nonpos : Bool ← Method.ask (R := OpRet ℚ) (.le (w.actual v) 0)
        pure !nonpos)) = a at hp
      cases a <;> simp_all [evalRat_pure]
      exact congrArg Prepared.weights hp
    unfold zeroWeightM
    rw [evalRat_bind,hw]
    simp only [Option.bind_some,evalRat_bind,evalRat_ask,replyRat,hwp,ht]
    have hD' : (0:ℚ)<D := by exact_mod_cast hD
    change some (decide (p.weights.total≤0))=_
    have he : p.weights.total≤0 ↔ total=0 := by
      rw [ht,numValue,div_le_iff₀ hD',zero_mul]
      exact_mod_cast (show total≤0 ↔ total=0 by omega)
    by_cases hzero : total=0
    · simp [hzero,he.mpr hzero]
    · have hlt := lt_of_not_ge (fun h => hzero (he.mp h))
      simp [hzero,hlt]

end BlockFlow.Impl.Level
