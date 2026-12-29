import BlockFlow.Impl.CMGSelector.Scan

/-!
# Opaque scalar RST selector

The active list is scanned for the mean, energies, threshold mass,
and the selected branch. The orientation and both squared-radius
tests use exact scalar comparisons. Output consists only of the two
vertex lists; neither a separator square root nor a dense matrix
is evaluated.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec

variable {V : Type} {n : ℕ}

/-- Complete the positive-energy threshold choice. -/
def thresholdPhase (d p : Fin n → V) (active : List (Fin n))
    (S Q neg μ zero two nine nineQuarter : V) : Method (OpRet V) (CutLists n) := do
  let halfQ ← Method.ask (R := OpRet V) (.div Q two)
  let negEnough : Bool ← Method.ask (R := OpRet V) (.le halfQ neg)
  let den ← Method.ask (R := OpRet V) (.mul nine S)
  let radius ← Method.ask (R := OpRet V) (.div Q den)
  let (nearMass, near) ← active.foldlM (nearStep d p μ zero radius (!negEnough)) (zero, [])
  let halfS ← Method.ask (R := OpRet V) (.div S two)
  let hasHalf : Bool ← Method.ask (R := OpRet V) (.le halfS nearMass)
  if hasHalf then
    let threshold ← Method.ask (R := OpRet V) (.mul nineQuarter radius)
    let far ← active.foldlM (farStep p μ zero threshold (!negEnough)) []
    pure ⟨far, near⟩
  else active.foldlM (signStep p μ zero (!negEnough)) ⟨[], []⟩

/-- Select the RST cut using an explicit active-vertex list. -/
def select (d p : Fin n → V) (active : List (Fin n)) : Method (OpRet V) (CutLists n) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let two ← Method.ask (R := OpRet V) (.const 2)
  let nine ← Method.ask (R := OpRet V) (.const 9)
  let nineQuarter ← Method.ask (R := OpRet V) (.const (9 / 4))
  let (S, moment) ← active.foldlM (momentStep d p) (zero, zero)
  let μ ← Method.ask (R := OpRet V) (.div moment S)
  let (Q, neg) ← active.foldlM (energyStep d p μ zero) (zero, zero)
  let zeroQ : Bool ← Method.ask (R := OpRet V) (.le Q zero)
  if zeroQ then pure ⟨[], active⟩
  else thresholdPhase d p active S Q neg μ zero two nine nineQuarter

end BlockFlow.Impl.CMGSelector
