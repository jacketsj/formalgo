import BlockFlow.Spec.Ops

/-!
# Opaque scalar scans for the RST cut player

LRW Appendix A, D12. Every scan processes a supplied list of active
vertices. Each scalar operation is an explicit request to OpRet;
the list operations store or discard current vertex indices only.
The oriented centered coordinate is computed from a scalar projection
and its precomputed weighted mean.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec

variable {V : Type} {n : ℕ}

/-- One weighted mass and first-moment accumulation. -/
def momentStep (d p : Fin n → V) (acc : V × V) (v : Fin n) :
    Method (OpRet V) (V × V) := do
  let mass ← Method.ask (R := OpRet V) (.add acc.1 (d v))
  let term ← Method.ask (R := OpRet V) (.mul (d v) (p v))
  let moment ← Method.ask (R := OpRet V) (.add acc.2 term)
  pure (mass, moment)

/-- One total-energy and negative-energy accumulation. -/
def energyStep (d p : Fin n → V) (μ zero : V) (acc : V × V) (v : Fin n) :
    Method (OpRet V) (V × V) := do
  let q ← Method.ask (R := OpRet V) (.sub (p v) μ)
  let sq ← Method.ask (R := OpRet V) (.mul q q)
  let w ← Method.ask (R := OpRet V) (.mul (d v) sq)
  let Q ← Method.ask (R := OpRet V) (.add acc.1 w)
  let nonneg : Bool ← Method.ask (R := OpRet V) (.le zero q)
  if nonneg then pure (Q, acc.2)
  else
    let neg ← Method.ask (R := OpRet V) (.add acc.2 w)
    pure (Q, neg)

/-- Center the current coordinate and reflect it if the negative energy
test chose the opposite orientation. -/
def centered (p : Fin n → V) (μ zero : V) (reflect : Bool) (v : Fin n) :
    Method (OpRet V) V := do
  let q ← Method.ask (R := OpRet V) (.sub (p v) μ)
  if reflect then Method.ask (R := OpRet V) (.sub zero q) else pure q

/-- Accumulate mass and vertex list of the squared near threshold. -/
def nearStep (d p : Fin n → V) (μ zero radius : V) (reflect : Bool)
    (acc : V × List (Fin n)) (v : Fin n) : Method (OpRet V) (V × List (Fin n)) := do
  let q ← centered p μ zero reflect v
  let sq ← Method.ask (R := OpRet V) (.mul q q)
  let nonneg : Bool ← Method.ask (R := OpRet V) (.le zero q)
  let small : Bool ← Method.ask (R := OpRet V) (.le sq radius)
  if nonneg || small then
    let mass ← Method.ask (R := OpRet V) (.add acc.1 (d v))
    pure (mass, v :: acc.2)
  else pure acc

/-- Gather the far negative threshold at squared radius 9r/4. -/
def farStep (p : Fin n → V) (μ zero threshold : V) (reflect : Bool)
    (acc : List (Fin n)) (v : Fin n) : Method (OpRet V) (List (Fin n)) := do
  let q ← centered p μ zero reflect v
  let sq ← Method.ask (R := OpRet V) (.mul q q)
  let nonneg : Bool ← Method.ask (R := OpRet V) (.le zero q)
  let large : Bool ← Method.ask (R := OpRet V) (.le threshold sq)
  pure (if !nonneg && large then v :: acc else acc)

/-- The result uses lists so selecting an additional vertex is a cons,
without a search in a growing finite set. -/
structure CutLists (n : ℕ) where
  left : List (Fin n)
  right : List (Fin n)

/-- Gather the positive-vs-nonpositive split. -/
def signStep (p : Fin n → V) (μ zero : V) (reflect : Bool)
    (acc : CutLists n) (v : Fin n) : Method (OpRet V) (CutLists n) := do
  let q ← centered p μ zero reflect v
  let nonpos : Bool ← Method.ask (R := OpRet V) (.le q zero)
  pure (if nonpos then ⟨acc.left, v :: acc.right⟩ else ⟨v :: acc.left, acc.right⟩)

end BlockFlow.Impl.CMGSelector
