import BlockFlow.Impl.CMGGame.LocalFairPrice
import BlockFlow.Impl.Level.WordFairBounds

/-! Numeric public specialization of a represented fair input.
The exact local frame supplies these fields for either quality. -/
namespace BlockFlow.Impl.CMGGame.LocalFairWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.Level BlockFlow.Impl.Fair PairWords
open BlockFlow.Impl.CMGPrep NaturalDegree

variable {n m a k l L B r q D T : Nat} {G : Digraph n m} {A : Finset (Fin n)}
    {pack : IncidentPack G A k l} {d : PackedGraph.Data ℚ n m a k l}
    {P : Fin n → Nat} {c : Fin m → ℚ} {cuts : List (Finset (Fin n))}

attribute [local irreducible] publicCounts beforeFairBits fairInputBits hierarchyWidthPolynomial
  ScheduleFormula.fairWidth Trace.fairMassBits roundBound

theorem public_price_core (hrep : PackedGraph.Rep pack d P c cuts L)
    (hD : 0<D) (hDb : D≤2^q) (hk : k≤B) (hl : l≤B) (hT : T≤roundBound B r)
    (hL : L≤levelCountBound B) (φ ε qual : ℚ)
    (hφ : RatWidth (beforeFairBits B r q) φ) (hε : RatWidth (beforeFairBits B r q) ε)
    (hq : RatWidth (beforeFairBits B r q) qual)
    (caps : Fin (l+(k+(k+k))) → ℚ)
    (hcap : ∀ e, AuxBound D (2^q) (degreeMass l (2^q)) (beforeFairBits B r q) φ ε (caps e))
    (y : Input) (hn : NaturalCapsWords.n y.1=k) (hm : NaturalCapsWords.m y.1=l)
    (hg : NaturalCapsWords.grid y.1=auxGrid D φ ε)
    (hc : (NaturalCapsWords.output y.1).2.map (numValue (auxGrid D φ ε))=List.ofFn caps)
    (hs : y.2.1=(ArcRowsWords.sourceInput (packedAuxPlan d).value,
      (ProgressWords.raw (storedGraph (packedAuxPlan d).value) (packedRowData d)
        (CorrectionWords.Data.mask (k+3))).2))
    (hp : y.2.2=((k+1,k+2,encode ε,encode qual,(publicCounts B r).outer),
      2^(Trace.fairMassBits (fairInputBits B r q) (publicCounts B r)),
      2^(ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) (publicCounts B r)),
      (publicCounts B r).residual,(publicCounts B r).correction)) :
    work y≤publicUnit (hierarchyWidthPolynomial B r q)*(k+l+1) := by
  have hbound := packed_fair_bounds (B := B) (r := r) (q := q) (D := D) (M := 2^q) (T := T)
    (φ := φ) (ε := ε) (quality := qual) hrep hk hl hL hD hDb le_rfl hT hφ hε hq caps hcap
  exact callback_sparse (B := B) (r := r) (q := q) (E := auxGrid D φ ε)
    y hrep hk hl hL caps ε qual hbound hn hm hg hc hs hp

end BlockFlow.Impl.CMGGame.LocalFairWords
