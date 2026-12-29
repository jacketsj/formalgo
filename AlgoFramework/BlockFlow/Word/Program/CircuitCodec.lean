import BlockFlow.Word.Program.Core
import BlockFlow.Word.Program.CircuitCodec.StoreOps
import BlockFlow.Word.Program.CircuitCodec.Provider
import BlockFlow.Applications.Circuit.DegreeBound
import BlockFlow.Applications.Circuit.Local.Layout
import BlockFlow.Applications.Circuit.Local.Degrees

/-!
# WP6: `CircInput` front codec, tight `E-circ` cost bound, and `CoreProvider` instance

1. **`circuit_implements_tight` (proved):**
   In `Word/Eval.lean`, `circuitWork A P.Q k W b` bounds the gather step using `P.Q`
   (which dominates both gate count `sMax` and formal degree `d.degree`). For circuits
   with repeated squaring (`d.degree = 2^s`), `P.Q` inside `T` would cause `d.degree^2`
   total time instead of `CircInput.size`'s linear `d.degree * (s + k + 1)`.
   Here we prove `Implements` for the EXACT SAME compiled evaluator
   `E_circ = ⟨circuitRun, Gather.region.congr ..., ...⟩` with the tight cost
   `circuitWorkTight A sMax k W b = A * (sMax + k + 1) * (b + W + Nat.clog 2 P.Q + 1)`,
   directly from `Gather.region` and `Rational.answerRegion_cost` without modifying
   `Word/Eval.lean`.
2. **Ascending localization & `CircuitStore` codec (`circCoreInstance`, `circFront`,
   `circFront_region`):**
   Parses `Code.encode (CircData.sections d)` into `(ParsedCore, CircuitStore)` with
   localized circuits ordered by `WordSpec.member d.block B` (matching `Setup.ascOrder`
   and `Exit.BlockView`), constants `((num, 0), U)` of width `W₀ = 2 * clog 2 (U + 1) + 1`,
   and formal degree computed capped at `tapeLen + 1`.
3. **`circProvider`:** inhabits `CoreProvider CircInput CircuitStore` (Protocol Rule 7).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width
open BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Word BlockFlow.Word.Eval

/-! ## 1. Tight `Implements` bound for `E-circ` (linear in `sMax`, logarithmic in `P.Q`) -/

/-- Tight work of one circuit evaluator call: linear in `sMax + k + 1`,
logarithmic in the degree bound `Q`. -/
def circuitWorkTight (A sMax k Q W b : ℕ) : ℕ :=
  A * (sMax + k + 1) * (b + W + Nat.clog 2 Q + 1)

private theorem gather_cost_tight (x : CircuitStore × Eval.Request)
    (h : (Gather.entryOf x).2.1 ≤ x.1.1) (sMax : ℕ) (hs : (Gather.entryOf x).2.1 ≤ sMax) :
    Gather.region.plan.cost x ≤
      Rational.answerRegion.plan.cost (Gather.packetOf x) +
        (6 * sMax + 4 * Nat.clog 2 x.1.1 + 30) := by
  have hp : cappedPower (Nat.clog 2 x.1.1) (2 * x.1.1 + 1) = 2 ^ Nat.clog 2 x.1.1 :=
    cappedPower_of_le (treeDimensions_capacity _)
  have hm (a b : ℕ) : a - (a - b) = min a b := by omega
  have split : Gather.region.plan.cost x =
      1 + ceilLogRegion.plan.cost x.1.1 + 1 +
        cappedDyadicRegion.plan.cost (Nat.clog 2 x.1.1, 2 * x.1.1 + 1) + 1 +
        Gather.copyRegion.plan.cost
          (Gather.openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1 + 1 +
        Rational.answerRegion.plan.cost (Gather.packetOf x) + 1 := by
    have hk : (Gather.closeRows
        (((Gather.openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1,
          Gather.rows (Gather.openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1),
         (Gather.openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).2)).1 =
        Gather.packetOf x := by
      unfold Gather.packetOf Gather.count Gather.openCall Gather.closeRows
      simp only [hm]
    rw [← hk, ← hp]
    rfl
  have copy : Gather.copyRegion.plan.cost
      (Gather.openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1 =
      6 * Gather.count x + 4 := by
    rw [Gather.copy_cost]
    unfold Gather.openCall Gather.count
    simp only [hm]
  have h1 : ceilLogRegion.plan.cost x.1.1 = 2 * x.1.1.log2 + 6 := rfl
  have h2 : cappedDyadicRegion.plan.cost (Nat.clog 2 x.1.1, 2 * x.1.1 + 1) =
      2 * ((2 * x.1.1 + 1).log2 + 1) + 3 := rfl
  have hlog1 : x.1.1.log2 ≤ Nat.clog 2 x.1.1 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_clog 2 x.1.1
  have hlog2 : (2 * x.1.1 + 1).log2 ≤ Nat.clog 2 x.1.1 + 2 := by
    rw [Nat.log2_eq_log_two]
    by_cases h0 : x.1.1 = 0
    · simp [h0]
    · have hpow : 2 * x.1.1 + 1 < 2 ^ (Nat.clog 2 x.1.1 + 2) := by
        have hle : x.1.1 ≤ 2 ^ Nat.clog 2 x.1.1 := Nat.le_pow_clog (by decide) x.1.1
        have hpos : 1 ≤ 2 ^ Nat.clog 2 x.1.1 := Nat.one_le_two_pow
        rw [pow_add]
        omega
      exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by omega) hpow)
  have hc : Gather.count x ≤ sMax := (min_le_left _ _).trans hs
  have _ := h
  omega

/-- The exact compiled circuit evaluator of `Word/Eval.lean` satisfies `Implements` with
work linear in `sMax + k + 1` (the maximum gate count) and only logarithmic in `P.Q`
(the maximum formal degree). -/
theorem circuit_implements_tight :
    ∃ (E : Evaluator CircuitStore) (A : ℕ), E.run = circuitRun ∧
      ∀ (P : CircuitBlocks) (s : CircuitStore) (W₀ k sMax : ℕ), s.Encodes P W₀ →
        (∀ B, P.width B ≤ k) → (∀ B, (P.circuit B).size ≤ sMax) →
        Implements E P.family s (512 * (P.Q : ℝ) ^ 4) W₀
          (circuitWorkTight A sMax k P.Q) (circuitExponent P.Q) := by
  obtain ⟨A, hA⟩ := Rational.answerRegion_cost
  refine ⟨⟨circuitRun, Gather.region.congr (fun _ => rfl), fun _ => rfl⟩, 4 * A + 110, rfl, ?_⟩
  intro P s W₀ k sMax henc hk hsMax
  have hQ : 1 ≤ (P.Q : ℝ) := by exact_mod_cast P.one_le
  refine ⟨by nlinarith only [one_le_pow₀ hQ (n := 4)], ?_⟩
  intro B b W z xs hb hW hz hxs x
  obtain ⟨input, rfl, hmodel, hfit⟩ := hxs
  obtain ⟨offset, hd, hrows₀⟩ := henc.block B
  have hrows := Facts.rows_mono hrows₀ hW
  set c := P.circuit B with hc
  set rs := (s.2.2.drop offset).take c.size
  have hentry : Gather.entryOf x = (offset, c.size, c.out.val) := hd
  have hpacket : Gather.packetOf x = Rational.packet b W P.Q c rs input := by
    have hcap : Gather.capOf (2 ^ Nat.clog 2 s.1) (Nat.clog 2 s.1) x =
        Physical.Width.cap b (b + 2 * Nat.clog 2 P.Q + 3) (2 * W + 1) c.size P.Q := by
      unfold Gather.capOf
      rw [hentry, ← Facts.cap_eq]
      dsimp only [x]
      rw [henc.bound]
    have hrs : Gather.rows (Gather.count x, (Gather.entryOf x).1, x.1.2.2) = rs := by
      unfold Gather.count
      rw [hentry]
      exact Facts.gather_eq s.2.2 offset c.size
    unfold Gather.packetOf Rational.packet
    rw [hrs, hentry]
    change ((b, Precision.scale b, Gather.capOf (2 ^ Nat.clog 2 s.1) (Nat.clog 2 s.1) x, c.out.val),
      List.ofFn input, rs) = _
    rw [hcap]
    rfl
  have hz' : z ∈ posOrthant := hz
  have hsize : c.size ≤ P.Q := P.size_le B
  have hdeg : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ P.Q := P.degree_le B
  have hrun : (circuitRun x).2 = Rational.answer (Rational.packet b W P.Q c rs input) := by
    rw [← hpacket]
    rfl
  have hans := Rational.answer_exact b P.Q c rs hrows input z hmodel hfit hz' (P.safe B)
    hb P.one_le hsize hdeg
  have hrep := Rational.rounded_rep b input z hmodel hz'
  refine ⟨?_, ?_, ?_⟩
  · have hcost := hA b P.Q c rs hrows input z hmodel hfit hz' (P.safe B) hb P.one_le hsize hdeg
    have hgather := gather_cost_tight x (by
      rw [hentry]
      change c.size ≤ s.1
      rw [henc.bound]
      exact hsize) sMax (by rw [hentry]; exact hsMax B)
    rw [hpacket] at hgather
    dsimp only
    rw [VerifiedRegion.congr_cost]
    have hs1 : x.1.1 = P.Q := henc.bound
    rw [hs1] at hgather
    refine hgather.trans ((Nat.add_le_add_right hcost _).trans ?_)
    have hJ : P.width B + c.size ≤ sMax + k := by
      have h1 := hk B
      have h2 : c.size ≤ sMax := hsMax B
      omega
    unfold circuitWorkTight
    set l := Nat.clog 2 P.Q
    set N := sMax + k + 1
    set M := b + W + l + 1
    have h1 : (P.width B + c.size) * (4 * b + 14 * W + 50) ≤ N * (50 * M) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : A * (P.width B + c.size + 1) * (2 * b + 2 * l + 4) ≤ A * N * (4 * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have h3 : 6 * sMax + 4 * l + 43 ≤ 53 * (N * M) := by
      have hN1 : 1 ≤ N := by omega
      have hM1 : 1 ≤ M := by omega
      have hsN : sMax ≤ N * M := (show sMax ≤ N by omega).trans (Nat.le_mul_of_pos_right _ hM1)
      have hlM : l ≤ N * M := (show l ≤ M by omega).trans (Nat.le_mul_of_pos_left _ hN1)
      have h1NM : 1 ≤ N * M := Nat.mul_pos hN1 hM1
      omega
    nlinarith only [h1, h2, h3]
  · change AnswerFits b (circuitExponent P.Q W b) (P.width B) (circuitRun x).2
    rw [hrun, hans]
    have hw := Facts.service_widths c b hb (2 * W + 1) _ _ z hrep (P.safe B) hz'
      (hrows.widths b) (Rational.rounded_width b input hfit) P.Q P.one_le hsize hdeg
      (circuitExponent P.Q W b) (by unfold circuitExponent; ring_nf; omega)
    refine ⟨hw.1, by simp, fun w hmem => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [Vector.getElem_toList]
    exact hw.2 ⟨i, by simpa using hi⟩
  · intro ε hε hbits
    change Accurate b ε c.cost z (circuitRun x).2
    rw [hrun, hans]
    obtain ⟨_, hv, hg⟩ := Formalgo.Algorithms.BlockConvexFlow.circuitPrecision c z (P.safe B) hz'
      P.Q P.one_le hsize hdeg ε hε b hb hbits _ _ hrep
    refine ⟨hv, fun j => ?_⟩
    have hj : j.val < (finiteService b c (FloatWords.Ratio.literalRound b)
        (Rational.roundedInputs b input)).gradient.toList.length := by simp
    unfold gradientAt
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      Vector.getElem_toList]
    exact hg j

/-! ## 2. `CircuitStore` copy and metric-scan regions (linear in gate count) -/

/-- Compiled copy and metric-scan regions for `CircuitStore`, linear in
`s.2.1.length + s.2.2.length + 1` (i.e. `O(K + totalGates + 1)`). -/
theorem circuitStore_ops :
    ∃ (copyS : VerifiedRegion (fun s : CircuitStore => (s, s)))
      (measureS : VerifiedRegion (fun s : CircuitStore => (s, RawMetricPlan.measure s)))
      (C : ℕ),
      (∀ s : CircuitStore, copyS.plan.cost s ≤ C * (s.2.1.length + s.2.2.length + 1)) ∧
      (∀ s : CircuitStore, measureS.plan.cost s ≤ C * (s.2.1.length + s.2.2.length + 1)) :=
  ⟨CircuitCodecOps.copyRegion, CircuitCodecOps.measureRegion, 12,
    CircuitCodecOps.copy_cost_le, CircuitCodecOps.measure_cost_le⟩

/-! ## 3. `CircInput` front codec and `CoreProvider` instance -/

/-- Front codec reading `(Code.encode (CircData.sections d), tapeLen)` and producing
`(ParsedCore, CircuitStore)`:
- parses header `(n, m, U, eps, delta)`, edge rows, vertex demands, `(J, K)`, `(group, coeff)` rows,
  `block` rows, and `K` circuit tables;
- scans `j = 0, ..., J - 1` in ascending order to assign local ranks matching `WordSpec.member`
  (= `Setup.ascOrder`);
- rewrites `.input j` gates to local ranks and `.constant num` gates to `((num, 0), U)`;
- computes `d.size`, `blockArity`, and `d.degree` (capped at `tapeLen + 1`, exact whenever
  `d.degree ≤ tapeLen`, which holds for `tapeLen ≥ PublicInput.size x`). -/
noncomputable def circFront (inp : List ℕ × ℕ) : ParsedCore × CircuitStore :=
  CircFront.frontOut inp

/-- Compiled `VerifiedRegion` for `circFront`, costing `O(n + m + K * (size + 1) + 1)`. -/
theorem circFront_region :
    ∃ (R : VerifiedRegion circFront) (C : ℕ),
      ∀ (x : CircInput) (tapeLen : ℕ),
        R.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) ≤
          C * (PublicInput.size x + 1) :=
  ⟨CircFront.frontRegion, 120, CircFront.frontRegion_cost_circ⟩

/-- `CoreProvider CircInput CircuitStore`: demonstrates satisfiability of `CoreProvider`
(Protocol Rule 7) and directly yields `TCirc` via `tCore`. -/
theorem circProvider_exists :
    ∃ P : CoreProvider CircInput CircuitStore,
      ∀ x : CircInput, (P.core x).inst = x.1.problem x.2.toShape ∧
        (P.core x).net.ε = x.1.ε ∧ (P.core x).net.δ = x.1.δ := by
  obtain ⟨E, E_A, _, hE⟩ := circuit_implements_tight
  refine ⟨CircFront.mkCircProvider E E_A hE, fun x => ⟨?_, rfl, rfl⟩⟩
  rfl

end BlockFlow.Word.Program
