import BlockFlow.Applications.Circuit.Precision.Ratio.Region
import BlockFlow.Ipm.Nonlinear.Cache.Live.Response
import BlockFlow.Word.Eval.Facts
import BlockFlow.Word.Eval.Region
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitPrecision

/-! # The word-RAM evaluator contract (WP-E, `C-BCEval`, `C-BCGrad`)

An evaluator is one compiled `VerifiedRegion`, fixed before the input. It
reads a caller-owned store of encoded block costs and a request

  (block id, precision `b`, scale `S = 2 ^ b`, input width `W`,
   local point as signed ratios)

and returns the store unchanged together with the block's value and gradient
in the significant-bit word format of the finite circuit service: a value
`Words` and one `SignedWords` per coordinate. Exponents are stored as
numbers, so values of very large or very small magnitude stay short. Any
other caller memory is retained by `VerifiedRegion.first`.

The accuracy predicate is the weighted, cost-relative form used by
`Cache.Live.grouped_liveAt`. A precision `b` gives every error `ε ≤ 1` with
`κ ≤ ε * 2 ^ b`, where `κ` is a public constant of the evaluator.

The caller supplies the scale: a verified region keeps its values polynomial
in the input values, so it cannot produce `2 ^ b` from `b` alone. -/

namespace BlockFlow.Word.Eval

open Engine Engine.SignedRatio Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width

/-! ## The call -/

/-- Block id, precision `b`, scale `S`, input width `W`, local point. A valid
request has `S = scale b`. -/
abbrev Request := Nat × Nat × Nat × Nat × List SignedRatio.Ratio

/-- Value and gradient, in coordinate order. -/
abbrev Answer := Precision.Physical.Answer

/-- A callable word-RAM evaluator over a caller-owned store `S`. -/
structure Evaluator (S : Type) [Layout S] [Formalgo.Code S ℕ] where
  run : S × Request → S × Answer
  region : VerifiedRegion run
  /-- The encoded costs survive every call, valid or not. -/
  keeps : ∀ x, (run x).1 = x.1

/-! ## The mathematical block costs -/

structure Family where
  K : ℕ
  width : Fin K → ℕ
  cost : (B : Fin K) → (Fin (width B) → ℝ) → ℝ

/-- `xs` lists signed ratios of width `W` whose values are the point `z`. -/
def Represents {l : ℕ} (W : ℕ) (xs : List SignedRatio.Ratio) (z : Fin l → ℝ) : Prop :=
  ∃ input : Fin l → SignedRatio.Ratio, xs = List.ofFn input ∧
    (∀ j, SignedRatio.model (input j) = z j) ∧ ∀ j, SignedRatio.Fits (input j) W

/-- Every output word is normalized, with exponent magnitude at most `H`
and mantissa below `2^(b+1)`; signs are zero or one. -/
def AnswerFits (b H l : ℕ) (y : Answer) : Prop :=
  LeafWidth b H y.1 ∧ y.2.length = l ∧ ∀ w ∈ y.2, w.1 ≤ 1 ∧ LeafWidth b H w.2

/-- Coordinate `j` of the returned gradient. -/
noncomputable def gradientAt (b : ℕ) (y : Answer) (j : ℕ) : ℝ :=
  signedReal b (y.2.getD j default)

/-- The weighted, cost-relative accuracy of one reply at a positive point. -/
def Accurate {l : ℕ} (b : ℕ) (ε : ℝ) (C : (Fin l → ℝ) → ℝ) (z : Fin l → ℝ) (y : Answer) : Prop :=
  |real b y.1 - C z| ≤ ε * C z ∧
    ∀ j : Fin l, |gradientAt b y j.val - costGrad C z j| * z j ≤ ε * C z

/-! ## The contract -/

/-- The store `s` implements the block costs `F`. `κ` is the precision
constant, `W₀` the least request width covering the stored constants,
`T W b` the source work of one call and `H W b` the output exponent bound. -/
structure Implements {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (F : Family) (s : S) (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) : Prop where
  one_le : 1 ≤ κ
  eval : ∀ (B : Fin F.K) (b W : ℕ) (z : Fin (F.width B) → ℝ) (xs : List SignedRatio.Ratio),
    1 ≤ b → W₀ ≤ W → z ∈ posOrthant → Represents W xs z →
    let x : S × Request := (s, (B.val, b, scale b, W, xs))
    E.region.plan.cost x ≤ T W b ∧
      AnswerFits b (H W b) (F.width B) (E.run x).2 ∧
      ∀ ε : ℝ, ε ≤ 1 → κ ≤ ε * 2 ^ b → Accurate b ε (F.cost B) z (E.run x).2

/-! ## The rational-circuit provider (E-circ) -/

/-- Local circuits, one per block, with a common bound `Q` on the number of
gates and on every gate degree. -/
structure CircuitBlocks where
  K : ℕ
  width : Fin K → ℕ
  circuit : (B : Fin K) → Circuit (width B)
  safe : ∀ B, (circuit B).SafeAtZero
  Q : ℕ
  one_le : 1 ≤ Q
  size_le : ∀ B, (circuit B).size ≤ Q
  degree_le : ∀ (B) (i : Fin (circuit B).size), (circuit B).dag.degrees[i.val] ≤ Q

noncomputable def CircuitBlocks.family (P : CircuitBlocks) : Family :=
  ⟨P.K, P.width, fun B => (P.circuit B).cost⟩

/-- Gate bound, one `(row offset, gate count, output gate)` per block, and
the concatenated gate rows. -/
abbrev CircuitStore := Nat × List (Nat × Nat × Nat) × List Rational.RatRow

/-- The store encodes `P` with constants of width `W₀`. -/
structure CircuitStore.Encodes (s : CircuitStore) (P : CircuitBlocks) (W₀ : ℕ) : Prop where
  bound : s.1 = P.Q
  blocks : s.2.1.length = P.K
  block : ∀ B : Fin P.K, ∃ offset : ℕ,
    s.2.1.getD B.val default = (offset, (P.circuit B).size, (P.circuit B).out.val) ∧
    Rational.RowsRep W₀ (P.circuit B).dag ((s.2.2.drop offset).take (P.circuit B).size)

/-- Gather the selected block's packet and run the compiled rational
circuit evaluator on it. The rows are read one index at a time, so the call
is total on any store. The magnitude cap is computed from the supplied scale
`S`; for `S = scale b` it is the cap of the circuit service. -/
def circuitRun (x : CircuitStore × Request) : CircuitStore × Answer :=
  let Q := x.1.1
  let b := x.2.2.1
  let S := x.2.2.2.1
  let W := x.2.2.2.2.1
  let d := x.1.2.1.getD x.2.1 default
  let rows := (List.range (min d.2.1 (x.1.2.2.length - d.1))).map
    (fun i => x.1.2.2.getD (d.1 + i) default)
  let P := 2 ^ Nat.clog 2 Q
  let C := 3 * (8 * S * P * P) + 2 * S + (2 * W + 1 + d.2.1) * Q + b +
    (b + 2 * Nat.clog 2 Q + 3) + (2 * W + 1) + 2
  (x.1, Rational.answer ((b, S, C, d.2.2), x.2.2.2.2.2, rows))

/-- Output exponent bound of the circuit provider. -/
def circuitExponent (Q W b : ℕ) : ℕ :=
  (2 * W + 1 + Q) * Q + 2 * b + 2 * Nat.clog 2 Q + 2 * W + 6

/-- Work of one circuit call on a block of width at most `k`. -/
def circuitWork (A Q k W b : ℕ) : ℕ := A * (Q + k + 1) * (b + W + Nat.clog 2 Q + 1)

/-- The rational circuit evaluator provides the contract. The program and the
constant `A` are fixed before the circuits, the block widths and precision. -/
theorem circuit_implements :
    ∃ (E : Evaluator CircuitStore) (A : ℕ), E.run = circuitRun ∧
      ∀ (P : CircuitBlocks) (s : CircuitStore) (W₀ k : ℕ), s.Encodes P W₀ →
        (∀ B, P.width B ≤ k) →
        Implements E P.family s (512 * (P.Q : ℝ)^4) W₀
          (circuitWork A P.Q k) (circuitExponent P.Q) := by
  obtain ⟨A, hA⟩ := Rational.answerRegion_cost
  refine ⟨⟨circuitRun, Gather.region.congr (fun _ => rfl), fun _ => rfl⟩, 4 * A + 100, rfl, ?_⟩
  intro P s W₀ k henc hk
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
    change ((b, scale b, Gather.capOf (2 ^ Nat.clog 2 s.1) (Nat.clog 2 s.1) x, c.out.val),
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
    have hgather := Gather.region_cost x (by
      rw [hentry]
      change c.size ≤ s.1
      rw [henc.bound]
      exact hsize)
    rw [hpacket] at hgather
    change Gather.region.plan.cost x ≤ circuitWork (4 * A + 100) P.Q k W b
    have hs1 : x.1.1 = P.Q := henc.bound
    rw [hs1] at hgather
    refine hgather.trans ((Nat.add_le_add_right hcost _).trans ?_)
    have hJ : P.width B + c.size ≤ P.Q + k := by have := hk B; omega
    unfold circuitWork
    set l := Nat.clog 2 P.Q
    set N := P.Q + k + 1
    set M := b + W + l + 1
    have h1 : (P.width B + c.size) * (4 * b + 14 * W + 50) ≤ N * (50 * M) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : A * (P.width B + c.size + 1) * (2 * b + 2 * l + 4) ≤ A * N * (4 * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have h3 : 30 * (P.Q + 1) ≤ 30 * (N * M) :=
      Nat.mul_le_mul_left _ ((show P.Q + 1 ≤ N by omega).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    have h4 : 13 ≤ 13 * (N * M) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    nlinarith only [h1, h2, h3, h4]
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

/-! ## Bridge to the live guarded response -/

open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Refine SaddleSystem BlockSolver BlockSolver.Inexact

/-- The `herr` premise of `grouped_liveAt`, for any real oracle that at each
positive point either replies with a decoded evaluator call on a
representation of that point, or replies exactly. `herr` ranges over all real
points of the guarded ball, while a word program only reaches rational ones;
the exact branch covers the rest. -/
theorem herr_of_implements {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T H : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T H)
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap) (k : ℕ)
    (B : Fin F.K) (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin (F.width B))
    (hcost : localC c i index = F.cost B)
    {L₀ : ℝ} (hcurv : CurvatureBound L₀ (localC c i index))
    (ω : ℝ) (hω : 0 < ω) (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ)
    (b W : ℕ) (hb : 1 ≤ b) (hW : W₀ ≤ W)
    (hbits : κ ≤ min 1 (probeAccuracyAt c k i index ω r v) * 2 ^ b)
    (cost : Oracle.CostCall ℝ (F.width B))
    (hreply : ∀ z ∈ posOrthant,
      (∃ xs, Represents W xs z ∧
        ∀ j : Fin (F.width B),
          evalExact (cost z) j = gradientAt b (E.run (s, (B.val, b, scale b, W, xs))).2 j.val) ∨
      evalExact (cost z) = costGrad (localC c i index) z) :
    ∀ x : Space c.saddle i, ‖x‖ ≤ R c → Inside (margin c k) x →
      let z := Oracle.movedValues (src c i index) (fun j => x (.inr (index.symm j)))
      ∀ j, |evalExact (cost z) j - costGrad (localC c i index) z j| * z j ≤
        probeAccuracyAt c k i index ω r v * localC c i index z := by
  intro x _ _ z j
  have hz : z ∈ posOrthant := Oracle.movedValues_pos _ _
    (Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i index)
  have hη := (probeAccuracyAt_bounds c k i index ω hω r v).1
  have hC : 0 ≤ localC c i index z := hcurv.2.2.1 z hz
  rcases hreply z hz with ⟨xs, hxs, hval⟩ | hex
  · have h := (hE.eval B b W z xs hb hW hz hxs).2.2 _ (min_le_left 1 _) hbits
    rw [hval j, hcost]
    rw [hcost] at hC
    exact h.2 j |>.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hC)
  · rw [hex, sub_self, abs_zero, zero_mul]
    exact mul_nonneg hη.le hC

end BlockFlow.Word.Eval
