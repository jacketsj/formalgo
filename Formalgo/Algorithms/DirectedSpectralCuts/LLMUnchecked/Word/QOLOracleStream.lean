import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.QOLOracleDecode
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SCC
import BlockFlow.Word.Applications.Direct.StreamCodec
import BlockFlow.Word.Program.RefineRegion.StageBounds

set_option linter.all false

/-!
# Flat Representation, Stream Emitter, & Postprocessing for the QOL Oracle (`QOLOracleStream.lean`)

Provides the pure-function flat word-RAM interface between `QOLQuery` (pure mathematical query
without precomputed SCC/circulation), `SCC.lean`, `QOLOracleMath.lean`, `QOLOracleDecode.lean`,
and `QOLOracleRegion.lean`:
1. **`QOLQuery` / `QOLQuery.Valid` / `QOLQuery.Accepts`**: pure human-auditable input & two-outcome
   output contract (zero SCC/circulation/SqOverLin internals!).
2. **`qolBuildPrep` & `QOLQuery.toOracleData`**: builds compacted intra-SCC tables and exact scale
   parameters from `(x : QOLFlat, topo : SccTopoOut, hcirc : List ℕ)` and proves `QOLOracleData.Valid`.
3. **`qolEmitSqStream` & `qolEmitSqStream_eq`**: `O(1)`-per-word stream emitter producing
   `Formalgo.Code.encode (Value := ℕ) (O.toSqOverLinData hO).sections` bit-for-bit.
4. **`qolPostprocess` & `qolPostprocess_spec`**: exact rational two-outcome decoder from `Output`
   satisfying `SqOverLinInput.acceptsDual` to `QOLQuery.Accepts`, plus polynomial `inputMetric` and
   `qolU ≤ I.R ^ 40` / `qolTapeCap` bounds.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open BlockFlow.Word.Applications.Direct
open BlockFlow.Word.Program.RefineRegion.StageBounds
open scoped Matrix

/-! ## 1. Flat Word-RAM Types & Pure Mathematical `QOLQuery` -/

/-- Flat scalar metadata:
`((n, m, k), (U_c, D_π), (σNum, σDen, ε₀Num, ε₀Den), (κNum, κDen, D_f))`. -/
abbrev QOLMeta :=
  (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Flat array payload:
`((tail, head), (piNum, cVNum, cENum), fPairs)` where `fPairs` has length `n * k` (row-major). -/
abbrev QOLArrs :=
  (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)

/-- Full flat input to the compiled QOL oracle region. -/
abbrev QOLFlat := QOLMeta × QOLArrs

/-- Precomputed scalar parameters for emitting the `SqOverLin` stream and postprocessing:
`((mIn, nAct, hCircSum), (cMax, fMax, Ureq), (Dw, Dℓ, qolU, qolEps),
  (boxM, scaleDℓ, scaleDw, scaleDem))`. -/
abbrev QOLPrepMeta :=
  (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)

/-- Precomputed compacted SCC/circulation arrays:
`((actEdge, actVert), (vertIdx, hCirc, hCircOut))`. -/
abbrev QOLPrepArrs :=
  (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)

/-- Full precomputed QOL context passed to stream emission and postprocessing. -/
abbrev QOLPrep := QOLPrepMeta × QOLPrepArrs

/-- Output of the compiled QOL oracle:
`((flag, outcome, denom), (xNum, dNum, fTildePairs))`.
- `flag = 0`: failure (rare Monte Carlo event `≤ 1 / R^a`).
- `flag = 1, outcome = 1`: primal feasible `(x, d) = (xNum, dNum) / denom ∈ D(G, c)` with
  `⟨H_{x,d}, F̂⟩ > 1/2 + (3/4) ε₀`.
- `flag = 1, outcome = 2`: dual centred embedding `fTilde = fTildePairs / denom` with
  `0 < ‖fTilde‖_π²`, `(8 κ / ε₀)`-balanced normalization `f`, and `embedCost G c f ≤ (1 + 11 ε₀) σ`. -/
abbrev QOLOut := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ))

/-- Pure mathematical input to one call of the Two-Outcome QOL Oracle (no SCC/circulation input). -/
structure QOLQuery where
  n : ℕ
  m : ℕ
  k : ℕ
  U_c : ℕ
  D_π : ℕ
  σNum : ℕ
  σDen : ℕ
  ε₀Num : ℕ
  ε₀Den : ℕ
  κNum : ℕ
  κDen : ℕ
  D_f : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  piNum : Fin n → ℕ
  cVNum : Fin n → ℕ
  cENum : Fin m → ℕ
  fPos : Fin n → Fin k → ℕ
  fNeg : Fin n → Fin k → ℕ

namespace QOLQuery

variable (I : QOLQuery)

/-- Directed multigraph in `DirectedSpectralCuts.Math`. -/
def digraph : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph I.n I.m :=
  ⟨I.tail, I.head⟩

/-- Same digraph in `BlockFlow.Digraph` (for `SCC.lean`). -/
def bfDigraph : BlockFlow.Digraph I.n I.m :=
  ⟨I.tail, I.head⟩

/-- Signed integer query entry `fPos v j - fNeg v j`. -/
def fNum (v : Fin I.n) (j : Fin I.k) : ℤ :=
  (I.fPos v j : ℤ) - (I.fNeg v j : ℤ)

/-- Real scalar `σ = σNum / σDen`. -/
noncomputable def σReal : ℝ := (I.σNum : ℝ) / I.σDen

/-- Real scalar `ε₀ = ε₀Num / ε₀Den`. -/
noncomputable def ε₀Real : ℝ := (I.ε₀Num : ℝ) / I.ε₀Den

/-- Real scalar `κ = κNum / κDen`. -/
noncomputable def κReal : ℝ := (I.κNum : ℝ) / I.κDen

/-- Real query embedding `fHat v j = (fPos v j - fNeg v j) / D_f`. -/
noncomputable def fHat : Fin I.n → Fin I.k → ℝ :=
  fun v j => (I.fNum v j : ℝ) / I.D_f

/-- Maximum finite capacity numerator. -/
def cMax : ℕ :=
  max (Finset.univ.sup I.cVNum) (Finset.univ.sup I.cENum)

/-- Maximum absolute signed entry `|fPos v j - fNeg v j|`. -/
def fMaxNum : ℕ :=
  Finset.univ.sup fun v : Fin I.n => Finset.univ.sup fun j : Fin I.k =>
    ((I.fPos v j : ℤ) - (I.fNeg v j : ℤ)).natAbs

/-- Scale parameter `R` for logarithmic word width & risk `1 / R^a`. -/
def R : ℕ :=
  2 * max (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
    I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3

theorem R_ge_six : 6 ≤ I.R := by
  unfold R
  have : 3 ≤ max (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
    I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3 := le_max_right _ _
  omega

/-- Flat word-RAM encoding of `I`. -/
def toFlat : QOLFlat :=
  (((I.n, I.m, I.k), (I.U_c, I.D_π), (I.σNum, I.σDen, I.ε₀Num, I.ε₀Den),
    (I.κNum, I.κDen, I.D_f)),
   ((List.ofFn fun e => (I.tail e).val, List.ofFn fun e => (I.head e).val),
    (List.ofFn I.piNum, List.ofFn I.cVNum, List.ofFn I.cENum),
    (List.range (I.n * I.k)).map fun idx =>
      if h : idx / I.k < I.n ∧ idx % I.k < I.k then
        (I.fPos ⟨idx / I.k, h.1⟩ ⟨idx % I.k, h.2⟩, I.fNeg ⟨idx / I.k, h.1⟩ ⟨idx % I.k, h.2⟩)
      else (0, 0)))

/-- Pure mathematical validity predicate for `QOLQuery`. -/
structure Valid : Prop where
  n_ge2 : 2 ≤ I.n
  k_pos : 1 ≤ I.k
  U_c_pos : 1 ≤ I.U_c
  D_π_pos : 1 ≤ I.D_π
  σNum_pos : 1 ≤ I.σNum
  σDen_pos : 1 ≤ I.σDen
  ε₀Num_pos : 1 ≤ I.ε₀Num
  ε₀_le : 32 * I.ε₀Num ≤ I.ε₀Den
  κDen_pos : 1 ≤ I.κDen
  κ_ge1 : I.κDen ≤ I.κNum
  D_f_pos : 1 ≤ I.D_f
  piNum_pos : ∀ v : Fin I.n, 1 ≤ I.piNum v
  piNum_sum : ∑ v : Fin I.n, I.piNum v = I.D_π
  arc_finite : ∀ e : Fin I.m, I.cVNum (I.head e) ≠ 0 ∨ I.cENum e ≠ 0
  fHat_centred_int : ∀ j : Fin I.k, ∑ v : Fin I.n, (I.piNum v : ℤ) * I.fNum v j = 0
  fHat_norm_lo :
    1 - I.ε₀Real / 4 ≤
      ∑ v : Fin I.n, ((I.piNum v : ℝ) / I.D_π) * vecNormSq (I.fHat v)
  fHat_norm_hi :
    ∑ v : Fin I.n, ((I.piNum v : ℝ) / I.D_π) * vecNormSq (I.fHat v) ≤
      1 + I.ε₀Real / 4

/-- Normalized vertex probability measure `π(v) = piNum v / D_π`. -/
noncomputable def probMeasure (h : I.Valid) : ProbMeasure I.n where
  weight v := (I.piNum v : ℝ) / I.D_π
  pos v := div_pos (Nat.cast_pos.mpr (h.piNum_pos v)) (Nat.cast_pos.mpr h.D_π_pos)
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hs : (∑ v : Fin I.n, (I.piNum v : ℝ)) = (I.D_π : ℝ) := by exact_mod_cast h.piNum_sum
    rw [hs, div_self (ne_of_gt (Nat.cast_pos.mpr h.D_π_pos))]

/-- Mixed vertex/arc capacities `c` over `U_c`. -/
noncomputable def capacities (h : I.Valid) : Capacities I.digraph where
  cV v := if I.cVNum v = 0 then none else some ((I.cVNum v : ℝ) / I.U_c)
  cE e := if I.cENum e = 0 then none else some ((I.cENum e : ℝ) / I.U_c)
  cV_pos v := by
    split_ifs with h0
    · trivial
    · exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_pos.mpr h.U_c_pos)
  cE_pos e := by
    split_ifs with h0
    · trivial
    · exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_pos.mpr h.U_c_pos)
  arc_finite e := by
    rcases h.arc_finite e with hv | he
    · exact Or.inr (by simp [digraph, hv])
    · exact Or.inl (by simp [he])

/-- Two-outcome acceptance predicate for `QOLOut`. -/
def Accepts (h : I.Valid) (out : QOLOut) : Prop :=
  out.1.1 = 1 ∧ 0 < out.1.2.2 ∧ (out.1.2.1 = 1 ∨ out.1.2.1 = 2) ∧
  (out.1.2.1 = 1 →
    out.2.1.length = I.m ∧ out.2.2.1.length = I.n ∧
    let x : Fin I.m → ℝ := fun e => (out.2.1.getD e.val 0 : ℝ) / out.1.2.2
    let d : Fin I.n → ℝ := fun v => (out.2.2.1.getD v.val 0 : ℝ) / out.1.2.2
    IsInDomainD I.digraph (I.capacities h) x d ∧
    1 / 2 + (3 / 4 : ℝ) * I.ε₀Real <
      (compressedLoss I.digraph (I.probMeasure h) I.σReal I.ε₀Real I.κReal x d *
        gramMatrix I.fHat).trace) ∧
  (out.1.2.1 = 2 →
    out.2.2.2.length = I.n * I.k ∧
    let fTilde : Fin I.n → Fin I.k → ℝ := fun v j =>
      readNumber out.1.2.2 (out.2.2.2.getD (v.val * I.k + j.val) (0, 0))
    let f : Fin I.n → Fin I.k → ℝ :=
      fun v j => fTilde v j / Real.sqrt (normSq (I.probMeasure h) fTilde)
    IsCentred (I.probMeasure h) fTilde ∧
    0 < normSq (I.probMeasure h) fTilde ∧
    IsBalanced (I.probMeasure h) (8 * I.κReal / I.ε₀Real) f ∧
    embedCost I.digraph (I.capacities h) f ≤ (1 + 11 * I.ε₀Real) * I.σReal)

theorem toFlat_graphSpec : FlatGraphSpec I.bfDigraph ((I.n, I.m), I.toFlat.2.1) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [toFlat]
  · simp [toFlat]
  · intro e; simp [toFlat, bfDigraph]
  · intro e; simp [toFlat, bfDigraph]

theorem toFlat_fPairs_getD (h : I.Valid) (v : Fin I.n) (j : Fin I.k) :
    I.toFlat.2.2.2.getD (v.val * I.k + j.val) (0, 0) = (I.fPos v j, I.fNeg v j) := by
  have hk0 : 0 < I.k := h.k_pos
  have hlt : v.val * I.k + j.val < I.n * I.k := by
    have h1 : (v.val + 1) * I.k ≤ I.n * I.k := Nat.mul_le_mul_right I.k v.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (v.val * I.k + j.val) % I.k = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold toFlat; dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
  have hcond : (v.val * I.k + j.val) / I.k < I.n ∧ (v.val * I.k + j.val) % I.k < I.k :=
    ⟨by rw [hdiv]; exact v.isLt, by rw [hmod]; exact j.isLt⟩
  rw [dif_pos hcond]
  congr 1 <;> [congr 1; congr 1] <;> exact Fin.ext (by assumption)

end QOLQuery

/-! ## 2. Flat Preprocessing (`qolBuildPrep`) & Bridge to `QOLOracleData` -/

/-- Absolute difference `|a - b|` in `ℕ`. -/
def natAbsDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

theorem natAbsDiff_eq_int_natAbs (a b : ℕ) :
    natAbsDiff a b = ((a : ℤ) - (b : ℤ)).natAbs := by
  unfold natAbsDiff; split_ifs with h
  · have : (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) := by omega
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  · have : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
    rw [this, Int.natAbs_natCast]

/-- Pure list-filter compaction of intra-SCC edge indices. -/
def qolActEdges (m : ℕ) (intra : List ℕ) : List ℕ :=
  (List.range m).filter fun e => decide (intra.getD e 0 = 1)

/-- Pure vertex out-flow list for integer circulation `hcirc`. -/
def qolHCircOutList (n m : ℕ) (tails hcirc : List ℕ) : List ℕ :=
  (List.range n).map fun v =>
    (List.range m).foldl (fun acc e => if tails.getD e 0 = v then acc + hcirc.getD e 0 else acc) 0

/-- Pure list-filter compaction of active vertices (`hCircOut[v] > 0`). -/
def qolActVerts (n : ℕ) (hOut : List ℕ) : List ℕ :=
  (List.range n).filter fun v => decide (0 < hOut.getD v 0)

/-- Inverse index table `vertIdx` of length `n` mapping `actVert[i] ↦ i`. -/
def qolVertIdxList (n : ℕ) (actVert : List ℕ) : List ℕ :=
  (List.range actVert.length).foldl
    (fun arr i => arr.set (actVert.getD i 0) i) (List.replicate n 0)

/-- Fold sum over `List.range k`. -/
def rangeSum (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range k).foldl (fun acc i => acc + f i) 0

/-- Fold max over `List.range k`. -/
def rangeMax (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range k).foldl (fun acc i => max acc (f i)) 0

theorem rangeSum_eq_fin_sum (k : ℕ) (f : ℕ → ℕ) :
    rangeSum k f = ∑ i : Fin k, f i.val := by
  unfold rangeSum
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
    rfl

theorem rangeMax_eq_fin_sup (k : ℕ) (f : ℕ → ℕ) :
    rangeMax k f = Finset.univ.sup fun i : Fin k => f i.val := by
  unfold rangeMax
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    symm
    have hsplit : (Finset.univ : Finset (Fin (k + 1))) =
        insert (Fin.last k) ((Finset.univ : Finset (Fin k)).map Fin.castSuccEmb) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) x
    rw [hsplit, Finset.sup_insert, Finset.sup_map]
    exact max_comm _ _

/-- Pure flat preprocessing computing `QOLPrep` from `(x : QOLFlat, topo, hcirc)`. -/
def qolBuildPrep (x : QOLFlat) (topo : SccTopoOut) (hcirc : List ℕ) : QOLPrep :=
  let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2
  let Uc := x.1.2.1.1; let Dπ := x.1.2.1.2
  let σN := x.1.2.2.1.1; let σD := x.1.2.2.1.2.1
  let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
  let κN := x.1.2.2.2.1; let κD := x.1.2.2.2.2.1; let Df := x.1.2.2.2.2.2
  let tails := x.2.1.1
  let cV := x.2.2.1.2.1; let cE := x.2.2.1.2.2; let fP := x.2.2.2
  let actEdge := qolActEdges m topo.2.2
  let mIn := actEdge.length
  let hOut := qolHCircOutList n m tails hcirc
  let hSum := rangeSum m (fun e => hcirc.getD e 0)
  let actVert := qolActVerts n hOut
  let nAct := actVert.length
  let vIdx := qolVertIdxList n actVert
  let cMax := max (rangeMax n (fun v => cV.getD v 0)) (rangeMax m (fun e => cE.getD e 0))
  let fMax := rangeMax (n * k) (fun idx =>
    let p := fP.getD idx (0, 0); natAbsDiff p.1 p.2)
  let cInf := (m + 1) * (cMax + 1)
  let qK := 2 * k * (2 * n + mIn)
  let Dw := Dπ * σN * εD * κN
  let Dℓ := 16 * n * εD * Uc * (hSum + 1)
  let wMax := 2 * (1 + σD + εN * κD)
  let K0 := qK * (1 + fMax) ^ 2 * Dw * Dℓ
  let DMax := 4 * wMax * (cInf + 2)
  let boxM := max (4 * (1 + fMax)) (2 * (K0 + 1) * DMax + 2)
  let Ureq :=
    max (128 * εD)
      (max boxM
        (max (2 * cInf + 2)
          (max (2 * wMax + 2)
            (max (2 * wMax * (2 * cInf + 2))
              (max (K0 + 1) (fMax + 1))))))
  let qU := Dw * Dℓ * Df * (Ureq + 1)
  let qEps := εN * (qU / (4 * εD))
  let scDℓ := Dw * Df * (Ureq + 1)
  let scDw := Dℓ * Df * (Ureq + 1)
  let scDem := σN * εD * κN * Dℓ * (Ureq + 1)
  (((mIn, nAct, hSum), (cMax, fMax, Ureq), (Dw, Dℓ, qU, qEps), (boxM, scDℓ, scDw, scDem)),
   ((actEdge, actVert), (vIdx, hcirc, hOut)))

-- Helper lemmas for `List.filter` on `List.range` and `qolVertIdxList`:

private theorem filter_range_mem {k : ℕ} (p : ℕ → Bool) {x : ℕ} :
    x ∈ (List.range k).filter p ↔ x < k ∧ p x = true := by
  simp [List.mem_filter, List.mem_range]

private theorem filter_range_nodup (k : ℕ) (p : ℕ → Bool) :
    ((List.range k).filter p).Nodup :=
  (List.nodup_range (n := k)).filter p

private theorem filter_range_getElem_lt {k : ℕ} (p : ℕ → Bool) {i : ℕ}
    (hi : i < ((List.range k).filter p).length) :
    ((List.range k).filter p)[i] < k ∧ p (((List.range k).filter p)[i]) = true :=
  (filter_range_mem p).mp (List.getElem_mem hi)

private theorem filter_range_inj {k : ℕ} (p : ℕ → Bool) :
    Function.Injective (fun i : Fin ((List.range k).filter p).length =>
      (⟨((List.range k).filter p)[i.val], (filter_range_getElem_lt p i.isLt).1⟩ : Fin k)) := by
  intro i1 i2 hEq
  have hval : ((List.range k).filter p)[i1.val] = ((List.range k).filter p)[i2.val] :=
    congrArg Fin.val hEq
  have hinj := List.nodup_iff_injective_getElem.mp (filter_range_nodup k p)
  exact Fin.ext (congrArg Fin.val (hinj hval))

private theorem filter_range_surj {k : ℕ} (p : ℕ → Bool) {x : Fin k} (hx : p x.val = true) :
    ∃ i : Fin ((List.range k).filter p).length,
      (⟨((List.range k).filter p)[i.val], (filter_range_getElem_lt p i.isLt).1⟩ : Fin k) = x := by
  have hmem : x.val ∈ (List.range k).filter p := (filter_range_mem p).mpr ⟨x.isLt, hx⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨i, hi⟩, Fin.ext hget⟩

theorem qolVertIdxList_len (n : ℕ) (actVert : List ℕ) :
    (qolVertIdxList n actVert).length = n := by
  unfold qolVertIdxList
  have hgen : ∀ (k : ℕ) (arr : List ℕ), arr.length = n →
      ((List.range k).foldl (fun a i => a.set (actVert.getD i 0) i) arr).length = n := by
    intro k; induction k with
    | zero => intro arr h; simpa using h
    | succ k ih =>
      intro arr h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [List.length_set]
      exact ih arr h
  exact hgen actVert.length (List.replicate n 0) List.length_replicate

theorem qolVertIdxList_spec {n : ℕ} (actVert : List ℕ)
    (hlt : ∀ i < actVert.length, actVert.getD i 0 < n)
    (hinj : ∀ i1 i2, i1 < actVert.length → i2 < actVert.length →
      actVert.getD i1 0 = actVert.getD i2 0 → i1 = i2)
    {i : ℕ} (hi : i < actVert.length) :
    (qolVertIdxList n actVert).getD (actVert.getD i 0) 0 = i := by
  unfold qolVertIdxList
  have hgen : ∀ (k : ℕ), k ≤ actVert.length →
      let arr := (List.range k).foldl (fun a j => a.set (actVert.getD j 0) j) (List.replicate n 0)
      arr.length = n ∧ ∀ j < k, arr.getD (actVert.getD j 0) 0 = j := by
    intro k; induction k with
    | zero => intro _; exact ⟨List.length_replicate, fun _ hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hlen, hprev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [List.length_set]; exact hlen, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hEq
      · have hne : actVert.getD k 0 ≠ actVert.getD j 0 := fun h => by
          have := hinj k j (by omega) (by omega) h; omega
        rw [getD_set_ne _ _ _ _ _ hne]
        exact hprev j hj'
      · subst j
        rw [getD_set_self _ _ _ _ (by rw [hlen]; exact hlt k (by omega))]
  exact (hgen actVert.length le_rfl).2 i hi

theorem qolHCircOutList_getD {n m : ℕ} (G : BlockFlow.Digraph n m)
    {tails hcirc : List ℕ} (htail : ∀ e : Fin m, tails.getD e.val 0 = (G.tail e).val)
    (v : Fin n) :
    (qolHCircOutList n m tails hcirc).getD v.val 0 =
      ∑ e ∈ Finset.univ.filter (fun e : Fin m => G.tail e = v), hcirc.getD e.val 0 := by
  unfold qolHCircOutList
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
  have hsum : (List.range m).foldl
      (fun acc e => if tails.getD e 0 = v.val then acc + hcirc.getD e 0 else acc) 0 =
      rangeSum m (fun e => if tails.getD e 0 = v.val then hcirc.getD e 0 else 0) := by
    unfold rangeSum
    congr 1; funext acc e; dsimp only; split_ifs <;> omega
  rw [hsum, rangeSum_eq_fin_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [htail e]
  by_cases he : G.tail e = v
  · rw [if_pos (congrArg Fin.val he), if_pos he]
  · rw [if_neg (fun h => he (Fin.ext h)), if_neg he]

/-- Construct a valid `QOLOracleData` from `I : QOLQuery` + `SccTopoSpec` + `SccInteriorCircSpec`,
whose compacted arrays & scalars match `qolBuildPrep I.toFlat topo hcirc` identically! -/
def QOLQuery.toOracleData (I : QOLQuery) (topo : SccTopoOut) (hcirc : List ℕ) : QOLOracleData :=
  let actE := qolActEdges I.m topo.2.2
  let hOut := qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc
  let actV := qolActVerts I.n hOut
  let vIdx := qolVertIdxList I.n actV
  { n := I.n
    m := I.m
    k := I.k
    U_c := I.U_c
    D_π := I.D_π
    σNum := I.σNum
    σDen := I.σDen
    ε₀Num := I.ε₀Num
    ε₀Den := I.ε₀Den
    κNum := I.κNum
    κDen := I.κDen
    D_f := I.D_f
    tail := I.tail
    head := I.head
    piNum := I.piNum
    cVNum := I.cVNum
    cENum := I.cENum
    fNum := I.fNum
    comp := fun v => topo.2.1.getD v.val 0
    mIn := actE.length
    nAct := actV.length
    actEdge := fun idx => ⟨actE[idx.val], (filter_range_getElem_lt _ idx.isLt).1⟩
    actVert := fun i => ⟨actV[i.val], (filter_range_getElem_lt _ i.isLt).1⟩
    vertIdx := fun v => vIdx.getD v.val 0
    hCirc := fun e => hcirc.getD e.val 0 }

theorem QOLQuery.toOracleData_valid {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    (I.toOracleData topo hcirc).Valid := by
  let O := I.toOracleData topo hcirc
  have htail_eq : ∀ e : Fin I.m, I.toFlat.2.1.1.getD e.val 0 = (I.bfDigraph.tail e).val :=
    I.toFlat_graphSpec.tail_eq
  have hhOut_eq : ∀ v : Fin I.n,
      (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc).getD v.val 0 = O.hCircOut v := fun v =>
    qolHCircOutList_getD I.bfDigraph htail_eq v
  have hbal : ∀ v : Fin I.n, O.hCircIn v = O.hCircOut v := by
    intro v
    have hz := hh.inflow_zero_int v
    unfold BlockFlow.Digraph.inflow at hz
    rw [Finset.sum_sub_distrib] at hz
    have h1 : (∑ e : Fin I.m, if I.bfDigraph.head e = v then (hcirc.getD e.val 0 : ℤ) else 0) =
        (O.hCircIn v : ℤ) := by
      unfold QOLOracleData.hCircIn; push_cast; rw [Finset.sum_filter]; rfl
    have h2 : (∑ e : Fin I.m, if I.bfDigraph.tail e = v then (hcirc.getD e.val 0 : ℤ) else 0) =
        (O.hCircOut v : ℤ) := by
      unfold QOLOracleData.hCircOut; push_cast; rw [Finset.sum_filter]; rfl
    have hdiff : (O.hCircIn v : ℤ) - (O.hCircOut v : ℤ) = 0 := by
      rw [← h1, ← h2]; exact hz
    omega
  refine
    { n_ge2 := hI.n_ge2
      k_pos := hI.k_pos
      U_c_pos := hI.U_c_pos
      D_π_pos := hI.D_π_pos
      σNum_pos := hI.σNum_pos
      σDen_pos := hI.σDen_pos
      ε₀Num_pos := hI.ε₀Num_pos
      ε₀_le := hI.ε₀_le
      κDen_pos := hI.κDen_pos
      κ_ge1 := hI.κ_ge1
      D_f_pos := hI.D_f_pos
      piNum_pos := hI.piNum_pos
      piNum_sum := hI.piNum_sum
      arc_finite := hI.arc_finite
      fHat_centred_int := hI.fHat_centred_int
      comp_topo := fun e => ht.topo e
      actEdge_inj := filter_range_inj _
      actEdge_intra := fun idx => by
        have h1 := (filter_range_getElem_lt (fun e => decide (topo.2.2.getD e 0 = 1)) idx.isLt).2
        simp only [decide_eq_true_eq] at h1
        exact (ht.intra_iff ⟨(qolActEdges I.m topo.2.2)[idx.val], _⟩).mp h1
      actEdge_surj := fun e hsame => by
        have h1 : topo.2.2.getD e.val 0 = 1 := (ht.intra_iff e).mpr hsame
        exact filter_range_surj (fun e => decide (topo.2.2.getD e 0 = 1)) (by rw [h1]; rfl)
      actVert_inj := filter_range_inj _
      actVert_pos := fun i => by
        let actV := qolActVerts I.n (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc)
        let v : Fin I.n := ⟨actV[i.val], (filter_range_getElem_lt _ i.isLt).1⟩
        have h1 : 0 < (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc).getD v.val 0 := by
          have hmem := (filter_range_getElem_lt
            (fun u => decide (0 < (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc).getD u 0))
            i.isLt).2
          exact decide_eq_true_eq.mp hmem
        have hEq : (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc).getD v.val 0 = O.hCircOut v :=
          hhOut_eq v
        change 1 ≤ O.hCircOut v
        omega
      actVert_surj := fun v hpos => by
        have hEq := hhOut_eq v
        change 1 ≤ O.hCircOut v at hpos
        exact filter_range_surj _ (by simp only [decide_eq_true_eq]; omega)
      vertIdx_spec := fun i => by
        let pred := fun u => decide (0 < (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc).getD u 0)
        let actV := qolActVerts I.n (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc)
        have hlt : ∀ j < actV.length, actV.getD j 0 < I.n := fun j hj => by
          rw [List.getD_eq_getElem _ _ hj]
          exact (filter_range_getElem_lt pred hj).1
        have hinj : ∀ j1 j2, j1 < actV.length → j2 < actV.length →
            actV.getD j1 0 = actV.getD j2 0 → j1 = j2 := fun j1 j2 h1 h2 hEq => by
          rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hEq
          exact congrArg Fin.val
            (@filter_range_inj I.n pred ⟨j1, h1⟩ ⟨j2, h2⟩ (Fin.ext hEq))
        have hsp := qolVertIdxList_spec actV hlt hinj i.isLt
        rw [List.getD_eq_getElem _ _ i.isLt] at hsp
        exact hsp
      hCirc_pos := fun e hsame => hh.intra_bounds e hsame
      hCirc_zero := fun e hdiff => hh.inter_zero e hdiff
      hCirc_bal := hbal }

-- Exact agreement of every scalar in `qolBuildPrep I.toFlat topo hcirc` with `O := I.toOracleData`:

theorem qolBuildPrep_eq_oracle {I : QOLQuery} (hI : I.Valid) (topo : SccTopoOut) (hcirc : List ℕ) :
    let O := I.toOracleData topo hcirc
    let p := qolBuildPrep I.toFlat topo hcirc
    p.1.1.1 = O.mIn ∧ p.1.1.2.1 = O.nAct ∧ p.1.1.2.2 = O.hCircSum ∧
    p.1.2.1.1 = O.cMax ∧ p.1.2.1.2.1 = O.fMaxNum ∧ p.1.2.1.2.2 = O.Ureq ∧
    p.1.2.2.1.1 = O.Dw ∧ p.1.2.2.1.2.1 = O.Dℓ ∧ p.1.2.2.1.2.2.1 = O.qolU ∧
    p.1.2.2.1.2.2.2 = O.qolEps ∧ p.1.2.2.2.1 = O.boxM ∧ p.1.2.2.2.2.1 = O.scaleDℓ ∧
    p.1.2.2.2.2.2.1 = O.scaleDw ∧ p.1.2.2.2.2.2.2 = O.scaleDem := by
  intro O p
  have hhSum : rangeSum I.m (fun e => hcirc.getD e 0) = O.hCircSum := by
    rw [rangeSum_eq_fin_sum]; rfl
  have hcV : rangeMax I.n (fun v => I.toFlat.2.2.1.2.1.getD v 0) = Finset.univ.sup I.cVNum := by
    rw [rangeMax_eq_fin_sup]; refine Finset.sup_congr rfl fun v _ => ?_
    simp [QOLQuery.toFlat]
  have hcE : rangeMax I.m (fun e => I.toFlat.2.2.1.2.2.getD e 0) = Finset.univ.sup I.cENum := by
    rw [rangeMax_eq_fin_sup]; refine Finset.sup_congr rfl fun e _ => ?_
    simp [QOLQuery.toFlat]
  have hcMax : max (rangeMax I.n (fun v => I.toFlat.2.2.1.2.1.getD v 0))
      (rangeMax I.m (fun e => I.toFlat.2.2.1.2.2.getD e 0)) = O.cMax := by
    rw [hcV, hcE]; rfl
  have hfMax : rangeMax (I.n * I.k) (fun idx =>
      let q := I.toFlat.2.2.2.getD idx (0, 0); natAbsDiff q.1 q.2) = O.fMaxNum := by
    rw [rangeMax_eq_fin_sup]
    unfold QOLOracleData.fMaxNum
    have hk0 : 0 < I.k := hI.k_pos
    apply le_antisymm
    · refine Finset.sup_le fun idx _ => ?_
      have hdiv_lt : idx.val / I.k < I.n :=
        (Nat.div_lt_iff_lt_mul hk0).mpr idx.isLt
      have hmod_lt : idx.val % I.k < I.k := Nat.mod_lt _ hk0
      let v : Fin I.n := ⟨idx.val / I.k, hdiv_lt⟩
      let j : Fin I.k := ⟨idx.val % I.k, hmod_lt⟩
      have hidx_eq : v.val * I.k + j.val = idx.val := by
        dsimp only [v, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val I.k
      have hget : I.toFlat.2.2.2.getD idx.val (0, 0) = (I.fPos v j, I.fNeg v j) := by
        rw [← hidx_eq]; exact I.toFlat_fPairs_getD hI v j
      dsimp only; rw [hget, natAbsDiff_eq_int_natAbs]
      exact le_trans (Finset.le_sup (f := fun j' => (O.fNum v j').natAbs) (Finset.mem_univ j))
        (Finset.le_sup (f := fun v' => Finset.univ.sup fun j' => (O.fNum v' j').natAbs)
          (Finset.mem_univ v))
    · refine Finset.sup_le fun v _ => Finset.sup_le fun j _ => ?_
      have hjk : j.val < I.k := j.isLt
      have hlt : v.val * I.k + j.val < I.n * I.k := by
        have h1 : (v.val + 1) * I.k ≤ I.n * I.k := Nat.mul_le_mul_right I.k v.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      let idx : Fin (I.n * I.k) := ⟨v.val * I.k + j.val, hlt⟩
      have hget := I.toFlat_fPairs_getD hI v j
      have heq : (O.fNum v j).natAbs =
          let q := I.toFlat.2.2.2.getD idx.val (0, 0); natAbsDiff q.1 q.2 := by
        dsimp only [idx]; rw [hget, natAbsDiff_eq_int_natAbs]; rfl
      rw [heq]
      exact Finset.le_sup
        (f := fun idx : Fin (I.n * I.k) =>
          let q := I.toFlat.2.2.2.getD idx.val (0, 0); natAbsDiff q.1 q.2)
        (Finset.mem_univ idx)
  have hmIn : p.1.1.1 = O.mIn := rfl
  have hnAct : p.1.1.2.1 = O.nAct := rfl
  have hhSum' : rangeSum I.toFlat.1.1.2.1 (fun e => hcirc.getD e 0) = O.hCircSum := hhSum
  have hcMax' : max (rangeMax I.toFlat.1.1.1 (fun v => I.toFlat.2.2.1.2.1.getD v 0))
      (rangeMax I.toFlat.1.1.2.1 (fun e => I.toFlat.2.2.1.2.2.getD e 0)) = O.cMax := hcMax
  have hfMax' : rangeMax (I.toFlat.1.1.1 * I.toFlat.1.1.2.2) (fun idx =>
      let q := I.toFlat.2.2.2.getD idx (0, 0); natAbsDiff q.1 q.2) = O.fMaxNum := hfMax
  refine ⟨hmIn, hnAct, hhSum, hcMax, hfMax, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [p, qolBuildPrep] <;> simp only [hhSum', hcMax', hfMax'] <;> rfl

/-! ## 3. Exact `O(1)`-Per-Word `SqOverLin` Stream Emitter (`qolEmitSqStream`) -/

/-- Exact total word length of `Code.encode (Value := ℕ) d.sections` for any `SqOverLinData`. -/
def qolSqStreamLen (n m J K : ℕ) : ℕ :=
  17 + 3 * n + 12 * m + 2 * J + 4 * K

/-- Flat `twoWDwAt` matching `QOLOracleData.twoWDwAt`. -/
def qolFlatTwoWDw (x : QOLFlat) (mIn b : ℕ) : ℕ :=
  let n := x.1.1.1; let k := x.1.1.2.2
  let Dπ := x.1.2.1.2; let σN := x.1.2.2.1.1; let σD := x.1.2.2.1.2.1
  let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
  let κN := x.1.2.2.2.1; let κD := x.1.2.2.2.2.1
  let piNum := x.2.2.1.1
  let nPi := 2 * k * n
  let nEd := 2 * k * mIn
  if b < nPi then
    2 * piNum.getD ((b / 2) % n) 0 * (σN * εD * κN)
  else if b < nPi + nEd then
    2 * σD * (Dπ * εD * κN)
  else
    2 * εN * κD * (Dπ * σN)

/-- Flat `blockLoDℓ` matching `QOLOracleData.blockLoDℓ`. -/
def qolFlatBlockLoDℓ (x : QOLFlat) (p : QOLPrep) (b : ℕ) : ℕ :=
  let n := x.1.1.1; let k := x.1.1.2.2; let Uc := x.1.2.1.1
  let εN := x.1.2.2.1.2.2.1
  let mIn := p.1.1.1; let hSum := p.1.1.2.2; let Dℓ := p.1.2.2.1.2.1
  let actE := p.2.1.1; let hCirc := p.2.2.2.1
  let nPi := 2 * k * n; let nEd := 2 * k * mIn
  if b < nPi then Dℓ
  else if b < nPi + nEd then
    let e := actE.getD (((b - nPi) / 2) % mIn) 0
    2 * n * εN * hCirc.getD e 0
  else
    2 * εN * Uc * (hSum + 1)

/-- Flat `(tail, head)` endpoints of arc `a < qolM` matching `QOLOracleData.qolArcEndpoints`. -/
def qolFlatArcEnd (x : QOLFlat) (p : QOLPrep) (a : ℕ) (isHead : Bool) : ℕ :=
  let n := x.1.1.1; let k := x.1.1.2.2
  let tails := x.2.1.1; let heads := x.2.1.2
  let mIn := p.1.1.1; let nAct := p.1.1.2.1
  let actE := p.2.1.1; let vIdx := p.2.2.1
  let nPi := 2 * k * n; let nEd := 2 * k * mIn; let qK := 2 * k * (2 * n + mIn)
  let nVH := k * (n + 1); let nRes := 2 * nAct + 4
  let vFix0 := nVH + nRes
  let vEd0 := vFix0 + (nPi - 1)
  let vD0 := vEd0 + mIn * (2 * k - 1)
  if a < qK then
    if a < nPi then
      let q := a / 2; let dir := a % 2
      let j := q / n; let v := q % n
      let vh := j * (n + 1) + v; let rh := j * (n + 1) + n
      if isHead then (if dir = 0 then rh else vh) else (if dir = 0 then vh else rh)
    else if a < nPi + nEd then
      let off := a - nPi; let q := off / 2; let dir := off % 2
      let j := q / mIn; let idx := q % mIn
      let e := actE.getD idx 0
      let hu := j * (n + 1) + tails.getD e 0
      let hv := j * (n + 1) + heads.getD e 0
      if isHead then (if dir = 0 then hv else hu) else (if dir = 0 then hu else hv)
    else
      let off := a - (nPi + nEd); let q := off / 2; let dir := off % 2
      let j := q / n; let v := q % n
      let vh := j * (n + 1) + v; let rh := j * (n + 1) + n
      if isHead then (if dir = 0 then rh else vh) else (if dir = 0 then vh else rh)
  else if a < 2 * qK then
    let b := a - qK
    if b < nPi then
      if isHead then (if b + 1 = nPi then nVH + 1 else vFix0 + b)
      else (if b = 0 then nVH else vFix0 + (b - 1))
    else if b < nPi + nEd then
      let off := b - nPi; let q := off / 2; let dir := off % 2
      let j := q / mIn; let idx := q % mIn; let s := 2 * j + dir
      let e := actE.getD idx 0
      if isHead then
        if s + 1 = 2 * k then nVH + 4 + 2 * vIdx.getD (heads.getD e 0) 0
        else vEd0 + idx * (2 * k - 1) + s
      else
        if s = 0 then nVH + 4 + 2 * vIdx.getD (tails.getD e 0) 0 + 1
        else vEd0 + idx * (2 * k - 1) + (s - 1)
    else
      let off := b - (nPi + nEd); let q := off / 2; let dir := off % 2
      let j := q / n; let v0 := q % n; let s := 2 * j + dir
      if isHead then
        if s + 1 = 2 * k then nVH + 3 else vD0 + v0 * (2 * k - 1) + s
      else
        if s = 0 then nVH + 2 else vD0 + v0 * (2 * k - 1) + (s - 1)
  else
    let r := a - 2 * qK
    if r = 0 then (if isHead then nVH else nVH + 1)
    else if r = 1 then (if isHead then nVH + 3 else nVH + 2)
    else if r = 2 then (if isHead then nVH + 2 else nVH + 3)
    else
      let i := r - 3
      if isHead then nVH + 4 + 2 * i + 1 else nVH + 4 + 2 * i

/-- Flat nonnegative `(lower, upper, start)` word `which ∈ {0=lo, 1=hi, 2=st}` of arc `a < qolM`. -/
def qolFlatArcBound (x : QOLFlat) (p : QOLPrep) (a which : ℕ) : ℕ :=
  let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2; let Uc := x.1.2.1.1
  let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
  let piNum := x.2.2.1.1; let cV := x.2.2.1.2.1; let cE := x.2.2.1.2.2; let fP := x.2.2.2
  let mIn := p.1.1.1; let hSum := p.1.1.2.2; let cMax := p.1.2.1.1
  let Dℓ := p.1.2.2.1.2.1; let qU := p.1.2.2.1.2.2.1
  let boxM := p.1.2.2.2.1; let scDℓ := p.1.2.2.2.2.1; let scDem := p.1.2.2.2.2.2.2
  let actE := p.2.1.1; let actV := p.2.1.2
  let hCirc := p.2.2.2.1; let hOut := p.2.2.2.2
  let nPi := 2 * k * n; let nEd := 2 * k * mIn; let qK := 2 * k * (2 * n + mIn)
  let cInf := (m + 1) * (cMax + 1)
  if a < qK then
    if which = 0 then 0
    else if which = 1 then boxM * qU
    else if a < nPi then
      let q := a / 2; let dir := a % 2; let j := q / n; let v := q % n
      let fp := fP.getD (v * k + j) (0, 0)
      let pfPos := if fp.2 ≤ fp.1 then piNum.getD v 0 * (fp.1 - fp.2) * scDem else 0
      let pfNeg := if fp.1 ≤ fp.2 then piNum.getD v 0 * (fp.2 - fp.1) * scDem else 0
      qU + (if dir = 0 then pfPos else pfNeg)
    else qU
  else if a < 2 * qK then
    let b := a - qK
    if b < nPi then
      let vDℓ :=
        if which = 0 then Dℓ
        else if which = 1 then Dℓ + 4 * n * εN * Uc * (hSum + 1)
        else Dℓ + 2 * n * εN * Uc * (hSum + 1)
      vDℓ * scDℓ
    else if b < nPi + nEd then
      let e := actE.getD (((b - nPi) / 2) % mIn) 0
      let cRaw := cE.getD e 0
      let cFin := if cRaw = 0 then cInf else cRaw
      let vDℓ :=
        if which = 0 then 2 * n * εN * hCirc.getD e 0
        else if which = 1 then 2 * n * (8 * εD + εN) * (hSum + 1) * cFin
        else 8 * n * εD * hCirc.getD e 0
      vDℓ * scDℓ
    else
      let dLo := 2 * εN * Uc * (hSum + 1)
      let vDℓ :=
        if which = 0 then dLo
        else if which = 1 then Dℓ + dLo
        else 8 * εD * Uc * (hSum + 1) + dLo
      vDℓ * scDℓ
  else
    let r := a - 2 * qK
    if r = 0 then
      let vDℓ :=
        if which = 0 then Dℓ
        else if which = 1 then Dℓ + 4 * n * εN * Uc * (hSum + 1)
        else Dℓ + 2 * n * εN * Uc * (hSum + 1)
      vDℓ * scDℓ
    else if r = 1 then
      let sLo := 2 * n * εN * Uc * (hSum + 1)
      let vDℓ :=
        if which = 0 then sLo
        else if which = 1 then Dℓ + sLo
        else 8 * n * εD * Uc * (hSum + 1) + n * εN * Uc * (hSum + 1)
      vDℓ * scDℓ
    else if r = 2 then
      let vDℓ :=
        if which = 0 then Dℓ + 2 * n * εN * Uc * (hSum + 1)
        else if which = 1 then Dℓ + 4 * n * εN * Uc * (hSum + 1)
        else Dℓ + 3 * n * εN * Uc * (hSum + 1)
      vDℓ * scDℓ
    else
      let v := actV.getD (r - 3) 0
      let cRaw := cV.getD v 0
      let cFin := if cRaw = 0 then cInf else cRaw
      let vDℓ :=
        if which = 0 then 2 * n * εN * hOut.getD v 0
        else if which = 1 then 2 * n * (8 * εD + εN) * (hSum + 1) * cFin
        else 8 * n * εD * hOut.getD v 0
      vDℓ * scDℓ

/-- `O(1)`-time word `idx` of `Code.encode (Value := ℕ) (O.toSqOverLinData hO).sections`. -/
def qolEmitSqWord (z : QOLFlat × QOLPrep) (idx : ℕ) : ℕ :=
  let x := z.1; let p := z.2
  let n := x.1.1.1; let k := x.1.1.2.2; let Df := x.1.2.2.2.2.2
  let piNum := x.2.2.1.1; let fP := x.2.2.2
  let mIn := p.1.1.1; let nAct := p.1.1.2.1; let Ureq := p.1.2.1.2.2
  let qU := p.1.2.2.1.2.2.1; let qEps := p.1.2.2.1.2.2.2
  let scDw := p.1.2.2.2.2.2.1; let scDem := p.1.2.2.2.2.2.2
  let nPi := 2 * k * n; let qK := 2 * k * (2 * n + mIn)
  let qN := k * (n + 1) + (2 * nAct + 4) + (nPi - 1) + mIn * (2 * k - 1) + n * (2 * k - 1)
  let qM := 2 * qK + 3 + nAct
  let qJ := 2 * qK + 1
  let eEnd := 9 + 9 * qM
  let vEnd := eEnd + 1 + 3 * qN
  let gStart := vEnd + 5
  let gEnd := gStart + 3 * qM
  let blEnd := gEnd + 1 + 2 * qJ
  if idx < 9 then
    if idx = 0 then 7
    else if idx = 1 then 1
    else if idx = 2 then 5
    else if idx = 3 then qN
    else if idx = 4 then qM
    else if idx = 5 then qU
    else if idx = 6 then qEps
    else if idx = 7 then 1
    else qM
  else if idx < eEnd then
    let off := idx - 9; let a := off / 9; let r := off % 9
    if r = 0 then 8
    else if r = 1 then qolFlatArcEnd x p a false
    else if r = 2 then qolFlatArcEnd x p a true
    else if r = 3 then qolFlatArcBound x p a 0
    else if r = 5 then qolFlatArcBound x p a 1
    else if r = 7 then qolFlatArcBound x p a 2
    else 0
  else if idx < vEnd then
    if idx = eEnd then qN
    else
      let off := idx - (eEnd + 1); let w := off / 3; let r := off % 3
      if r = 0 then 2
      else if w < k * (n + 1) then
        let j := w / (n + 1); let v := w % (n + 1)
        if v < n then
          let fp := fP.getD (v * k + j) (0, 0)
          if r = 1 then
            if fp.1 ≤ fp.2 then piNum.getD v 0 * (fp.2 - fp.1) * scDem else 0
          else
            if fp.2 < fp.1 then piNum.getD v 0 * (fp.1 - fp.2) * scDem else 0
        else 0
      else 0
  else if idx < gStart then
    let r := idx - vEnd
    if r = 0 then 1
    else if r = 1 then 2
    else if r = 2 then qJ
    else if r = 3 then qK
    else qM
  else if idx < gEnd then
    let off := idx - gStart; let a := off / 3; let r := off % 3
    if r = 0 then 2
    else if r = 1 then (if a < 2 * qK then a else 2 * qK)
    else
      if a < qK then qU
      else if a < 2 * qK then qolFlatTwoWDw x mIn (a - qK) * scDw
      else 1
  else if idx < blEnd then
    if idx = gEnd then qJ
    else
      let off := idx - (gEnd + 1); let j := off / 2; let r := off % 2
      if r = 0 then 1
      else if j < qK then j
      else if j < 2 * qK then j - qK
      else 0
  else
    if idx = blEnd then qK
    else
      let off := idx - (blEnd + 1); let b := off / 4; let r := off % 4
      if r = 0 then 3
      else if r = 1 then b
      else if r = 2 then qK + b
      else qolFlatTwoWDw x mIn b * qolFlatBlockLoDℓ x p b * (Df * (Ureq + 1))

/-- Full stream emitted for `(x, p)`. -/
def qolEmitSqStream (z : QOLFlat × QOLPrep) : List ℕ :=
  let n := z.1.1.1.1; let k := z.1.1.1.2.2
  let mIn := z.2.1.1.1; let nAct := z.2.1.1.2.1
  let nPi := 2 * k * n; let qK := 2 * k * (2 * n + mIn)
  let qN := k * (n + 1) + (2 * nAct + 4) + (nPi - 1) + mIn * (2 * k - 1) + n * (2 * k - 1)
  let qM := 2 * qK + 3 + nAct
  let qJ := 2 * qK + 1
  (List.range (qolSqStreamLen qN qM qJ qK)).map (qolEmitSqWord z)

private theorem flatMap_ofFn_uniform_getD_len {k w : ℕ} (f : Fin k → List ℕ)
    (hw : ∀ i, (f i).length = w) (i : Fin k) :
    ((List.ofFn f).flatMap (fun r => r.length :: r)).getD (i.val * (w + 1)) 0 = w := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, hw 0, List.cons_append, List.getD_cons_zero]
    | succ i' =>
      simp only [Fin.val_succ]
      have hlen : ((f 0).length :: f 0).length = w + 1 := by simp [hw 0]
      have hge : ((f 0).length :: f 0).length ≤ (i'.val + 1) * (w + 1) := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ← List.getD_eq_getElem?_getD]
      have hsub : (i'.val + 1) * (w + 1) - ((f 0).length :: f 0).length = i'.val * (w + 1) := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      exact ih (fun j => f j.succ) (fun j => hw j.succ) i'

private theorem signed_nat_eq (v : ℕ) : NetData.signed (v : ℤ) = [v, 0] := by
  unfold NetData.signed
  have h1 : (-(v : ℤ)).toNat = 0 := Int.toNat_of_nonpos (by omega)
  rw [Int.toNat_natCast, h1]

private theorem signed_neg_diff (c a b : ℕ) :
    NetData.signed (-(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * (1 : ℤ))) =
      [if a ≤ b then c * (b - a) else 0, if b < a then c * (a - b) else 0] := by
  unfold NetData.signed
  by_cases h : a ≤ b
  · have hnn : (0 : ℤ) ≤ -(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1) := by
      have : (a : ℤ) - (b : ℤ) ≤ 0 := by omega
      nlinarith
    have hto : (-(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1)).toNat = c * (b - a) := by
      have heq : -(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1) = ((c * (b - a) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub h]; ring
      rw [heq, Int.toNat_natCast]
    have hneg0 : (- -(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1)).toNat = 0 :=
      Int.toNat_of_nonpos (by omega)
    rw [if_pos h, if_neg (by omega), hto, hneg0]
  · have hlt : b < a := by omega
    have hnp : -(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1) ≤ 0 := by
      have : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
      nlinarith
    have hpos0 : (-(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1)).toNat = 0 :=
      Int.toNat_of_nonpos hnp
    have hto : (- -(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1)).toNat = c * (a - b) := by
      have heq : - -(((c : ℤ) * ((a : ℤ) - (b : ℤ))) * 1) = ((c * (a - b) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hlt.le]; ring
      rw [heq, Int.toNat_natCast]
    rw [if_neg h, if_pos hlt, hpos0, hto]

private theorem qolFlatTwoWDw_eq {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    (b : Fin (I.toOracleData topo hcirc).qolK) :
    let O := I.toOracleData topo hcirc
    qolFlatTwoWDw I.toFlat O.mIn b.val = O.twoWDwAt (I.toOracleData_valid hI ht hh) b := by
  intro O
  unfold qolFlatTwoWDw QOLOracleData.twoWDwAt QOLOracleData.nPiArcs QOLOracleData.nEdgeArcs
  dsimp only [QOLQuery.toFlat, O, QOLQuery.toOracleData]
  split_ifs with h1 h2
  · have hv : (b.val / 2) % I.n < I.n := Nat.mod_lt _ (by have := hI.n_ge2; omega)
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]
  · rfl
  · rfl

private theorem qolFlatBlockLoDℓ_eq {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    (b : Fin (I.toOracleData topo hcirc).qolK) :
    let O := I.toOracleData topo hcirc
    let p := qolBuildPrep I.toFlat topo hcirc
    qolFlatBlockLoDℓ I.toFlat p b.val = O.blockLoDℓ (I.toOracleData_valid hI ht hh) b := by
  intro O p
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  unfold qolFlatBlockLoDℓ QOLOracleData.blockLoDℓ QOLOracleData.fixLoDℓ QOLOracleData.edgeLoDℓ
    QOLOracleData.dArcLoDℓ QOLOracleData.nPiArcs QOLOracleData.nEdgeArcs
  dsimp only [p, O] at hp ⊢
  rw [hp.1, hp.2.2.1, hp.2.2.2.2.2.2.2.1]
  dsimp only [QOLQuery.toFlat, QOLQuery.toOracleData, qolBuildPrep]
  split_ifs with h1 h2
  · rfl
  · have hm0 : 0 < (qolActEdges I.m topo.2.2).length := by
      by_contra h0; push Not at h0
      have hz : (qolActEdges I.m topo.2.2).length = 0 := by omega
      simp [hz] at h2; omega
    have hidx : ((b.val - 2 * I.k * I.n) / 2) % (qolActEdges I.m topo.2.2).length <
        (qolActEdges I.m topo.2.2).length := Nat.mod_lt _ hm0
    rw [List.getD_eq_getElem _ _ hidx]
  · rfl

private theorem qolFlatArcEnd_eq {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    (a : Fin (I.toOracleData topo hcirc).qolM) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let p := qolBuildPrep I.toFlat topo hcirc
    qolFlatArcEnd I.toFlat p a.val false = (O.qolArcEndpoints hO a).1.val ∧
    qolFlatArcEnd I.toFlat p a.val true = (O.qolArcEndpoints hO a).2.val := by
  intro O hO p
  have hm_eq : p.1.1.1 = O.mIn := rfl
  have hn_eq : p.1.1.2.1 = O.nAct := rfl
  have hIn_eq : I.toFlat.1.1.1 = O.n := rfl
  have hIk_eq : I.toFlat.1.1.2.2 = O.k := rfl
  have hK_eq : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + p.1.1.1) = O.qolK := rfl
  have hPi_eq : 2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 = O.nPiArcs := rfl
  have hEd_eq : 2 * I.toFlat.1.1.2.2 * p.1.1.1 = O.nEdgeArcs := rfl
  unfold qolFlatArcEnd QOLOracleData.qolArcEndpoints
  dsimp only
  rw [hK_eq, hPi_eq, hEd_eq]
  by_cases haH : a.val < O.qolK
  · rw [if_pos haH, if_pos haH, dif_pos haH]
    by_cases ha1 : a.val < O.nPiArcs
    · rw [if_pos ha1, if_pos ha1, dif_pos ha1]
      by_cases hdir : a.val % 2 = 0
      · simp only [hdir, ↓reduceIte, Bool.false_eq_true]; exact ⟨rfl, rfl⟩
      · simp only [hdir, ↓reduceIte, Bool.false_eq_true]; exact ⟨rfl, rfl⟩
    · rw [if_neg ha1, if_neg ha1, dif_neg ha1]
      by_cases ha2 : a.val < O.nPiArcs + O.nEdgeArcs
      · rw [if_pos ha2, if_pos ha2, dif_pos ha2]
        have hm0 : 0 < O.mIn := by
          by_contra h0; push Not at h0
          have hz : O.mIn = 0 := by omega
          unfold QOLOracleData.nEdgeArcs at ha2; rw [hz] at ha2; omega
        let idx : Fin O.mIn := ⟨((a.val - O.nPiArcs) / 2) % O.mIn, Nat.mod_lt _ hm0⟩
        have hact : p.2.1.1.getD (((a.val - O.nPiArcs) / 2) % p.1.1.1) 0 = (O.actEdge idx).val := by
          rw [hm_eq]
          change (qolActEdges I.m topo.2.2).getD idx.val 0 = (O.actEdge idx).val
          rw [List.getD_eq_getElem _ _ idx.isLt]; rfl
        have htl : I.toFlat.2.1.1.getD (O.actEdge idx).val 0 = (O.tail (O.actEdge idx)).val :=
          I.toFlat_graphSpec.tail_eq (O.actEdge idx)
        have hhd : I.toFlat.2.1.2.getD (O.actEdge idx).val 0 = (O.head (O.actEdge idx)).val :=
          I.toFlat_graphSpec.head_eq (O.actEdge idx)
        rw [hact, htl, hhd]
        by_cases hdir : (a.val - O.nPiArcs) % 2 = 0
        · simp only [hdir, ↓reduceIte, Bool.false_eq_true]; exact ⟨rfl, rfl⟩
        · simp only [hdir, ↓reduceIte, Bool.false_eq_true]; exact ⟨rfl, rfl⟩
      · rw [if_neg ha2, if_neg ha2, dif_neg ha2]
        by_cases hdir : (a.val - (O.nPiArcs + O.nEdgeArcs)) % 2 = 0
        · simp only [hdir, ↓reduceIte, Bool.false_eq_true]; exact ⟨rfl, rfl⟩
        · simp only [hdir, ↓reduceIte, Bool.false_eq_true]; exact ⟨rfl, rfl⟩
  · rw [if_neg haH, if_neg haH, dif_neg haH]
    by_cases haSub : a.val < 2 * O.qolK
    · rw [if_pos haSub, if_pos haSub, dif_pos haSub]
      by_cases hb1 : a.val - O.qolK < O.nPiArcs
      · rw [if_pos hb1, if_pos hb1, dif_pos hb1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor <;> split_ifs <;> rfl
      · rw [if_neg hb1, if_neg hb1, dif_neg hb1]
        by_cases hb2 : a.val - O.qolK < O.nPiArcs + O.nEdgeArcs
        · rw [if_pos hb2, if_pos hb2, dif_pos hb2]
          have hm0 : 0 < O.mIn := by
            by_contra h0; push Not at h0
            have hz : O.mIn = 0 := by omega
            unfold QOLOracleData.nEdgeArcs at hb2; rw [hz] at hb2; omega
          let idx : Fin O.mIn :=
            ⟨((a.val - O.qolK - O.nPiArcs) / 2) % O.mIn, Nat.mod_lt _ hm0⟩
          have hact : p.2.1.1.getD (((a.val - O.qolK - O.nPiArcs) / 2) % p.1.1.1) 0 =
              (O.actEdge idx).val := by
            rw [hm_eq]
            change (qolActEdges I.m topo.2.2).getD idx.val 0 = (O.actEdge idx).val
            rw [List.getD_eq_getElem _ _ idx.isLt]; rfl
          have htl : I.toFlat.2.1.1.getD (O.actEdge idx).val 0 = (O.tail (O.actEdge idx)).val :=
            I.toFlat_graphSpec.tail_eq (O.actEdge idx)
          have hhd : I.toFlat.2.1.2.getD (O.actEdge idx).val 0 = (O.head (O.actEdge idx)).val :=
            I.toFlat_graphSpec.head_eq (O.actEdge idx)
          rw [hact, htl, hhd, hm_eq, hn_eq, hIn_eq, hIk_eq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor <;> split_ifs <;> rfl
        · rw [if_neg hb2, if_neg hb2, dif_neg hb2]
          rw [hm_eq, hn_eq, hIn_eq, hIk_eq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor <;> split_ifs <;> rfl
    · rw [if_neg haSub, if_neg haSub, dif_neg haSub]
      by_cases hr0 : a.val - 2 * O.qolK = 0
      · rw [if_pos hr0, if_pos hr0, dif_pos hr0]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · rw [if_neg hr0, if_neg hr0, dif_neg hr0]
        by_cases hr1 : a.val - 2 * O.qolK = 1
        · rw [if_pos hr1, if_pos hr1, dif_pos hr1]
          simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
        · rw [if_neg hr1, if_neg hr1, dif_neg hr1]
          by_cases hr2 : a.val - 2 * O.qolK = 2
          · rw [if_pos hr2, if_pos hr2, dif_pos hr2]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
          · rw [if_neg hr2, if_neg hr2, dif_neg hr2]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩

private theorem qolFlatArcBound_eq {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    (a : Fin (I.toOracleData topo hcirc).qolM) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let p := qolBuildPrep I.toFlat topo hcirc
    ((qolFlatArcBound I.toFlat p a.val 0 : ℕ) : ℤ) = (O.qolBounds hO a).1 ∧
    ((qolFlatArcBound I.toFlat p a.val 1 : ℕ) : ℤ) = (O.qolBounds hO a).2.2 ∧
    ((qolFlatArcBound I.toFlat p a.val 2 : ℕ) : ℤ) = (O.qolBounds hO a).2.1 := by
  intro O hO p
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  have hm_eq : p.1.1.1 = O.mIn := hp.1
  have hhSum_eq : p.1.1.2.2 = O.hCircSum := hp.2.2.1
  have hcMax_eq : p.1.2.1.1 = O.cMax := hp.2.2.2.1
  have hDℓ_eq : p.1.2.2.1.2.1 = O.Dℓ := hp.2.2.2.2.2.2.2.1
  have hqU_eq : p.1.2.2.1.2.2.1 = O.qolU := hp.2.2.2.2.2.2.2.2.1
  have hboxM_eq : p.1.2.2.2.1 = O.boxM := hp.2.2.2.2.2.2.2.2.2.2.1
  have hscDℓ_eq : p.1.2.2.2.2.1 = O.scaleDℓ := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hscDem_eq : p.1.2.2.2.2.2.2 = O.scaleDem := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hK_eq : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
  have hPi_eq : 2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 = O.nPiArcs := rfl
  have hEd_eq : 2 * I.toFlat.1.1.2.2 * O.mIn = O.nEdgeArcs := rfl
  have hht : ∀ v : Fin I.n, p.2.2.2.2.getD v.val 0 = O.hCircOut v := fun v =>
    qolHCircOutList_getD I.bfDigraph I.toFlat_graphSpec.tail_eq v
  unfold qolFlatArcBound QOLOracleData.qolBounds
  dsimp only
  rw [hm_eq, hhSum_eq, hcMax_eq, hDℓ_eq, hqU_eq, hboxM_eq, hscDℓ_eq, hscDem_eq,
    hK_eq, hPi_eq, hEd_eq]
  by_cases haH : a.val < O.qolK
  · rw [if_pos haH, if_pos haH, if_pos haH, dif_pos haH]
    by_cases ha1 : a.val < O.nPiArcs
    · rw [dif_pos ha1]
      have hn0 : 0 < I.n := by have := hI.n_ge2; omega
      have hPi_val : O.nPiArcs = 2 * (I.k * I.n) := by
        unfold QOLOracleData.nPiArcs; change 2 * I.k * I.n = _; ring
      have hj : (a.val / 2) / I.n < I.k :=
        (Nat.div_lt_iff_lt_mul hn0).mpr (by rw [hPi_val] at ha1; omega)
      have hv : (a.val / 2) % I.n < I.n := Nat.mod_lt _ hn0
      let vf : Fin I.n := ⟨(a.val / 2) % I.n, hv⟩
      let jf : Fin I.k := ⟨(a.val / 2) / I.n, hj⟩
      have hfp := I.toFlat_fPairs_getD hI vf jf
      have hpi : I.toFlat.2.2.1.1.getD vf.val 0 = I.piNum vf := by
        unfold QOLQuery.toFlat; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [vf.isLt]), List.getElem_ofFn]
      refine ⟨by simp, by dsimp only; rw [if_neg (by decide), if_pos rfl]; push_cast; rfl, ?_⟩
      dsimp only
      rw [if_neg (by decide), if_neg (by decide), if_pos ha1]
      change ((O.qolU + if a.val % 2 = 0 then
          if (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2 ≤
              (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1 then
            I.toFlat.2.2.1.1.getD vf.val 0 *
              ((I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1 -
               (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2) * O.scaleDem else 0
        else
          if (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1 ≤
              (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2 then
            I.toFlat.2.2.1.1.getD vf.val 0 *
              ((I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2 -
               (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1) * O.scaleDem else 0
        : ℕ) : ℤ) =
        (O.qolU : ℤ) + if a.val % 2 = 0 then
          max 0 ((I.piNum vf : ℤ) * I.fNum vf jf * O.scaleDem)
        else max 0 (-((I.piNum vf : ℤ) * I.fNum vf jf * O.scaleDem))
      rw [hfp, hpi]; dsimp only [QOLQuery.fNum]
      by_cases hdir : a.val % 2 = 0
      · rw [if_pos hdir, if_pos hdir]
        by_cases hle : I.fNeg vf jf ≤ I.fPos vf jf
        · rw [if_pos hle]
          have hnn : (0 : ℤ) ≤ (I.piNum vf : ℤ) * ((I.fPos vf jf : ℤ) - I.fNeg vf jf) * O.scaleDem := by
            have : (0 : ℤ) ≤ (I.fPos vf jf : ℤ) - I.fNeg vf jf := by omega
            positivity
          rw [max_eq_right hnn, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]
        · rw [if_neg hle]
          have hnp : (I.piNum vf : ℤ) * ((I.fPos vf jf : ℤ) - I.fNeg vf jf) * O.scaleDem ≤ 0 := by
            have h1 : (I.fPos vf jf : ℤ) - I.fNeg vf jf ≤ 0 := by omega
            have h2 : (I.piNum vf : ℤ) * ((I.fPos vf jf : ℤ) - I.fNeg vf jf) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h1
            exact mul_nonpos_of_nonpos_of_nonneg h2 (Int.natCast_nonneg _)
          rw [max_eq_left hnp]; simp
      · rw [if_neg hdir, if_neg hdir]
        by_cases hle : I.fPos vf jf ≤ I.fNeg vf jf
        · rw [if_pos hle]
          have hnn : (0 : ℤ) ≤ -((I.piNum vf : ℤ) * ((I.fPos vf jf : ℤ) - I.fNeg vf jf) * O.scaleDem) := by
            have : (0 : ℤ) ≤ (I.fNeg vf jf : ℤ) - I.fPos vf jf := by omega
            have heq : -((I.piNum vf : ℤ) * ((I.fPos vf jf : ℤ) - I.fNeg vf jf) * O.scaleDem) =
                (I.piNum vf : ℤ) * ((I.fNeg vf jf : ℤ) - I.fPos vf jf) * O.scaleDem := by ring
            rw [heq]; positivity
          rw [max_eq_right hnn, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]; ring
        · rw [if_neg hle]
          have hnp : -((I.piNum vf : ℤ) * ((I.fPos vf jf : ℤ) - I.fNeg vf jf) * O.scaleDem) ≤ 0 := by
            have : (0 : ℤ) ≤ (I.fPos vf jf : ℤ) - I.fNeg vf jf := by omega
            have : (0 : ℤ) ≤ (I.piNum vf : ℤ) * ((I.fPos vf jf : ℤ) - I.fNeg vf jf) * O.scaleDem := by
              positivity
            omega
          rw [max_eq_left hnp]; simp
    · rw [dif_neg ha1]
      refine ⟨by simp,
        by dsimp only; rw [if_neg (by decide), if_pos rfl]; push_cast; rfl,
        by dsimp only; rw [if_neg (by decide), if_neg (by decide), if_neg ha1]⟩
  · rw [if_neg haH, if_neg haH, if_neg haH, dif_neg haH]
    by_cases haSub : a.val < 2 * O.qolK
    · rw [if_pos haSub, if_pos haSub, if_pos haSub, dif_pos haSub]
      by_cases hb1 : a.val - O.qolK < O.nPiArcs
      · rw [if_pos hb1, if_pos hb1, if_pos hb1, dif_pos hb1]
        refine ⟨by dsimp only; rw [if_pos rfl]; push_cast; rfl,
          by dsimp only; rw [if_neg (by decide), if_pos rfl]; push_cast; rfl,
          by dsimp only; rw [if_neg (by decide), if_neg (by decide)]; push_cast; rfl⟩
      · rw [if_neg hb1, if_neg hb1, if_neg hb1, dif_neg hb1]
        by_cases hb2 : a.val - O.qolK < O.nPiArcs + O.nEdgeArcs
        · rw [if_pos hb2, if_pos hb2, if_pos hb2, dif_pos hb2]
          have hm0 : 0 < O.mIn := by
            by_contra h0; push Not at h0
            have hz : O.mIn = 0 := by omega
            unfold QOLOracleData.nEdgeArcs at hb2; rw [hz] at hb2; omega
          let idx : Fin O.mIn :=
            ⟨((a.val - O.qolK - O.nPiArcs) / 2) % O.mIn, Nat.mod_lt _ hm0⟩
          have hact : p.2.1.1.getD (((a.val - O.qolK - O.nPiArcs) / 2) % O.mIn) 0 =
              (O.actEdge idx).val := by
            change (qolActEdges I.m topo.2.2).getD idx.val 0 = (O.actEdge idx).val
            rw [List.getD_eq_getElem _ _ idx.isLt]; rfl
          have hcE : I.toFlat.2.2.1.2.2.getD (O.actEdge idx).val 0 = O.cENum (O.actEdge idx) := by
            unfold QOLQuery.toFlat; dsimp only
            have he_lt : (O.actEdge idx).val < I.m := (O.actEdge idx).isLt
            rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact he_lt), List.getElem_ofFn]
            rfl
          dsimp only
          rw [hact]
          refine ⟨by rw [if_pos rfl]; push_cast; rfl, ?_,
            by rw [if_neg (by decide), if_neg (by decide)]; push_cast; rfl⟩
          rw [if_neg (by decide), if_pos rfl, hcE]
          unfold QOLOracleData.edgeHiDℓ QOLOracleData.cEFinNum
          by_cases h0 : O.cENum (O.actEdge idx) = 0
          · rw [if_pos h0, if_pos h0]; push_cast; rfl
          · rw [if_neg h0, if_neg h0]; push_cast; rfl
        · rw [if_neg hb2, if_neg hb2, if_neg hb2, dif_neg hb2]
          refine ⟨by dsimp only; rw [if_pos rfl]; push_cast; rfl,
            by dsimp only; rw [if_neg (by decide), if_pos rfl]; push_cast; rfl,
            by dsimp only; rw [if_neg (by decide), if_neg (by decide)]; push_cast; rfl⟩
    · rw [if_neg haSub, if_neg haSub, if_neg haSub, dif_neg haSub]
      by_cases hr0 : a.val - 2 * O.qolK = 0
      · rw [if_pos hr0, if_pos hr0, if_pos hr0, dif_pos hr0]
        refine ⟨by dsimp only; rw [if_pos rfl]; push_cast; rfl,
          by dsimp only; rw [if_neg (by decide), if_pos rfl]; push_cast; rfl,
          by dsimp only; rw [if_neg (by decide), if_neg (by decide)]; push_cast; rfl⟩
      · rw [if_neg hr0, if_neg hr0, if_neg hr0, dif_neg hr0]
        by_cases hr1 : a.val - 2 * O.qolK = 1
        · rw [if_pos hr1, if_pos hr1, if_pos hr1, dif_pos hr1]
          refine ⟨by dsimp only; rw [if_pos rfl]; push_cast; rfl,
            by dsimp only; rw [if_neg (by decide), if_pos rfl]; push_cast; rfl,
            by dsimp only; rw [if_neg (by decide), if_neg (by decide)]; push_cast; rfl⟩
        · rw [if_neg hr1, if_neg hr1, if_neg hr1, dif_neg hr1]
          by_cases hr2 : a.val - 2 * O.qolK = 2
          · rw [if_pos hr2, if_pos hr2, if_pos hr2, dif_pos hr2]
            refine ⟨by dsimp only; rw [if_pos rfl]; push_cast; rfl,
              by dsimp only; rw [if_neg (by decide), if_pos rfl]; push_cast; rfl,
              by dsimp only; rw [if_neg (by decide), if_neg (by decide)]; push_cast; rfl⟩
          · rw [if_neg hr2, if_neg hr2, if_neg hr2, dif_neg hr2]
            have hi : a.val - 2 * O.qolK - 3 < O.nAct := by
              have ha : a.val < O.qolM := a.isLt
              unfold QOLOracleData.qolM at ha; omega
            let iv : Fin O.nAct := ⟨a.val - 2 * O.qolK - 3, hi⟩
            let vf : Fin I.n := O.actVert iv
            have hactV : p.2.1.2.getD (a.val - 2 * O.qolK - 3) 0 = vf.val := by
              change (qolActVerts I.n (qolHCircOutList I.n I.m I.toFlat.2.1.1 hcirc)).getD
                iv.val 0 = vf.val
              rw [List.getD_eq_getElem _ _ hi]; rfl
            have hcV : I.toFlat.2.2.1.2.1.getD vf.val 0 = O.cVNum (O.actVert iv) := by
              unfold QOLQuery.toFlat; dsimp only
              rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact vf.isLt),
                List.getElem_ofFn]
              rfl
            have hout_eq := hht vf
            dsimp only
            rw [hactV]
            refine ⟨?_, ?_, ?_⟩
            · rw [if_pos rfl, hout_eq]; push_cast; rfl
            · rw [if_neg (by decide), if_pos rfl, hcV]
              unfold QOLOracleData.gateHiDℓ QOLOracleData.cVFinNum
              by_cases h0 : O.cVNum (O.actVert iv) = 0
              · rw [if_pos h0, if_pos h0]; push_cast; rfl
              · rw [if_neg h0, if_neg h0]; push_cast; rfl
            · rw [if_neg (by decide), if_neg (by decide), hout_eq]; push_cast; rfl

private theorem getD_append_right_eq {A B : List ℕ} {idx a : ℕ}
    (hA : A.length = a) (hge : a ≤ idx) :
    (A ++ B).getD idx 0 = B.getD (idx - a) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hA]; exact hge),
    hA, ← List.getD_eq_getElem?_getD]

private theorem getD_append_left_eq {A B : List ℕ} {idx : ℕ} (hlt : idx < A.length) :
    (A ++ B).getD idx 0 = A.getD idx 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]

private theorem qolEmitSqWord_segE {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    {idx : ℕ} (h1 : ¬ idx < 9) (h2 : idx < 9 + 9 * (I.toOracleData topo hcirc).qolM) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let d := O.toSqOverLinData hO
    qolEmitSqWord (I.toFlat, qolBuildPrep I.toFlat topo hcirc) idx =
      ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)).getD (idx - 9) 0 := by
  intro O hO d
  change idx < 9 + 9 * O.qolM at h2
  set p := qolBuildPrep I.toFlat topo hcirc
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  have hp_mIn : p.1.1.1 = O.mIn := hp.1
  have hp_nAct : p.1.1.2.1 = O.nAct := hp.2.1
  have hqK_f : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
  have hqM_f : 2 * O.qolK + 3 + O.nAct = O.qolM := rfl
  have ha_lt : (idx - 9) / 9 < d.m := by change (idx - 9) / 9 < O.qolM; omega
  let af : Fin d.m := ⟨(idx - 9) / 9, ha_lt⟩
  let r : ℕ := (idx - 9) % 9
  have hoff_eq : idx - 9 = af.val * 9 + r := by dsimp only [af, r]; omega
  have hend := qolFlatArcEnd_eq hI ht hh af
  have hbnd := qolFlatArcBound_eq hI ht hh af
  have hrow_len : ∀ e : Fin d.m, (d.edgeRow e).length = 8 := fun _ => by
    simp [NetData.edgeRow, NetData.signed]
  unfold qolEmitSqWord; dsimp only
  rw [hp_mIn, hp_nAct, hqK_f, hqM_f, if_neg h1, if_pos h2]
  have hr_eq : (idx - 9) % 9 = r := rfl
  have ha_eq : (idx - 9) / 9 = af.val := rfl
  rw [hr_eq, ha_eq]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by
    dsimp only [r]; omega
  rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · rw [hoff_eq, hr, show af.val * 9 + 0 = af.val * (8 + 1) by omega,
      flatMap_ofFn_uniform_getD_len d.edgeRow hrow_len af]
    simp
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 0 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 1 = af.val * (8 + 1) + 1 + 0 by omega, hget]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, NetData.edgeRow, d,
      QOLOracleData.toSqOverLinData, List.getD_cons_zero]
    exact hend.1
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 1 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 2 = af.val * (8 + 1) + 1 + 1 by omega, hget]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      NetData.edgeRow, d, QOLOracleData.toSqOverLinData, List.getD_cons_succ, List.getD_cons_zero]
    exact hend.2
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 2 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 3 = af.val * (8 + 1) + 1 + 2 by omega, hget]
    simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, NetData.edgeRow, d, QOLOracleData.toSqOverLinData]
    rw [← hbnd.1, signed_nat_eq]; rfl
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 3 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 4 = af.val * (8 + 1) + 1 + 3 by omega, hget]
    simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 5 by decide,
      show (4 : ℕ) ≠ 7 by decide, ↓reduceIte, NetData.edgeRow, d, QOLOracleData.toSqOverLinData]
    rw [← hbnd.1, signed_nat_eq]; rfl
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 4 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 5 = af.val * (8 + 1) + 1 + 4 by omega, hget]
    simp only [show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte,
      NetData.edgeRow, d, QOLOracleData.toSqOverLinData]
    rw [← hbnd.1, ← hbnd.2.1, signed_nat_eq, signed_nat_eq]; rfl
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 5 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 6 = af.val * (8 + 1) + 1 + 5 by omega, hget]
    simp only [show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
      show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 5 by decide,
      show (6 : ℕ) ≠ 7 by decide, ↓reduceIte, NetData.edgeRow, d, QOLOracleData.toSqOverLinData]
    rw [← hbnd.1, ← hbnd.2.1, signed_nat_eq, signed_nat_eq]; rfl
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 6 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 7 = af.val * (8 + 1) + 1 + 6 by omega, hget]
    simp only [show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
      show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 5 by decide,
      ↓reduceIte, NetData.edgeRow, d, QOLOracleData.toSqOverLinData]
    rw [← hbnd.1, ← hbnd.2.1, ← hbnd.2.2, signed_nat_eq, signed_nat_eq, signed_nat_eq]; rfl
  · have hget := flatMap_ofFn_uniform_getD d.edgeRow hrow_len af 7 (by decide)
    rw [hoff_eq, hr, show af.val * 9 + 8 = af.val * (8 + 1) + 1 + 7 by omega, hget]
    simp only [show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide,
      show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 5 by decide,
      show (8 : ℕ) ≠ 7 by decide, ↓reduceIte, NetData.edgeRow, d, QOLOracleData.toSqOverLinData]
    rw [← hbnd.1, ← hbnd.2.1, ← hbnd.2.2, signed_nat_eq, signed_nat_eq, signed_nat_eq]; rfl

private theorem qolEmitSqWord_segD {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    {idx : ℕ} (h1 : ¬ idx < 9)
    (h2 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM)
    (h3 : idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let d := O.toSqOverLinData hO
    qolEmitSqWord (I.toFlat, qolBuildPrep I.toFlat topo hcirc) idx =
      ([d.n] ++ (List.ofFn fun v : Fin d.n => NetData.signed (d.demand v)).flatMap
        (fun r => r.length :: r)).getD (idx - (9 + 9 * O.qolM)) 0 := by
  intro O hO d
  change ¬ idx < 9 + 9 * O.qolM at h2
  change idx < 9 + 9 * O.qolM + 1 + 3 * O.qolN at h3
  set p := qolBuildPrep I.toFlat topo hcirc
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  have hp_mIn : p.1.1.1 = O.mIn := hp.1
  have hp_nAct : p.1.1.2.1 = O.nAct := hp.2.1
  have hp_scDem : p.1.2.2.2.2.2.2 = O.scaleDem := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hqK_f : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
  have hqN_f : I.toFlat.1.1.2.2 * (I.toFlat.1.1.1 + 1) + (2 * O.nAct + 4) +
      (2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 - 1) + O.mIn * (2 * I.toFlat.1.1.2.2 - 1) +
      I.toFlat.1.1.1 * (2 * I.toFlat.1.1.2.2 - 1) = O.qolN := rfl
  have hqM_f : 2 * O.qolK + 3 + O.nAct = O.qolM := rfl
  have hIn_f : I.toFlat.1.1.1 = I.n := rfl
  have hIk_f : I.toFlat.1.1.2.2 = I.k := rfl
  unfold qolEmitSqWord; dsimp only
  rw [hp_mIn, hp_nAct, hp_scDem, hqK_f, hqN_f, hqM_f, if_neg h1, if_neg h2, if_pos h3]
  by_cases heq : idx = 9 + 9 * O.qolM
  · rw [if_pos heq, heq, Nat.sub_self, getD_append_left_eq (by simp)]; rfl
  · rw [if_neg heq, getD_append_right_eq (show ([d.n] : List ℕ).length = 1 from rfl) (by omega),
      show idx - (9 + 9 * O.qolM) - 1 = idx - (9 + 9 * O.qolM + 1) by omega]
    have hw_lt : (idx - (9 + 9 * O.qolM + 1)) / 3 < d.n := by
      change (idx - (9 + 9 * O.qolM + 1)) / 3 < O.qolN; omega
    let wf : Fin d.n := ⟨(idx - (9 + 9 * O.qolM + 1)) / 3, hw_lt⟩
    let r : ℕ := (idx - (9 + 9 * O.qolM + 1)) % 3
    have hoff_eq : idx - (9 + 9 * O.qolM + 1) = wf.val * 3 + r := by dsimp only [wf, r]; omega
    have hr_eq : (idx - (9 + 9 * O.qolM + 1)) % 3 = r := rfl
    have hw_eq : (idx - (9 + 9 * O.qolM + 1)) / 3 = wf.val := rfl
    rw [hr_eq, hw_eq]
    have hrow_len : ∀ w : Fin d.n, (NetData.signed (d.demand w)).length = 2 := fun _ => by
      simp [NetData.signed]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp only [r]; omega
    rcases hr_cases with hr | hr | hr
    · rw [hoff_eq, hr, show wf.val * 3 + 0 = wf.val * (2 + 1) by omega,
        flatMap_ofFn_uniform_getD_len _ hrow_len wf]
      simp
    · have hget := flatMap_ofFn_uniform_getD _ hrow_len wf 0 (by decide)
      rw [hoff_eq, hr, show wf.val * 3 + 1 = wf.val * (2 + 1) + 1 + 0 by omega, hget]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      dsimp only [d, QOLOracleData.toSqOverLinData, QOLOracleData.qolDemand, QOLOracleData.nVertsH]
      rw [hIn_f, hIk_f]
      by_cases hwH : wf.val < O.k * (O.n + 1)
      · have hwH' : wf.val < I.k * (I.n + 1) := hwH
        rw [dif_pos hwH, if_pos hwH']
        by_cases hv : wf.val % (O.n + 1) < O.n
        · have hv' : wf.val % (I.n + 1) < I.n := hv
          rw [dif_pos hv, if_pos hv']
          have hj : wf.val / (I.n + 1) < I.k :=
            (Nat.div_lt_iff_lt_mul (Nat.succ_pos I.n)).mpr hwH'
          let vf : Fin I.n := ⟨wf.val % (I.n + 1), hv'⟩
          let jf : Fin I.k := ⟨wf.val / (I.n + 1), hj⟩
          have hfp := I.toFlat_fPairs_getD hI vf jf
          have hpi : I.toFlat.2.2.1.1.getD vf.val 0 = I.piNum vf := by simp [QOLQuery.toFlat]
          have heq_int : -(((I.piNum vf : ℤ) * I.fNum vf jf) * (O.scaleDem : ℤ)) =
              -(((I.piNum vf * O.scaleDem : ℕ) : ℤ) *
                ((I.fPos vf jf : ℤ) - (I.fNeg vf jf : ℤ)) * 1) := by
            dsimp only [QOLQuery.fNum]; push_cast; ring
          change _ = (NetData.signed (-(((I.piNum vf : ℤ) * I.fNum vf jf) * (O.scaleDem : ℤ)))).getD 0 0
          rw [heq_int, signed_neg_diff]
          change (if (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1 ≤
              (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2 then
            I.toFlat.2.2.1.1.getD vf.val 0 *
              ((I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2 -
               (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1) * O.scaleDem else 0) =
            (if I.fPos vf jf ≤ I.fNeg vf jf then
              I.piNum vf * O.scaleDem * (I.fNeg vf jf - I.fPos vf jf) else 0)
          rw [hfp, hpi]; split_ifs <;> ring
        · have hv' : ¬ wf.val % (I.n + 1) < I.n := hv
          rw [dif_neg hv, if_neg hv']; rfl
      · have hwH' : ¬ wf.val < I.k * (I.n + 1) := hwH
        rw [dif_neg hwH, if_neg hwH']; rfl
    · have hget := flatMap_ofFn_uniform_getD _ hrow_len wf 1 (by decide)
      rw [hoff_eq, hr, show wf.val * 3 + 2 = wf.val * (2 + 1) + 1 + 1 by omega, hget]
      simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      dsimp only [d, QOLOracleData.toSqOverLinData, QOLOracleData.qolDemand, QOLOracleData.nVertsH]
      rw [hIn_f, hIk_f]
      by_cases hwH : wf.val < O.k * (O.n + 1)
      · have hwH' : wf.val < I.k * (I.n + 1) := hwH
        rw [dif_pos hwH, if_pos hwH']
        by_cases hv : wf.val % (O.n + 1) < O.n
        · have hv' : wf.val % (I.n + 1) < I.n := hv
          rw [dif_pos hv, if_pos hv']
          have hj : wf.val / (I.n + 1) < I.k :=
            (Nat.div_lt_iff_lt_mul (Nat.succ_pos I.n)).mpr hwH'
          let vf : Fin I.n := ⟨wf.val % (I.n + 1), hv'⟩
          let jf : Fin I.k := ⟨wf.val / (I.n + 1), hj⟩
          have hfp := I.toFlat_fPairs_getD hI vf jf
          have hpi : I.toFlat.2.2.1.1.getD vf.val 0 = I.piNum vf := by simp [QOLQuery.toFlat]
          have heq_int : -(((I.piNum vf : ℤ) * I.fNum vf jf) * (O.scaleDem : ℤ)) =
              -(((I.piNum vf * O.scaleDem : ℕ) : ℤ) *
                ((I.fPos vf jf : ℤ) - (I.fNeg vf jf : ℤ)) * 1) := by
            dsimp only [QOLQuery.fNum]; push_cast; ring
          change _ = (NetData.signed (-(((I.piNum vf : ℤ) * I.fNum vf jf) * (O.scaleDem : ℤ)))).getD 1 0
          rw [heq_int, signed_neg_diff]
          change (if (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2 <
              (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1 then
            I.toFlat.2.2.1.1.getD vf.val 0 *
              ((I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).1 -
               (I.toFlat.2.2.2.getD (vf.val * I.k + jf.val) (0, 0)).2) * O.scaleDem else 0) =
            (if I.fNeg vf jf < I.fPos vf jf then
              I.piNum vf * O.scaleDem * (I.fPos vf jf - I.fNeg vf jf) else 0)
          rw [hfp, hpi]; split_ifs <;> ring
        · have hv' : ¬ wf.val % (I.n + 1) < I.n := hv
          rw [dif_neg hv, if_neg hv']; rfl
      · have hwH' : ¬ wf.val < I.k * (I.n + 1) := hwH
        rw [dif_neg hwH, if_neg hwH']; rfl

private theorem qolEmitSqWord_segG {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    {idx : ℕ}
    (h1 : ¬ idx < 9)
    (h2 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM)
    (h3 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN)
    (h4 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5)
    (h5 : idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5 +
      3 * (I.toOracleData topo hcirc).qolM) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let d := O.toSqOverLinData hO
    let gStart := 9 + 9 * O.qolM + 1 + 3 * O.qolN + 5
    qolEmitSqWord (I.toFlat, qolBuildPrep I.toFlat topo hcirc) idx =
      ((List.ofFn fun a : Fin d.m => [(d.group a).val, d.coeff a]).flatMap
        (fun r => r.length :: r)).getD (idx - gStart) 0 := by
  intro O hO d gStart
  change ¬ idx < 9 + 9 * O.qolM at h2
  change ¬ idx < 9 + 9 * O.qolM + 1 + 3 * O.qolN at h3
  change ¬ idx < gStart at h4
  change idx < gStart + 3 * O.qolM at h5
  set p := qolBuildPrep I.toFlat topo hcirc
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  have hp_mIn : p.1.1.1 = O.mIn := hp.1
  have hp_nAct : p.1.1.2.1 = O.nAct := hp.2.1
  have hp_qU : p.1.2.2.1.2.2.1 = O.qolU := hp.2.2.2.2.2.2.2.2.1
  have hp_scDw : p.1.2.2.2.2.2.1 = O.scaleDw := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqK_f : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
  have hqN_f : I.toFlat.1.1.2.2 * (I.toFlat.1.1.1 + 1) + (2 * O.nAct + 4) +
      (2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 - 1) + O.mIn * (2 * I.toFlat.1.1.2.2 - 1) +
      I.toFlat.1.1.1 * (2 * I.toFlat.1.1.2.2 - 1) = O.qolN := rfl
  have hqM_f : 2 * O.qolK + 3 + O.nAct = O.qolM := rfl
  have ha_lt : (idx - gStart) / 3 < d.m := by change (idx - gStart) / 3 < O.qolM; omega
  let af : Fin d.m := ⟨(idx - gStart) / 3, ha_lt⟩
  let r : ℕ := (idx - gStart) % 3
  have hoff_eq : idx - gStart = af.val * 3 + r := by dsimp only [af, r]; omega
  unfold qolEmitSqWord; dsimp only
  rw [hp_mIn, hp_nAct, hp_qU, hp_scDw, hqK_f, hqN_f, hqM_f,
    if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
  have hr_eq : (idx - gStart) % 3 = r := rfl
  have ha_eq : (idx - gStart) / 3 = af.val := rfl
  change (if (idx - gStart) % 3 = 0 then 2
    else if (idx - gStart) % 3 = 1 then (if (idx - gStart) / 3 < 2 * O.qolK then (idx - gStart) / 3 else 2 * O.qolK)
    else if (idx - gStart) / 3 < O.qolK then O.qolU
      else if (idx - gStart) / 3 < 2 * O.qolK then qolFlatTwoWDw I.toFlat O.mIn ((idx - gStart) / 3 - O.qolK) * O.scaleDw
      else 1) = _
  rw [hr_eq, ha_eq]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp only [r]; omega
  let fG : Fin d.m → List ℕ := fun a => [(d.group a).val, d.coeff a]
  have hfG : ∀ a : Fin d.m, (fG a).length = 2 := fun _ => rfl
  change _ = ((List.ofFn fG).flatMap (fun r => r.length :: r)).getD (idx - gStart) 0
  rcases hr_cases with hr | hr | hr
  · rw [hoff_eq, hr, show af.val * 3 + 0 = af.val * (2 + 1) by omega,
      flatMap_ofFn_uniform_getD_len fG hfG af]
    simp
  · have hget := flatMap_ofFn_uniform_getD fG hfG af 0 (by decide)
    rw [hoff_eq, hr, show af.val * 3 + 1 = af.val * (2 + 1) + 1 + 0 by omega, hget]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, fG, List.getD_cons_zero]
    dsimp only [d, QOLOracleData.toSqOverLinData]
    split_ifs <;> first | rfl | omega
  · have hget := flatMap_ofFn_uniform_getD fG hfG af 1 (by decide)
    rw [hoff_eq, hr, show af.val * 3 + 2 = af.val * (2 + 1) + 1 + 1 by omega, hget]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      fG, List.getD_cons_succ, List.getD_cons_zero]
    dsimp only [d, QOLOracleData.toSqOverLinData]
    split_ifs with ha1 ha2
    · rfl
    · have hsub_lt : af.val - O.qolK < (I.toOracleData topo hcirc).qolK := by
        change af.val - O.qolK < O.qolK; omega
      have htw : qolFlatTwoWDw I.toFlat O.mIn (af.val - O.qolK) =
          O.twoWDwAt hO ⟨af.val - O.qolK, hsub_lt⟩ :=
        qolFlatTwoWDw_eq hI ht hh ⟨af.val - O.qolK, hsub_lt⟩
      rw [htw]
    · rfl

private theorem qolEmitSqWord_segBl {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    {idx : ℕ}
    (h1 : ¬ idx < 9)
    (h2 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM)
    (h3 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN)
    (h4 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5)
    (h5 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5 +
      3 * (I.toOracleData topo hcirc).qolM)
    (h6 : idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5 +
      3 * (I.toOracleData topo hcirc).qolM + 1 + 2 * (I.toOracleData topo hcirc).qolJ) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let d := O.toSqOverLinData hO
    let gEnd := 9 + 9 * O.qolM + 1 + 3 * O.qolN + 5 + 3 * O.qolM
    qolEmitSqWord (I.toFlat, qolBuildPrep I.toFlat topo hcirc) idx =
      ([d.J] ++ (List.ofFn fun j : Fin d.J => [(d.block j).val]).flatMap
        (fun r => r.length :: r)).getD (idx - gEnd) 0 := by
  intro O hO d gEnd
  change ¬ idx < 9 + 9 * O.qolM at h2
  change ¬ idx < 9 + 9 * O.qolM + 1 + 3 * O.qolN at h3
  change ¬ idx < 9 + 9 * O.qolM + 1 + 3 * O.qolN + 5 at h4
  change ¬ idx < gEnd at h5
  change idx < gEnd + 1 + 2 * O.qolJ at h6
  set p := qolBuildPrep I.toFlat topo hcirc
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  have hp_mIn : p.1.1.1 = O.mIn := hp.1
  have hp_nAct : p.1.1.2.1 = O.nAct := hp.2.1
  have hqK_f : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
  have hqN_f : I.toFlat.1.1.2.2 * (I.toFlat.1.1.1 + 1) + (2 * O.nAct + 4) +
      (2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 - 1) + O.mIn * (2 * I.toFlat.1.1.2.2 - 1) +
      I.toFlat.1.1.1 * (2 * I.toFlat.1.1.2.2 - 1) = O.qolN := rfl
  have hqM_f : 2 * O.qolK + 3 + O.nAct = O.qolM := rfl
  have hqJ_f : 2 * O.qolK + 1 = O.qolJ := rfl
  unfold qolEmitSqWord; dsimp only
  rw [hp_mIn, hp_nAct, hqK_f, hqN_f, hqM_f, hqJ_f,
    if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
  by_cases heq : idx = gEnd
  · change (if idx = gEnd then O.qolJ else _) = _
    rw [if_pos heq, heq, Nat.sub_self, getD_append_left_eq (by simp)]; rfl
  · change (if idx = gEnd then O.qolJ else
      if (idx - (gEnd + 1)) % 2 = 0 then 1
      else if (idx - (gEnd + 1)) / 2 < O.qolK then (idx - (gEnd + 1)) / 2
      else if (idx - (gEnd + 1)) / 2 < 2 * O.qolK then (idx - (gEnd + 1)) / 2 - O.qolK
      else 0) = _
    rw [if_neg heq, getD_append_right_eq (show ([d.J] : List ℕ).length = 1 from rfl) (by omega),
      show idx - gEnd - 1 = idx - (gEnd + 1) by omega]
    have hj_lt : (idx - (gEnd + 1)) / 2 < d.J := by change (idx - (gEnd + 1)) / 2 < O.qolJ; omega
    let jf : Fin d.J := ⟨(idx - (gEnd + 1)) / 2, hj_lt⟩
    let r : ℕ := (idx - (gEnd + 1)) % 2
    have hoff_eq : idx - (gEnd + 1) = jf.val * 2 + r := by dsimp only [jf, r]; omega
    have hr_eq : (idx - (gEnd + 1)) % 2 = r := rfl
    have hj_eq : (idx - (gEnd + 1)) / 2 = jf.val := rfl
    rw [hr_eq, hj_eq]
    have hr_cases : r = 0 ∨ r = 1 := by dsimp only [r]; omega
    let fBl : Fin d.J → List ℕ := fun j => [(d.block j).val]
    have hfBl : ∀ j : Fin d.J, (fBl j).length = 1 := fun _ => rfl
    change _ = ((List.ofFn fBl).flatMap (fun r => r.length :: r)).getD (idx - (gEnd + 1)) 0
    rcases hr_cases with hr | hr
    · rw [hoff_eq, hr, show jf.val * 2 + 0 = jf.val * (1 + 1) by omega,
        flatMap_ofFn_uniform_getD_len fBl hfBl jf]
      simp
    · have hget := flatMap_ofFn_uniform_getD fBl hfBl jf 0 (by decide)
      rw [hoff_eq, hr, show jf.val * 2 + 1 = jf.val * (1 + 1) + 1 + 0 by omega, hget]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, fBl, List.getD_cons_zero]
      dsimp only [d, QOLOracleData.toSqOverLinData]
      split_ifs <;> rfl

private theorem qolEmitSqWord_segBp {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    {idx : ℕ}
    (h1 : ¬ idx < 9)
    (h2 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM)
    (h3 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN)
    (h4 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5)
    (h5 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5 +
      3 * (I.toOracleData topo hcirc).qolM)
    (h6 : ¬ idx < 9 + 9 * (I.toOracleData topo hcirc).qolM + 1 + 3 * (I.toOracleData topo hcirc).qolN + 5 +
      3 * (I.toOracleData topo hcirc).qolM + 1 + 2 * (I.toOracleData topo hcirc).qolJ)
    (hilt : idx < qolSqStreamLen (I.toOracleData topo hcirc).qolN (I.toOracleData topo hcirc).qolM
      (I.toOracleData topo hcirc).qolJ (I.toOracleData topo hcirc).qolK) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let d := O.toSqOverLinData hO
    let blEnd := 9 + 9 * O.qolM + 1 + 3 * O.qolN + 5 + 3 * O.qolM + 1 + 2 * O.qolJ
    qolEmitSqWord (I.toFlat, qolBuildPrep I.toFlat topo hcirc) idx =
      ([d.K] ++ (List.ofFn fun B : Fin d.K =>
        [(d.numGroup B).val, (d.denGroup B).val, d.offset B]).flatMap
        (fun r => r.length :: r)).getD (idx - blEnd) 0 := by
  intro O hO d blEnd
  change ¬ idx < 9 + 9 * O.qolM at h2
  change ¬ idx < 9 + 9 * O.qolM + 1 + 3 * O.qolN at h3
  change ¬ idx < 9 + 9 * O.qolM + 1 + 3 * O.qolN + 5 at h4
  change ¬ idx < 9 + 9 * O.qolM + 1 + 3 * O.qolN + 5 + 3 * O.qolM at h5
  change ¬ idx < blEnd at h6
  change idx < qolSqStreamLen O.qolN O.qolM O.qolJ O.qolK at hilt
  set p := qolBuildPrep I.toFlat topo hcirc
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  have hp_mIn : p.1.1.1 = O.mIn := hp.1
  have hp_nAct : p.1.1.2.1 = O.nAct := hp.2.1
  have hp_Ureq : p.1.2.1.2.2 = O.Ureq := hp.2.2.2.2.2.1
  have hqK_f : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
  have hqN_f : I.toFlat.1.1.2.2 * (I.toFlat.1.1.1 + 1) + (2 * O.nAct + 4) +
      (2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 - 1) + O.mIn * (2 * I.toFlat.1.1.2.2 - 1) +
      I.toFlat.1.1.1 * (2 * I.toFlat.1.1.2.2 - 1) = O.qolN := rfl
  have hqM_f : 2 * O.qolK + 3 + O.nAct = O.qolM := rfl
  have hqJ_f : 2 * O.qolK + 1 = O.qolJ := rfl
  unfold qolEmitSqWord; dsimp only
  rw [hp_mIn, hp_nAct, hp_Ureq, hqK_f, hqN_f, hqM_f, hqJ_f,
    if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
  by_cases heq : idx = blEnd
  · change (if idx = blEnd then O.qolK else _) = _
    rw [if_pos heq, heq, Nat.sub_self, getD_append_left_eq (by simp)]; rfl
  · change (if idx = blEnd then O.qolK else
      if (idx - (blEnd + 1)) % 4 = 0 then 3
      else if (idx - (blEnd + 1)) % 4 = 1 then (idx - (blEnd + 1)) / 4
      else if (idx - (blEnd + 1)) % 4 = 2 then O.qolK + (idx - (blEnd + 1)) / 4
      else qolFlatTwoWDw I.toFlat O.mIn ((idx - (blEnd + 1)) / 4) *
        qolFlatBlockLoDℓ I.toFlat p ((idx - (blEnd + 1)) / 4) * (I.D_f * (O.Ureq + 1))) = _
    rw [if_neg heq, getD_append_right_eq (show ([d.K] : List ℕ).length = 1 from rfl) (by omega),
      show idx - blEnd - 1 = idx - (blEnd + 1) by omega]
    have hb_lt : (idx - (blEnd + 1)) / 4 < d.K := by
      change (idx - (blEnd + 1)) / 4 < O.qolK; unfold qolSqStreamLen at hilt; omega
    let bf : Fin d.K := ⟨(idx - (blEnd + 1)) / 4, hb_lt⟩
    let r : ℕ := (idx - (blEnd + 1)) % 4
    have hoff_eq : idx - (blEnd + 1) = bf.val * 4 + r := by dsimp only [bf, r]; omega
    have hr_eq : (idx - (blEnd + 1)) % 4 = r := rfl
    have hb_eq : (idx - (blEnd + 1)) / 4 = bf.val := rfl
    rw [hr_eq, hb_eq]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by dsimp only [r]; omega
    let fBp : Fin d.K → List ℕ := fun B => [(d.numGroup B).val, (d.denGroup B).val, d.offset B]
    have hfBp : ∀ B : Fin d.K, (fBp B).length = 3 := fun _ => rfl
    change _ = ((List.ofFn fBp).flatMap (fun r => r.length :: r)).getD (idx - (blEnd + 1)) 0
    rcases hr_cases with hr | hr | hr | hr
    · rw [hoff_eq, hr, show bf.val * 4 + 0 = bf.val * (3 + 1) by omega,
        flatMap_ofFn_uniform_getD_len fBp hfBp bf]
      simp
    · have hget := flatMap_ofFn_uniform_getD fBp hfBp bf 0 (by decide)
      rw [hoff_eq, hr, show bf.val * 4 + 1 = bf.val * (3 + 1) + 1 + 0 by omega, hget]
      simp [fBp, d, QOLOracleData.toSqOverLinData]
    · have hget := flatMap_ofFn_uniform_getD fBp hfBp bf 1 (by decide)
      rw [hoff_eq, hr, show bf.val * 4 + 2 = bf.val * (3 + 1) + 1 + 1 by omega, hget]
      simp [fBp, d, QOLOracleData.toSqOverLinData]
    · have hget := flatMap_ofFn_uniform_getD fBp hfBp bf 2 (by decide)
      rw [hoff_eq, hr, show bf.val * 4 + 3 = bf.val * (3 + 1) + 1 + 2 by omega, hget]
      simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, fBp, List.getD_cons_succ, List.getD_cons_zero]
      have htw : qolFlatTwoWDw I.toFlat O.mIn bf.val = O.twoWDwAt hO bf :=
        qolFlatTwoWDw_eq hI ht hh bf
      have hlo : qolFlatBlockLoDℓ I.toFlat p bf.val = O.blockLoDℓ hO bf :=
        qolFlatBlockLoDℓ_eq hI ht hh bf
      rw [htw, hlo]; rfl

/-- Exact stream equality: `qolEmitSqStream (I.toFlat, qolBuildPrep I.toFlat topo hcirc)` equals
`Code.encode (Value := ℕ) (O.toSqOverLinData hO).sections` bit-for-bit! -/
theorem qolEmitSqStream_eq {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    qolEmitSqStream (I.toFlat, qolBuildPrep I.toFlat topo hcirc) =
      Formalgo.Code.encode (Value := ℕ) (O.toSqOverLinData hO).sections := by
  intro O hO
  set d := O.toSqOverLinData hO
  set p := qolBuildPrep I.toFlat topo hcirc
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  have hN_eq : d.n = O.qolN := rfl
  have hM_eq : d.m = O.qolM := rfl
  have hJ_eq : d.J = O.qolJ := rfl
  have hK_eq : d.K = O.qolK := rfl
  let segE := (List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)
  let segD := (List.ofFn fun v : Fin d.n => NetData.signed (d.demand v)).flatMap
    (fun r => r.length :: r)
  let segG := (List.ofFn fun a : Fin d.m => [(d.group a).val, d.coeff a]).flatMap
    (fun r => r.length :: r)
  let segBl := (List.ofFn fun j : Fin d.J => [(d.block j).val]).flatMap
    (fun r => r.length :: r)
  let segBp := (List.ofFn fun B : Fin d.K =>
    [(d.numGroup B).val, (d.denGroup B).val, d.offset B]).flatMap (fun r => r.length :: r)
  have hlenE : segE.length = 9 * O.qolM := by
    have := flatMap_ofFn_uniform_length (w := 8) d.edgeRow
      (fun _ => by simp [NetData.edgeRow, NetData.signed])
    change segE.length = d.m * 9 at this; rw [hM_eq] at this; omega
  have hlenD : segD.length = 3 * O.qolN := by
    have := flatMap_ofFn_uniform_length (w := 2) (fun v : Fin d.n => NetData.signed (d.demand v))
      (fun _ => by simp [NetData.signed])
    change segD.length = d.n * 3 at this; rw [hN_eq] at this; omega
  have hlenG : segG.length = 3 * O.qolM := by
    have := flatMap_ofFn_uniform_length (w := 2)
      (fun a : Fin d.m => [(d.group a).val, d.coeff a]) (fun _ => rfl)
    change segG.length = d.m * 3 at this; rw [hM_eq] at this; omega
  have hlenBl : segBl.length = 2 * O.qolJ := by
    have := flatMap_ofFn_uniform_length (w := 1)
      (fun j : Fin d.J => [(d.block j).val]) (fun _ => rfl)
    change segBl.length = d.J * 2 at this; rw [hJ_eq] at this; omega
  have hlenBp : segBp.length = 4 * O.qolK := by
    have := flatMap_ofFn_uniform_length (w := 3)
      (fun B : Fin d.K => [(d.numGroup B).val, (d.denGroup B).val, d.offset B]) (fun _ => rfl)
    change segBp.length = d.K * 4 at this; rw [hK_eq] at this; omega
  have hflat : Formalgo.Code.encode (Value := ℕ) d.sections =
      [7, 1, 5, d.n, d.m, d.U, d.eps, 1, d.m] ++
      (segE ++ (([d.n] ++ segD) ++
      ([1, 2, d.J, d.K, d.m] ++ (segG ++ (([d.J] ++ segBl) ++ ([d.K] ++ segBp)))))) := by
    rw [code_encode_sections]
    unfold SqOverLinData.sections NetData.sections encodeSec
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append]
    rfl
  rw [hflat]
  have hL1 : ([7, 1, 5, d.n, d.m, d.U, d.eps, 1, d.m] : List ℕ).length = 9 := rfl
  have hL1D : ([d.n] ++ segD).length = 1 + 3 * O.qolN := by simp [hlenD]; omega
  have hLmid : ([1, 2, d.J, d.K, d.m] : List ℕ).length = 5 := rfl
  have hL1Bl : ([d.J] ++ segBl).length = 1 + 2 * O.qolJ := by simp [hlenBl]; omega
  have hL1Bp : ([d.K] ++ segBp).length = 1 + 4 * O.qolK := by simp [hlenBp]; omega
  have htot : ([7, 1, 5, d.n, d.m, d.U, d.eps, 1, d.m] ++
      (segE ++ (([d.n] ++ segD) ++
      ([1, 2, d.J, d.K, d.m] ++ (segG ++ (([d.J] ++ segBl) ++ ([d.K] ++ segBp))))))).length =
      qolSqStreamLen O.qolN O.qolM O.qolJ O.qolK := by
    simp only [List.length_append, hL1, hlenE, hL1D, hLmid, hlenG, hL1Bl, hL1Bp]
    unfold qolSqStreamLen; omega
  apply List.ext_getElem
  · rw [htot]; unfold qolEmitSqStream; simp [p, O, QOLOracleData.qolN, QOLOracleData.qolM,
      QOLOracleData.qolJ, QOLOracleData.qolK, QOLOracleData.nVertsH, QOLOracleData.nVertsResOrig,
      QOLOracleData.nPiArcs, QOLQuery.toOracleData, qolBuildPrep, QOLQuery.toFlat]
  · intro idx hi1 hi2
    have hilt : idx < qolSqStreamLen O.qolN O.qolM O.qolJ O.qolK := by rw [← htot]; exact hi2
    have hgetL : (qolEmitSqStream (I.toFlat, p))[idx]'hi1 = qolEmitSqWord (I.toFlat, p) idx := by
      unfold qolEmitSqStream; simp
    rw [hgetL, ← List.getD_eq_getElem _ 0 hi2]
    set eEnd := 9 + 9 * O.qolM
    set vEnd := eEnd + 1 + 3 * O.qolN
    set gStart := vEnd + 5
    set gEnd := gStart + 3 * O.qolM
    set blEnd := gEnd + 1 + 2 * O.qolJ
    by_cases h1 : idx < 9
    · rw [getD_append_left_eq (by rw [hL1]; exact h1)]
      have hp_mIn : p.1.1.1 = O.mIn := hp.1
      have hp_nAct : p.1.1.2.1 = O.nAct := hp.2.1
      have hp_qU : p.1.2.2.1.2.2.1 = O.qolU := hp.2.2.2.2.2.2.2.2.1
      have hp_qEps : p.1.2.2.1.2.2.2 = O.qolEps := hp.2.2.2.2.2.2.2.2.2.1
      have hqK_f : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
      have hqN_f : I.toFlat.1.1.2.2 * (I.toFlat.1.1.1 + 1) + (2 * O.nAct + 4) +
          (2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 - 1) + O.mIn * (2 * I.toFlat.1.1.2.2 - 1) +
          I.toFlat.1.1.1 * (2 * I.toFlat.1.1.2.2 - 1) = O.qolN := rfl
      have hqM_f : 2 * O.qolK + 3 + O.nAct = O.qolM := rfl
      unfold qolEmitSqWord; dsimp only
      rw [hp_mIn, hp_nAct, hp_qU, hp_qEps, hqK_f, hqN_f, hqM_f, if_pos h1]
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [getD_append_right_eq hL1 (by omega)]
      by_cases h2 : idx < eEnd
      · rw [getD_append_left_eq (by rw [hlenE]; omega)]
        exact qolEmitSqWord_segE hI ht hh h1 h2
      · rw [getD_append_right_eq hlenE (by omega), show idx - 9 - 9 * O.qolM = idx - eEnd by omega]
        by_cases h3 : idx < vEnd
        · rw [getD_append_left_eq (by rw [hL1D]; omega)]
          exact qolEmitSqWord_segD hI ht hh h1 h2 h3
        · rw [getD_append_right_eq hL1D (by omega),
            show idx - eEnd - (1 + 3 * O.qolN) = idx - vEnd by omega]
          by_cases h4 : idx < gStart
          · rw [getD_append_left_eq (by rw [hLmid]; omega)]
            have hp_mIn : p.1.1.1 = O.mIn := hp.1
            have hp_nAct : p.1.1.2.1 = O.nAct := hp.2.1
            have hqK_f : 2 * I.toFlat.1.1.2.2 * (2 * I.toFlat.1.1.1 + O.mIn) = O.qolK := rfl
            have hqN_f : I.toFlat.1.1.2.2 * (I.toFlat.1.1.1 + 1) + (2 * O.nAct + 4) +
                (2 * I.toFlat.1.1.2.2 * I.toFlat.1.1.1 - 1) + O.mIn * (2 * I.toFlat.1.1.2.2 - 1) +
                I.toFlat.1.1.1 * (2 * I.toFlat.1.1.2.2 - 1) = O.qolN := rfl
            have hqM_f : 2 * O.qolK + 3 + O.nAct = O.qolM := rfl
            have hqJ_f : 2 * O.qolK + 1 = O.qolJ := rfl
            have heEnd_f : 9 + 9 * O.qolM = eEnd := rfl
            have hvEnd_f : eEnd + 1 + 3 * O.qolN = vEnd := rfl
            have hgStart_f : vEnd + 5 = gStart := rfl
            unfold qolEmitSqWord; dsimp only
            rw [hp_mIn, hp_nAct, hqK_f, hqN_f, hqM_f, hqJ_f, heEnd_f, hvEnd_f, hgStart_f,
              if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            have : idx - vEnd = 0 ∨ idx - vEnd = 1 ∨ idx - vEnd = 2 ∨
                idx - vEnd = 3 ∨ idx - vEnd = 4 := by omega
            rcases this with hr | hr | hr | hr | hr <;> simp [hr, d, QOLOracleData.toSqOverLinData]
          · rw [getD_append_right_eq hLmid (by omega),
              show idx - vEnd - 5 = idx - gStart by omega]
            by_cases h5 : idx < gEnd
            · rw [getD_append_left_eq (by rw [hlenG]; omega)]
              exact qolEmitSqWord_segG hI ht hh h1 h2 h3 h4 h5
            · rw [getD_append_right_eq hlenG (by omega),
                show idx - gStart - 3 * O.qolM = idx - gEnd by omega]
              by_cases h6 : idx < blEnd
              · rw [getD_append_left_eq (by rw [hL1Bl]; omega)]
                exact qolEmitSqWord_segBl hI ht hh h1 h2 h3 h4 h5 h6
              · rw [getD_append_right_eq hL1Bl (by omega),
                  show idx - gEnd - (1 + 2 * O.qolJ) = idx - blEnd by omega]
                exact qolEmitSqWord_segBp hI ht hh h1 h2 h3 h4 h5 h6 hilt

/-! ## 4. Flat Two-Outcome Postprocessor (`qolPostprocess`) & Exact Spec -/

/-- Exact integer energy upper numerator `E_num` over `D_E = 128 * qolK * ε₀Den`, matching
`QOLOracleData.energyUpperNum` identically. -/
def qolFlatEnergyNum (x : QOLFlat) (p : QOLPrep) (y : Output) : ℕ :=
  let n := x.1.1.1; let k := x.1.1.2.2; let εD := x.1.2.2.1.2.2.2
  let mIn := p.1.1.1; let Dw := p.1.2.2.1.1
  let qK := 2 * k * (2 * n + mIn)
  let DE := 128 * qK * εD
  let S := y.2.1; let fl := y.2.2.1
  (List.range qK).foldl (fun acc b =>
    let fP := fl.getD b (0, 0)
    let gP := fl.getD (qK + b) (0, 0)
    let fN := fP.1 - fP.2
    let gN := gP.1 - gP.2
    acc + (DE * 2 * Dw * (fN * fN) / (S * qolFlatTwoWDw x mIn b * gN) + 1)) 0

/-- Flat `xNum` list (length `m`) for Outcome 1 (`x e = xNum[e] / denom`). -/
def qolFlatXNum (m mIn qK nPi εD : ℕ) (actE : List ℕ) (fl : List (ℕ × ℕ)) : List ℕ :=
  (List.range mIn).foldl (fun arr idx =>
    let e := actE.getD idx 0
    let p := fl.getD (qK + nPi + 2 * idx) (0, 0)
    arr.set e (8 * εD * (p.1 - p.2))) (List.replicate m 0)

/-- Flat `dNum` list (length `n`) for Outcome 1 (`d v = dNum[v] / denom`). -/
def qolFlatDNum (n qK nPi nEd εD : ℕ) (fl : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).map fun v =>
    let p := fl.getD (qK + nPi + nEd + 2 * v) (0, 0)
    8 * εD * (p.1 - p.2)

/-- Flat Outcome-2 `zBar` pairs `(zBarPos[j], zBarNeg[j])` for `j < k`. -/
def qolFlatZBarPos (n : ℕ) (piNum : List ℕ) (pr : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  let r := pr.getD (j * (n + 1) + n) (0, 0)
  (List.range n).foldl (fun acc u =>
    let pu := pr.getD (j * (n + 1) + u) (0, 0)
    acc + piNum.getD u 0 * (pu.2 + r.1)) 0

def qolFlatZBarNeg (n : ℕ) (piNum : List ℕ) (pr : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  let r := pr.getD (j * (n + 1) + n) (0, 0)
  (List.range n).foldl (fun acc u =>
    let pu := pr.getD (j * (n + 1) + u) (0, 0)
    acc + piNum.getD u 0 * (pu.1 + r.2)) 0

/-- Flat Outcome-2 `fTildePairs` list (length `n * k`, row-major `v * k + j`) over `D_π * y.2.1`. -/
def qolFlatFTildePairs (n k Dπ : ℕ) (piNum : List ℕ) (pr : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let zbP := (List.range k).map (qolFlatZBarPos n piNum pr)
  let zbN := (List.range k).map (qolFlatZBarNeg n piNum pr)
  (List.range (n * k)).map fun idx =>
    let v := idx / k; let j := idx % k
    let pv := pr.getD (j * (n + 1) + v) (0, 0)
    let r := pr.getD (j * (n + 1) + n) (0, 0)
    (Dπ * (pv.2 + r.1) + zbN.getD j 0, Dπ * (pv.1 + r.2) + zbP.getD j 0)

/-- Full flat postprocessor turning `y : Output` into `QOLOut`. -/
def qolPostprocess (x : QOLFlat) (p : QOLPrep) (y : Output) : QOLOut :=
  if y.1 = 1 then
    let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2
    let Dπ := x.1.2.1.2; let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
    let piNum := x.2.2.1.1
    let mIn := p.1.1.1; let actE := p.2.1.1
    let nPi := 2 * k * n; let nEd := 2 * k * mIn; let qK := 2 * k * (2 * n + mIn)
    let DE := 128 * qK * εD
    let Enum := qolFlatEnergyNum x p y
    if 2 * εD * Enum ≤ (εD - 3 * εN) * DE then
      ((1, 1, y.2.1 * (8 * εD + εN)),
       (qolFlatXNum m mIn qK nPi εD actE y.2.2.1,
        qolFlatDNum n qK nPi nEd εD y.2.2.1, []))
    else
      ((1, 2, Dπ * y.2.1),
       ([], [], qolFlatFTildePairs n k Dπ piNum y.2.2.2))
  else
    ((0, 0, 1), ([], [], []))

theorem qolFlatEnergyNum_eq {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) (y : Output) :
    let O := I.toOracleData topo hcirc
    qolFlatEnergyNum I.toFlat (qolBuildPrep I.toFlat topo hcirc) y =
      O.energyUpperNum (I.toOracleData_valid hI ht hh) y := by
  intro O
  unfold qolFlatEnergyNum QOLOracleData.energyUpperNum QOLOracleData.energyUpperDen
  have hp := qolBuildPrep_eq_oracle hI topo hcirc
  dsimp only [O] at hp ⊢
  have hm_eq : (qolBuildPrep I.toFlat topo hcirc).1.1.1 = O.mIn := hp.1
  have hDw_eq : (qolBuildPrep I.toFlat topo hcirc).1.2.2.1.1 = O.Dw := hp.2.2.2.2.2.2.1
  rw [hm_eq, hDw_eq]
  change rangeSum O.qolK _ = _
  rw [rangeSum_eq_fin_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have htw := qolFlatTwoWDw_eq hI ht hh b
  dsimp only [O] at htw
  rw [htw]; rfl

theorem qolFlatXNum_spec {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) (y : Output) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let p := qolBuildPrep I.toFlat topo hcirc
    let xL := qolFlatXNum I.m O.mIn O.qolK O.nPiArcs I.ε₀Den p.2.1.1 y.2.2.1
    xL.length = I.m ∧ ∀ e : Fin I.m, xL.getD e.val 0 = O.decodeXNum hO y e := by
  intro O hO p xL
  set actE := p.2.1.1
  have hact_len : actE.length = O.mIn := rfl
  have hact_get : ∀ idx : Fin O.mIn, actE.getD idx.val 0 = (O.actEdge idx).val := fun idx => by
    rw [List.getD_eq_getElem _ _ (by rw [hact_len]; exact idx.isLt)]; rfl
  have hstep : ∀ k : ℕ, k ≤ O.mIn →
      let arr := (List.range k).foldl (fun arr idx =>
        let e := actE.getD idx 0
        let pr := y.2.2.1.getD (O.qolK + O.nPiArcs + 2 * idx) (0, 0)
        arr.set e (8 * I.ε₀Den * (pr.1 - pr.2))) (List.replicate I.m 0)
      arr.length = I.m ∧
      (∀ idx : Fin O.mIn, idx.val < k →
        arr.getD (O.actEdge idx).val 0 = O.decodeActXNum hO y idx) ∧
      (∀ e : Fin I.m, (∀ idx : Fin O.mIn, idx.val < k → O.actEdge idx ≠ e) →
        arr.getD e.val 0 = 0) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨List.length_replicate, fun _ hlt => by omega, fun e _ => ?_⟩
      dsimp only
      rw [List.range_zero, List.foldl_nil,
        List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact e.isLt),
        List.getElem_replicate]
    | succ k ih =>
      intro hk
      obtain ⟨hlen, hprev, hzero⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let idxk : Fin O.mIn := ⟨k, hk⟩
      have hact_k : actE.getD k 0 = (O.actEdge idxk).val := hact_get idxk
      refine ⟨by rw [List.length_set]; exact hlen, ?_, ?_⟩
      · intro idx hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | hEq
        · have hne : actE.getD k 0 ≠ (O.actEdge idx).val := by
            rw [hact_k]; intro h; have := hO.actEdge_inj (Fin.ext h)
            have : k = idx.val := congrArg Fin.val this; omega
          rw [getD_set_ne _ _ _ _ _ hne]; exact hprev idx hlt'
        · have hidx_eq : idx = idxk := Fin.ext hEq
          subst hidx_eq
          rw [hact_k, getD_set_self _ _ _ _ (by rw [hlen]; exact (O.actEdge idxk).isLt)]
          unfold QOLOracleData.decodeActXNum QOLOracleData.aEdgeSeg; dsimp only [idxk]
          have ha0 : O.qolK + O.nPiArcs + 2 * (0 / 2 * O.mIn + k) + 0 % 2 =
              O.qolK + O.nPiArcs + 2 * k := by omega
          rw [ha0]; rfl
      · intro e hne_all
        have hne : actE.getD k 0 ≠ e.val := by
          rw [hact_k]; intro h; exact hne_all idxk (Nat.lt_succ_self k) (Fin.ext h)
        rw [getD_set_ne _ _ _ _ _ hne]
        exact hzero e (fun idx hlt => hne_all idx (Nat.lt_succ_of_lt hlt))
  obtain ⟨hlen, hact, hzero⟩ := hstep O.mIn le_rfl
  refine ⟨hlen, fun e => ?_⟩
  change (List.foldl _ (List.replicate I.m 0) (List.range O.mIn)).getD e.val 0 =
    O.decodeXNum hO y e
  by_cases hs : O.comp (O.tail e) = O.comp (O.head e)
  · obtain ⟨idx, hidx⟩ := hO.actEdge_surj e hs
    have hidx' : O.actEdge idx = e := hidx
    rw [← hidx', hact idx idx.isLt, hO.decodeXNum_actEdge y idx]
  · rw [hzero e (fun idx _ heq => hs (by rw [← heq]; exact hO.actEdge_intra idx))]
    unfold QOLOracleData.decodeXNum; rw [dif_neg hs]

theorem qolFlatDNum_spec {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) (y : Output) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let dL := qolFlatDNum I.n O.qolK O.nPiArcs O.nEdgeArcs I.ε₀Den y.2.2.1
    dL.length = I.n ∧ ∀ v : Fin I.n, dL.getD v.val 0 = O.decodeDNum hO y v := by
  intro O hO dL
  refine ⟨by simp [dL, qolFlatDNum], fun v => ?_⟩
  unfold dL qolFlatDNum QOLOracleData.decodeDNum QOLOracleData.aDSeg
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
  dsimp only
  have ha0 : O.qolK + O.nPiArcs + O.nEdgeArcs + 2 * (0 / 2 * O.n + v.val) + 0 % 2 =
      O.qolK + O.nPiArcs + O.nEdgeArcs + 2 * v.val := by omega
  rw [ha0]; rfl

theorem qolFlatFTildePairs_spec {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    {y : Output} (hS : 0 < y.2.1) :
    let O := I.toOracleData topo hcirc
    let fL := qolFlatFTildePairs I.n I.k I.D_π I.toFlat.2.2.1.1 y.2.2.2
    fL.length = I.n * I.k ∧
    ∀ (v : Fin I.n) (j : Fin I.k),
      readNumber (I.D_π * y.2.1) (fL.getD (v.val * I.k + j.val) (0, 0)) = O.decodeFTilde y v j := by
  intro O fL
  have hk0 : 0 < I.k := hI.k_pos
  have hzb : ∀ j : Fin I.k,
      ((qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2 j.val : ℤ) -
       (qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2 j.val : ℤ)) =
      ∑ u : Fin I.n, (I.piNum u : ℤ) * O.decodeZInt y u j := by
    intro j
    have hP : qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2 j.val =
        ∑ u : Fin I.n, I.piNum u *
          ((y.2.2.2.getD (O.vH j.val u.val) (0, 0)).2 +
           (y.2.2.2.getD (O.rH j.val) (0, 0)).1) := by
      unfold qolFlatZBarPos
      change rangeSum I.n _ = _
      rw [rangeSum_eq_fin_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hpi : I.toFlat.2.2.1.1.getD u.val 0 = I.piNum u := by simp [QOLQuery.toFlat]
      rw [hpi]; rfl
    have hN : qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2 j.val =
        ∑ u : Fin I.n, I.piNum u *
          ((y.2.2.2.getD (O.vH j.val u.val) (0, 0)).1 +
           (y.2.2.2.getD (O.rH j.val) (0, 0)).2) := by
      unfold qolFlatZBarNeg
      change rangeSum I.n _ = _
      rw [rangeSum_eq_fin_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hpi : I.toFlat.2.2.1.1.getD u.val 0 = I.piNum u := by simp [QOLQuery.toFlat]
      rw [hpi]; rfl
    rw [hP, hN, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold QOLOracleData.decodeZInt; push_cast; ring
  refine ⟨by simp [fL, qolFlatFTildePairs], fun v j => ?_⟩
  have hlt : v.val * I.k + j.val < I.n * I.k := by
    have h1 : (v.val + 1) * I.k ≤ I.n * I.k := Nat.mul_le_mul_right I.k v.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (v.val * I.k + j.val) % I.k = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold fL qolFlatFTildePairs readNumber QOLOracleData.decodeFTilde QOLOracleData.decodeDualDen
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
  dsimp only
  have hzbP : ((List.range I.k).map (qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2)).getD j.val 0 =
      qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2 j.val := by
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  have hzbN : ((List.range I.k).map (qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2)).getD j.val 0 =
      qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2 j.val := by
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  rw [hdiv, hmod, hzbP, hzbN]
  congr 1
  have hnum : ((I.D_π * ((y.2.2.2.getD (j.val * (I.n + 1) + v.val) (0, 0)).2 +
      (y.2.2.2.getD (j.val * (I.n + 1) + I.n) (0, 0)).1) +
      qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2 j.val : ℕ) : ℤ) -
    ((I.D_π * ((y.2.2.2.getD (j.val * (I.n + 1) + v.val) (0, 0)).1 +
      (y.2.2.2.getD (j.val * (I.n + 1) + I.n) (0, 0)).2) +
      qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2 j.val : ℕ) : ℤ) =
    O.decodeFTildeNum y v j := by
    change _ = (I.D_π : ℤ) * O.decodeZInt y v j - ∑ u : Fin I.n, (I.piNum u : ℤ) * O.decodeZInt y u j
    have hvH : j.val * (I.n + 1) + v.val = O.vH j.val v.val := rfl
    have hrH : j.val * (I.n + 1) + I.n = O.rH j.val := rfl
    rw [hvH, hrH, ← hzb j]; unfold QOLOracleData.decodeZInt
    push_cast; ring
  have hcast : (((I.D_π * ((y.2.2.2.getD (j.val * (I.n + 1) + v.val) (0, 0)).2 +
      (y.2.2.2.getD (j.val * (I.n + 1) + I.n) (0, 0)).1) +
      qolFlatZBarNeg I.n I.toFlat.2.2.1.1 y.2.2.2 j.val : ℕ) : ℝ) -
    ((I.D_π * ((y.2.2.2.getD (j.val * (I.n + 1) + v.val) (0, 0)).1 +
      (y.2.2.2.getD (j.val * (I.n + 1) + I.n) (0, 0)).2) +
      qolFlatZBarPos I.n I.toFlat.2.2.1.1 y.2.2.2 j.val : ℕ) : ℝ)) =
      (O.decodeFTildeNum y v j : ℝ) := by exact_mod_cast hnum
  exact hcast

/-- Master soundness of `qolPostprocess`: any `y` with `y.1 = 1` and
`(O.toSqOverLinInput hO).acceptsDual y` decodes directly into `I.Accepts hI`! -/
theorem qolPostprocess_spec {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc)
    {y : Output} (hy1 : y.1 = 1)
    (hy : ((I.toOracleData topo hcirc).toSqOverLinInput (I.toOracleData_valid hI ht hh)).acceptsDual y) :
    I.Accepts hI (qolPostprocess I.toFlat (qolBuildPrep I.toFlat topo hcirc) y) := by
  set O := I.toOracleData topo hcirc
  set hO := I.toOracleData_valid hI ht hh
  have hnorm_lo : 1 - O.ε₀Real / 4 ≤ normSq (O.probMeasure hO) O.fHat := hI.fHat_norm_lo
  have hnorm_hi : normSq (O.probMeasure hO) O.fHat ≤ 1 + O.ε₀Real / 4 := hI.fHat_norm_hi
  have htwo := hO.qol_two_outcome_from_acceptsDual hnorm_lo hnorm_hi hy
  have hE : qolFlatEnergyNum I.toFlat (qolBuildPrep I.toFlat topo hcirc) y =
      O.energyUpperNum hO y := qolFlatEnergyNum_eq hI ht hh y
  have hX := qolFlatXNum_spec hI ht hh y
  have hD := qolFlatDNum_spec hI ht hh y
  have hF := qolFlatFTildePairs_spec hI ht hh hy.1
  unfold qolPostprocess
  rw [if_pos hy1]
  dsimp only
  have hm_eq : (qolBuildPrep I.toFlat topo hcirc).1.1.1 = O.mIn := rfl
  have hI_n : I.toFlat.1.1.1 = I.n := rfl
  have hI_m : I.toFlat.1.1.2.1 = I.m := rfl
  have hI_k : I.toFlat.1.1.2.2 = I.k := rfl
  have hI_Dπ : I.toFlat.1.2.1.2 = I.D_π := rfl
  have hI_εN : I.toFlat.1.2.2.1.2.2.1 = I.ε₀Num := rfl
  have hI_εD : I.toFlat.1.2.2.1.2.2.2 = I.ε₀Den := rfl
  rw [hE, hm_eq, hI_n, hI_m, hI_k, hI_Dπ, hI_εN, hI_εD]
  by_cases hcond : 2 * I.ε₀Den * O.energyUpperNum hO y ≤
      (I.ε₀Den - 3 * I.ε₀Num) * (128 * (2 * I.k * (2 * I.n + O.mIn)) * I.ε₀Den)
  · rw [if_pos hcond]
    have hden_pos : 0 < y.2.1 * (8 * I.ε₀Den + I.ε₀Num) :=
      Nat.mul_pos hy.1 (by have := hI.ε₀Num_pos; omega)
    have h1 := htwo.1 hcond
    refine ⟨rfl, hden_pos, Or.inl rfl, fun _ => ?_, fun h => by dsimp only at h; omega⟩
    refine ⟨hX.1, hD.1, ?_⟩
    dsimp only
    have hx_eq : (fun e : Fin I.m =>
        ((qolFlatXNum I.m O.mIn (2 * I.k * (2 * I.n + O.mIn)) (2 * I.k * I.n) I.ε₀Den
          (qolBuildPrep I.toFlat topo hcirc).2.1.1 y.2.2.1).getD e.val 0 : ℝ) /
          (y.2.1 * (8 * I.ε₀Den + I.ε₀Num) : ℕ)) = O.decodeX hO y := by
      funext e
      have hxe : (qolFlatXNum I.m O.mIn (2 * I.k * (2 * I.n + O.mIn)) (2 * I.k * I.n) I.ε₀Den
          (qolBuildPrep I.toFlat topo hcirc).2.1.1 y.2.2.1).getD e.val 0 = O.decodeXNum hO y e :=
        hX.2 e
      rw [hxe]; rfl
    have hd_eq : (fun v : Fin I.n =>
        ((qolFlatDNum I.n (2 * I.k * (2 * I.n + O.mIn)) (2 * I.k * I.n) (2 * I.k * O.mIn)
          I.ε₀Den y.2.2.1).getD v.val 0 : ℝ) /
          (y.2.1 * (8 * I.ε₀Den + I.ε₀Num) : ℕ)) = O.decodeD hO y := by
      funext v
      have hdv : (qolFlatDNum I.n (2 * I.k * (2 * I.n + O.mIn)) (2 * I.k * I.n) (2 * I.k * O.mIn)
          I.ε₀Den y.2.2.1).getD v.val 0 = O.decodeDNum hO y v := hD.2 v
      rw [hdv]; rfl
    change IsInDomainD I.digraph (I.capacities hI) _ _ ∧ _
    rw [hx_eq, hd_eq]
    exact h1
  · rw [if_neg hcond]
    have hgt : (I.ε₀Den - 3 * I.ε₀Num) * O.energyUpperDen < 2 * I.ε₀Den * O.energyUpperNum hO y := by
      change (I.ε₀Den - 3 * I.ε₀Num) * (128 * (2 * I.k * (2 * I.n + O.mIn)) * I.ε₀Den) < _
      omega
    have hden_pos : 0 < I.D_π * y.2.1 := Nat.mul_pos hI.D_π_pos hy.1
    have h2 := htwo.2 hgt
    refine ⟨rfl, hden_pos, Or.inr rfl, fun h => by dsimp only at h; omega, fun _ => ?_⟩
    refine ⟨hF.1, ?_⟩
    dsimp only
    have hf_pt : ∀ (v : Fin I.n) (j : Fin I.k),
        readNumber (I.D_π * y.2.1)
          ((qolFlatFTildePairs I.n I.k I.D_π I.toFlat.2.2.1.1 y.2.2.2).getD (v.val * I.k + j.val)
            (0, 0)) = O.decodeFTilde y v j := hF.2
    change IsCentred (I.probMeasure hI) _ ∧ _
    simp only [hf_pt]
    exact h2

/-! ## 5. Polynomial Scale, Tape-Cap, & Metric Bounds -/

/-- Upper bound `O.qolU ≤ I.R ^ 40` (logarithmic word width `O(log I.R)`!). -/
theorem qolU_le_poly {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    (I.toOracleData topo hcirc).qolU ≤ I.R ^ 40 := by
  set O := I.toOracleData topo hcirc
  have hO := I.toOracleData_valid hI ht hh
  set R := I.R
  have hR6 : 6 ≤ R := I.R_ge_six
  have hR1 : 1 ≤ R := by omega
  have hbase : 2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
      I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum ≤ R := by
    have h1 : 2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
        I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum ≤
        max (2 + I.n + I.m + I.k + I.U_c + I.D_π + I.σNum + I.σDen +
          I.ε₀Num + I.ε₀Den + I.κNum + I.κDen + I.D_f + I.cMax + I.fMaxNum) 3 := le_max_left _ _
    dsimp only [R]; unfold QOLQuery.R; omega
  have hDw : O.Dw ≤ R ^ 4 := by
    unfold QOLOracleData.Dw
    have h1 : I.D_π * I.σNum ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
    have h2 : I.ε₀Den * I.κNum ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
    calc I.D_π * I.σNum * I.ε₀Den * I.κNum
        = (I.D_π * I.σNum) * (I.ε₀Den * I.κNum) := by ring
      _ ≤ (R * R) * (R * R) := Nat.mul_le_mul h1 h2
      _ = R ^ 4 := by ring
  have hhSum : O.hCircSum ≤ 3 * R ^ 2 := by
    unfold QOLOracleData.hCircSum
    have hle : ∀ e : Fin I.m, O.hCirc e ≤ 2 * I.m + 1 := fun e => by
      by_cases hs : O.comp (O.tail e) = O.comp (O.head e)
      · exact (hO.hCirc_pos e hs).2
      · rw [hO.hCirc_zero e hs]; omega
    calc ∑ e : Fin I.m, O.hCirc e
        ≤ ∑ _e : Fin I.m, (2 * I.m + 1) := Finset.sum_le_sum fun e _ => hle e
      _ = I.m * (2 * I.m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ R * (3 * R) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * R ^ 2 := by ring
  have hDℓ : O.Dℓ ≤ 64 * R ^ 5 := by
    unfold QOLOracleData.Dℓ
    have h1 : I.n * I.ε₀Den ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
    have h2 : I.U_c * (O.hCircSum + 1) ≤ R * (4 * R ^ 2) :=
      Nat.mul_le_mul (by omega) (by have : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR1; omega)
    calc 16 * I.n * I.ε₀Den * I.U_c * (O.hCircSum + 1)
        = 16 * (I.n * I.ε₀Den) * (I.U_c * (O.hCircSum + 1)) := by ring
      _ ≤ 16 * (R * R) * (R * (4 * R ^ 2)) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
      _ = 64 * R ^ 5 := by ring
  have hcInf : O.cInfNum ≤ 4 * R ^ 2 := by
    unfold QOLOracleData.cInfNum
    have hc : O.cMax = I.cMax := rfl
    rw [hc]
    calc (I.m + 1) * (I.cMax + 1) ≤ (2 * R) * (2 * R) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * R ^ 2 := by ring
  have hwMax : O.wMax ≤ 6 * R ^ 2 := by
    unfold QOLOracleData.wMax
    have h1 : I.ε₀Num * I.κDen ≤ R ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hR2 : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hR1
    have h12 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR1
    have hsum : 1 + I.σDen + I.ε₀Num * I.κDen ≤ 3 * R ^ 2 := by omega
    change 2 * (1 + I.σDen + I.ε₀Num * I.κDen) ≤ 6 * R ^ 2
    omega
  have hqK : O.qolK ≤ 6 * R ^ 2 := by
    unfold QOLOracleData.qolK
    have hm : O.mIn ≤ I.m := hO.mIn_le
    calc 2 * I.k * (2 * I.n + O.mIn) ≤ (2 * R) * (3 * R) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * R ^ 2 := by ring
  have hK0 : O.K0Bound ≤ 1536 * R ^ 13 := by
    unfold QOLOracleData.K0Bound
    have hf : O.fMaxNum = I.fMaxNum := rfl
    rw [hf]
    have hf2 : (1 + I.fMaxNum) ^ 2 ≤ 4 * R ^ 2 := by
      have : 1 + I.fMaxNum ≤ 2 * R := by omega
      calc (1 + I.fMaxNum) ^ 2 ≤ (2 * R) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 4 * R ^ 2 := by ring
    calc O.qolK * (1 + I.fMaxNum) ^ 2 * O.Dw * O.Dℓ
        ≤ (6 * R ^ 2) * (4 * R ^ 2) * (R ^ 4) * (64 * R ^ 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hqK hf2) hDw) hDℓ
      _ = 1536 * R ^ 13 := by ring
  have hDM : O.DMax ≤ 144 * R ^ 4 := by
    unfold QOLOracleData.DMax
    have h1 : O.cInfNum + 2 ≤ 6 * R ^ 2 := by have : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR1; omega
    calc 4 * O.wMax * (O.cInfNum + 2) ≤ 4 * (6 * R ^ 2) * (6 * R ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hwMax) h1
      _ = 144 * R ^ 4 := by ring
  have hR17 : 1 ≤ R ^ 17 := Nat.one_le_pow 17 R hR1
  have hR13 : 1 ≤ R ^ 13 := Nat.one_le_pow 13 R hR1
  have hM : O.boxM ≤ 500000 * R ^ 17 := by
    unfold QOLOracleData.boxM
    have hf : O.fMaxNum = I.fMaxNum := rfl
    rw [hf]
    refine max_le ?_ ?_
    · have : R ≤ R ^ 17 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hR1 (by decide : 1 ≤ 17)
      omega
    · have h1 : O.K0Bound + 1 ≤ 1537 * R ^ 13 := by omega
      calc 2 * (O.K0Bound + 1) * O.DMax + 2
          ≤ 2 * (1537 * R ^ 13) * (144 * R ^ 4) + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hDM) 2
        _ = 442656 * R ^ 17 + 2 := by ring
        _ ≤ 500000 * R ^ 17 := by omega
  have hUr : O.Ureq ≤ 500000 * R ^ 17 := by
    unfold QOLOracleData.Ureq
    have hf : O.fMaxNum = I.fMaxNum := rfl
    have hεD : O.ε₀Den = I.ε₀Den := rfl
    have hpow2 : R ^ 2 ≤ R ^ 17 := Nat.pow_le_pow_right hR1 (by decide)
    have hpow4 : R ^ 4 ≤ R ^ 17 := Nat.pow_le_pow_right hR1 (by decide)
    have hpow13 : R ^ 13 ≤ R ^ 17 := Nat.pow_le_pow_right hR1 (by decide)
    have hpow1 : R ≤ R ^ 17 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hR1 (by decide : 1 ≤ 17)
    refine max_le (by rw [hεD]; omega) (max_le hM (max_le (by omega) (max_le (by omega)
      (max_le ?_ (max_le (by omega) (by rw [hf]; omega))))))
    have h1 : 2 * O.cInfNum + 2 ≤ 10 * R ^ 2 := by have : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR1; omega
    calc 2 * O.wMax * (2 * O.cInfNum + 2) ≤ 2 * (6 * R ^ 2) * (10 * R ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hwMax) h1
      _ = 120 * R ^ 4 := by ring
      _ ≤ 500000 * R ^ 17 := by omega
  have hbig : 40000000 ≤ R ^ 13 := by
    have : (6 : ℕ) ^ 13 ≤ R ^ 13 := Nat.pow_le_pow_left hR6 13
    omega
  calc O.qolU = O.Dw * O.Dℓ * I.D_f * (O.Ureq + 1) := rfl
    _ ≤ R ^ 4 * (64 * R ^ 5) * R * (500001 * R ^ 17) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hDw hDℓ) (by omega)) (by omega)
    _ = 32000064 * R ^ 27 := by ring
    _ ≤ 40000000 * R ^ 27 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ R ^ 13 * R ^ 27 := Nat.mul_le_mul_right _ hbig
    _ = R ^ 40 := by ring

/-- Lower bound `I.R ≤ PublicInput.R (O.toSqOverLinInput hO)` so solver risk `≤ 1 / I.R ^ a`. -/
theorem qolSqInput_R_ge {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    let O := I.toOracleData topo hcirc
    I.R ≤ PublicInput.R (O.toSqOverLinInput (I.toOracleData_valid hI ht hh)) := by
  dsimp only
  set O := I.toOracleData topo hcirc
  have hO : O.Valid := I.toOracleData_valid hI ht hh
  change 2 * max _ 3 ≤ 2 * max (2 + O.qolN + O.qolM + O.qolK + O.qolU) 3
  apply Nat.mul_le_mul_left 2
  apply max_le_max_right 3
  have hU_ge : O.Ureq + 1 ≤ O.qolU := hO.qolU_ge_Ureq
  have hD_pos : 1 ≤ O.Dbase := hO.Dbase_pos
  have hDw_pos : 1 ≤ O.Dw := hO.Dw_pos
  have hDℓ_pos : 1 ≤ O.Dℓ := hO.Dℓ_pos
  have hεD_pos : 1 ≤ I.ε₀Den := hO.ε₀Den_pos
  have hDπ_le : I.D_π ≤ O.Dw := by
    unfold QOLOracleData.Dw
    have h1 : 1 ≤ I.σNum * I.ε₀Den * I.κNum :=
      Nat.mul_pos (Nat.mul_pos hI.σNum_pos hεD_pos) hO.κNum_pos
    calc I.D_π ≤ I.D_π * (I.σNum * I.ε₀Den * I.κNum) := Nat.le_mul_of_pos_right _ h1
      _ = I.D_π * I.σNum * I.ε₀Den * I.κNum := by ring
  have hσN_le : I.σNum ≤ O.Dw := by
    unfold QOLOracleData.Dw
    have h1 : 1 ≤ I.D_π * I.ε₀Den * I.κNum :=
      Nat.mul_pos (Nat.mul_pos hI.D_π_pos hεD_pos) hO.κNum_pos
    calc I.σNum ≤ I.σNum * (I.D_π * I.ε₀Den * I.κNum) := Nat.le_mul_of_pos_right _ h1
      _ = I.D_π * I.σNum * I.ε₀Den * I.κNum := by ring
  have hκN_le : I.κNum ≤ O.Dw := by
    unfold QOLOracleData.Dw
    have h1 : 1 ≤ I.D_π * I.σNum * I.ε₀Den :=
      Nat.mul_pos (Nat.mul_pos hI.D_π_pos hI.σNum_pos) hεD_pos
    exact Nat.le_mul_of_pos_left _ h1
  have hUc_le : I.U_c ≤ O.Dℓ := by
    unfold QOLOracleData.Dℓ
    have h1 : 1 ≤ 16 * I.n * I.ε₀Den * (O.hCircSum + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by have := hI.n_ge2; omega)) hεD_pos)
        (Nat.succ_pos _)
    calc I.U_c ≤ I.U_c * (16 * I.n * I.ε₀Den * (O.hCircSum + 1)) := Nat.le_mul_of_pos_right _ h1
      _ = 16 * I.n * I.ε₀Den * I.U_c * (O.hCircSum + 1) := by ring
  have hUr_ge : 128 * I.ε₀Den ≤ O.Ureq := le_max_left _ _
  have hcInf_le : 2 * O.cInfNum + 2 ≤ O.Ureq :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hwMax_le : 2 * O.wMax + 2 ≤ O.Ureq :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hf_le : I.fMaxNum + 1 ≤ O.Ureq := by
    have : O.fMaxNum = I.fMaxNum := rfl
    rw [← this]
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hm_le : I.m ≤ O.cInfNum := by
    unfold QOLOracleData.cInfNum
    exact (by omega : I.m ≤ I.m + 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hc_le : I.cMax ≤ O.cInfNum := by
    unfold QOLOracleData.cInfNum
    change I.cMax ≤ (I.m + 1) * (I.cMax + 1)
    exact (by omega : I.cMax ≤ I.cMax + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hσD_le : I.σDen ≤ O.wMax := by
    change I.σDen ≤ 2 * (1 + I.σDen + I.ε₀Num * I.κDen); omega
  have hκD_le : I.κDen ≤ O.wMax := by
    change I.κDen ≤ 2 * (1 + I.σDen + I.ε₀Num * I.κDen)
    have : I.κDen ≤ I.ε₀Num * I.κDen := Nat.le_mul_of_pos_left _ hI.ε₀Num_pos
    omega
  have hqU_16 : 16 * (O.Ureq + 1) ≤ O.qolU := by
    have hD16 : 16 ≤ O.Dbase := by
      unfold QOLOracleData.Dbase QOLOracleData.Dℓ
      have h1 : 1 ≤ I.n * I.ε₀Den * I.U_c * (O.hCircSum + 1) * O.Dw * I.D_f :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (by have := hI.n_ge2; omega) hεD_pos) hI.U_c_pos) (Nat.succ_pos _)) hDw_pos) hI.D_f_pos
      calc 16 ≤ 16 * (I.n * I.ε₀Den * I.U_c * (O.hCircSum + 1) * O.Dw * I.D_f) :=
            Nat.le_mul_of_pos_right 16 h1
        _ = O.Dw * (16 * I.n * I.ε₀Den * I.U_c * (O.hCircSum + 1)) * I.D_f := by ring
    exact Nat.mul_le_mul_right _ hD16
  have hUr16 : 16 ≤ O.Ureq + 1 := by omega
  have hDw_U : O.Dw * 16 ≤ O.qolU := by
    unfold QOLOracleData.qolU QOLOracleData.Dbase
    have h1 : 16 ≤ O.Dℓ * I.D_f * (O.Ureq + 1) := by
      calc 16 ≤ O.Ureq + 1 := hUr16
        _ ≤ (O.Dℓ * I.D_f) * (O.Ureq + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hDℓ_pos hI.D_f_pos)
    calc O.Dw * 16 ≤ O.Dw * (O.Dℓ * I.D_f * (O.Ureq + 1)) := Nat.mul_le_mul_left _ h1
      _ = O.Dw * O.Dℓ * I.D_f * (O.Ureq + 1) := by ring
  have hDℓ_U : O.Dℓ * 16 ≤ O.qolU := by
    unfold QOLOracleData.qolU QOLOracleData.Dbase
    have h1 : 16 ≤ O.Dw * I.D_f * (O.Ureq + 1) := by
      calc 16 ≤ O.Ureq + 1 := hUr16
        _ ≤ (O.Dw * I.D_f) * (O.Ureq + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hDw_pos hI.D_f_pos)
    calc O.Dℓ * 16 ≤ O.Dℓ * (O.Dw * I.D_f * (O.Ureq + 1)) := Nat.mul_le_mul_left _ h1
      _ = O.Dw * O.Dℓ * I.D_f * (O.Ureq + 1) := by ring
  have hDf_U : I.D_f * 16 ≤ O.qolU := by
    unfold QOLOracleData.qolU QOLOracleData.Dbase
    have h1 : 16 ≤ O.Dw * O.Dℓ * (O.Ureq + 1) := by
      calc 16 ≤ O.Ureq + 1 := hUr16
        _ ≤ (O.Dw * O.Dℓ) * (O.Ureq + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hDw_pos hDℓ_pos)
    calc I.D_f * 16 ≤ I.D_f * (O.Dw * O.Dℓ * (O.Ureq + 1)) := Nat.mul_le_mul_left _ h1
      _ = O.Dw * O.Dℓ * I.D_f * (O.Ureq + 1) := by ring
  have hnk : I.n + I.k ≤ O.qolK := by
    change I.n + I.k ≤ 2 * I.k * (2 * I.n + O.mIn)
    have hn2 := hI.n_ge2; have hk1 := hI.k_pos
    have h1 : I.n + I.k ≤ 2 * I.k * I.n := by nlinarith
    have h2 : 2 * I.k * I.n ≤ 2 * I.k * (2 * I.n + O.mIn) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hεN_le : I.ε₀Num ≤ I.ε₀Den :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 32)) hI.ε₀_le
  omega

/-- Per-call tape cap
`C_tape · 6000 · (k(n + m) + 1) · (Nat.sqrt (4 ε₀Den) + 1) · (clog(20 U + 20) + 2)^d_tape`. -/
def qolTapeCap (C_tape d_tape n m k ε₀Den qU : ℕ) : ℕ :=
  C_tape * (6000 * (k * (n + m) + 1) * (Nat.sqrt (4 * ε₀Den) + 1)) *
    (Nat.clog 2 (20 * qU + 20) + 2) ^ d_tape

theorem qolTapeCap_ge_need (C_tape d_tape : ℕ) {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    let O := I.toOracleData topo hcirc
    let hO := I.toOracleData_valid hI ht hh
    let sqIn := O.toSqOverLinInput hO
    C_tape * PublicInput.size sqIn * (logScale sqIn) ^ d_tape ≤
      qolTapeCap C_tape d_tape I.n I.m I.k I.ε₀Den O.qolU := by
  dsimp only
  set O := I.toOracleData topo hcirc
  have hO : O.Valid := I.toOracleData_valid hI ht hh
  set sqIn := O.toSqOverLinInput hO
  have hsz := hO.toSqOverLinInput_size_le
  have hR_le : PublicInput.R sqIn ≤ 20 * O.qolU + 20 := by
    change 2 * max (2 + O.qolN + O.qolM + O.qolK + O.qolU) 3 ≤ 20 * O.qolU + 20
    have hU : O.Ureq + 1 ≤ O.qolU := hO.qolU_ge_Ureq
    have hK0U : O.qolK ≤ O.qolU := by
      have h1 : O.qolK ≤ O.K0Bound := by
        unfold QOLOracleData.K0Bound
        have hpos : 1 ≤ (1 + O.fMaxNum) ^ 2 * O.Dw * O.Dℓ :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) hO.Dw_pos) hO.Dℓ_pos
        calc O.qolK ≤ O.qolK * ((1 + O.fMaxNum) ^ 2 * O.Dw * O.Dℓ) :=
              Nat.le_mul_of_pos_right _ hpos
          _ = O.qolK * (1 + O.fMaxNum) ^ 2 * O.Dw * O.Dℓ := by ring
      have h2 : O.K0Bound + 1 ≤ O.Ureq :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _)))))
      omega
    have hm : O.mIn ≤ I.m := hO.mIn_le
    have hn : O.nAct ≤ I.n := hO.nAct_le
    have hOn : O.n = I.n := rfl
    have hOk : O.k = I.k := rfl
    have hN : O.qolN ≤ 4 * O.qolK + 4 := by
      unfold QOLOracleData.qolN QOLOracleData.nVertsH QOLOracleData.nVertsResOrig
        QOLOracleData.nPiArcs QOLOracleData.qolK
      rw [hOn, hOk]
      have hk := hI.k_pos; have hn2 := hI.n_ge2
      have h1 : I.k * (I.n + 1) ≤ 2 * I.k * I.n := by nlinarith
      have h2 : 2 * O.nAct ≤ 2 * I.k * I.n := by nlinarith
      have h3 : O.mIn * (2 * I.k - 1) ≤ 2 * I.k * O.mIn := by
        have := Nat.mul_le_mul_left O.mIn (show 2 * I.k - 1 ≤ 2 * I.k by omega); linarith
      have h4 : I.n * (2 * I.k - 1) ≤ 2 * I.k * I.n := by
        have := Nat.mul_le_mul_left I.n (show 2 * I.k - 1 ≤ 2 * I.k by omega); linarith
      have hd : 4 * (2 * I.k * (2 * I.n + O.mIn)) =
          8 * (2 * I.k * I.n) + 4 * (2 * I.k * O.mIn) := by ring
      omega
    have hM : O.qolM ≤ 3 * O.qolK + 3 := by
      unfold QOLOracleData.qolM QOLOracleData.qolK
      rw [hOn, hOk]
      have hk := hI.k_pos
      have h1 : O.nAct ≤ 2 * I.k * (2 * I.n + O.mIn) := by nlinarith
      omega
    omega
  have hlog : logScale sqIn ≤ Nat.clog 2 (20 * O.qolU + 20) + 2 := by
    unfold logScale
    have := Nat.clog_mono_right 2 hR_le
    omega
  unfold qolTapeCap
  exact Nat.mul_le_mul (Nat.mul_le_mul_left C_tape hsz) (Nat.pow_le_pow_left hlog d_tape)

theorem qolTapeCap_le_poly (C_tape d_tape : ℕ) {I : QOLQuery} (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec I.bfDigraph topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec I.bfDigraph topo hcirc) :
    let O := I.toOracleData topo hcirc
    qolTapeCap C_tape d_tape I.n I.m I.k I.ε₀Den O.qolU ≤
      C_tape * 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) *
        (45 * (Nat.clog 2 I.R + 1)) ^ d_tape := by
  dsimp only
  set O := I.toOracleData topo hcirc
  have hU : O.qolU ≤ I.R ^ 40 := qolU_le_poly hI ht hh
  have hR6 := I.R_ge_six
  have hR1 : 1 ≤ I.R := by omega
  have hpow : 20 * O.qolU + 20 ≤ I.R ^ 45 := by
    have h40 : 1 ≤ I.R ^ 40 := Nat.one_le_pow 40 I.R hR1
    have h40' : 20 * O.qolU + 20 ≤ 40 * I.R ^ 40 := by omega
    have h40_5 : 40 ≤ I.R ^ 5 := by
      have : (6 : ℕ) ^ 5 ≤ I.R ^ 5 := Nat.pow_le_pow_left hR6 5
      omega
    calc 20 * O.qolU + 20 ≤ 40 * I.R ^ 40 := h40'
      _ ≤ I.R ^ 5 * I.R ^ 40 := Nat.mul_le_mul_right _ h40_5
      _ = I.R ^ 45 := by ring
  have hclog : Nat.clog 2 (20 * O.qolU + 20) ≤ 45 * Nat.clog 2 I.R := by
    have hR2 : I.R ≤ 2 ^ Nat.clog 2 I.R := Nat.le_pow_clog (by decide) I.R
    have hle2 : 20 * O.qolU + 20 ≤ 2 ^ (45 * Nat.clog 2 I.R) := by
      calc 20 * O.qolU + 20 ≤ I.R ^ 45 := hpow
        _ ≤ (2 ^ Nat.clog 2 I.R) ^ 45 := Nat.pow_le_pow_left hR2 45
        _ = 2 ^ (45 * Nat.clog 2 I.R) := by rw [← pow_mul, Nat.mul_comm]
    exact Nat.clog_le_of_le_pow hle2
  unfold qolTapeCap
  have h1 : C_tape * (6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1)) =
      C_tape * 6000 * (I.k * (I.n + I.m) + 1) * (Nat.sqrt (4 * I.ε₀Den) + 1) := by ring
  rw [h1]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d_tape)

end BlockFlow.Word.DirectedSpectral
