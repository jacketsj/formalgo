import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SCC
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SweepMath
import BlockFlow.Word.Program.SolverRegion
import BlockFlow.Word.Applications.Direct.StreamCodec

set_option linter.all false

/-!
# Compiled Word-RAM Dual-Certificate Extractor: Reduction Mathematics (`DualCertMath.lean`)

Mathematical foundation connecting `sccTopo` / `sccInteriorCircFromTopo`, `circSolverRegion`
(`CircInput`, `AcceptsDual`), and `breakpointMin` to the pure-mathematics dual-certificate
theory in `Formalgo.Algorithms.DirectedSpectralCuts.Math.DualCert` (`THEORY.md` §3.1, Lemma 7.3):

1. **`DualCertData` / `DualCertFlat` / `DualCertOut`**:
   valid `DirectedCutData` graph plus nonnegative integer arc lengths `ellNum[e] / D_ell`
   and additive accuracy `deltaNum / deltaDen`, returning rational potentials
   `φ(v) = (phiPos[v] - phiNeg[v]) / D_phi` certified to extend to a valid `IsDualCert`
   with `dualObj ≤ 2 * circCost G c ℓ + δ`.
2. **5-gate `.div` reciprocal circuit (`recipBlockCost`)**:
   `1 / (x₀ + γ)` on `Nonneg 2` with `SafeAtZero`, `formalDegree = 2`, `size = 5`,
   `ConvexOn`, exact `GridConstants U`, and fixed 23-word flat encoding.
3. **Vertex-split gate digraph `G_gate` & SCC reduction**:
   running `sccTopo` + `sccInteriorCircFromTopo` ONCE on the `2n`-vertex, `(n + m)`-arc
   vertex-split graph `G_gate` yields simultaneously:
   - a valid topological SCC ordering `comp[v] = compGate[2v]` of `G`,
   - exact intra-SCC arc identification (`intraMaskGate[n + e] = 1 ↔ comp[tail e] = comp[head e]`),
   - active vertex-gate closure (`intraMaskGate[n + e] = 1 → intraMaskGate[tail e] = 1 ∧
     intraMaskGate[head e] = 1`), and
   - an exact strictly-interior integer starting circulation `h ∈ [1, 2(n+m)+1]` on all
     active gate and original arcs.
4. **Active-gate `CircData` (`dcCircData`) & flat stream emitter (`dcEmitCircStream`)**:
   2 groups (`Group 0`: positive-length intra-SCC arcs with `coeff = ℓ_num · (U_c / D_ell)`,
   `Group 1`: zero-length intra-SCC arcs & active gates with `coeff = 1`), 1 block,
   `blockArity = 2`, `ε_c = 1/8`, `δ_c = 1/U_c`, linear `PublicInput.size = O(n + m)`,
   polynomial `R`, and exact `Code.encode (dcCircData ...).sections` stream equality.
5. **Exact rational potential extraction (`dcDegenerate`, `dcPostprocess`)**:
   cancels the solver denominator `D_y` completely in `φ₀ = τ* · pOut` (yielding
   `D_phi = tauDen * D_ell`), applies exact `K_top` topological shift, and proves
   `DualCertData.Accepts` via `breakpointMin_spec_scaled`, `zero_inf_dualCert_phi`, and
   `topological_shift_dualCert`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Applications BlockFlow.Ipm BlockFlow.Ipm.Certificate BlockFlow.Ipm.Nonlinear
open BlockFlow.Word.Applications.Direct

/-- Alias to disambiguate `DirectedSpectralCuts.Math.Digraph` from `BlockFlow.Digraph`. -/
abbrev MathDigraph := Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph

/-- Alias for `BlockFlow.Digraph`. -/
abbrev BFDigraph := BlockFlow.Digraph

/-! ## 1. Input/Output Data Structures & Acceptance Specification -/

/-- Flat RAM metadata for dual-certificate extraction:
`(n, m, U, D_ell, deltaNum, deltaDen)`. -/
abbrev DualCertMeta := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Flat RAM arrays for dual-certificate extraction:
`(tail, head, cVNum, cENum, ellNum)`. -/
abbrev DualCertArrays := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- Flat RAM input to the compiled dual-certificate extractor. -/
abbrev DualCertFlat := DualCertMeta × DualCertArrays

/-- Flat RAM output of the compiled dual-certificate extractor:
`((flag, D_phi), (phiPos, phiNeg))`. -/
abbrev DualCertOut := (ℕ × ℕ) × (List ℕ × List ℕ)

/-- Decode the real vertex potential vector `φ(v) = (phiPos[v] - phiNeg[v]) / D_phi`. -/
noncomputable def DualCertOut.phi {n : ℕ} (out : DualCertOut) (v : Fin n) : ℝ :=
  ((out.2.1.getD v.val 0 : ℝ) - (out.2.2.getD v.val 0 : ℝ)) / (out.1.2 : ℝ)

/-- Mathematical input instance for near-linear dual-certificate extraction. -/
structure DualCertData where
  d : DirectedCutData
  D_ell : ℕ
  ellNum : Fin d.m → ℕ
  deltaNum : ℕ
  deltaDen : ℕ

namespace DualCertData

variable (I : DualCertData)

/-- Real nonnegative arc lengths `ℓ(e) = ellNum e / D_ell`. -/
noncomputable def ellReal : Fin I.d.m → ℝ :=
  fun e => (I.ellNum e : ℝ) / (I.D_ell : ℝ)

/-- Real positive additive accuracy `δ = deltaNum / deltaDen`. -/
noncomputable def deltaReal : ℝ :=
  (I.deltaNum : ℝ) / (I.deltaDen : ℝ)

/-- Maximum integer arc-length numerator. -/
def ellMax : ℕ := Finset.univ.sup I.ellNum

/-- Public polynomial scale parameter `R ≥ 4`. -/
def R : ℕ := 4 + I.d.R + I.D_ell + I.ellMax + I.deltaNum + I.deltaDen

/-- Flat RAM representation of `I`. -/
def toFlat : DualCertFlat :=
  ((I.d.n, I.d.m, I.d.U, I.D_ell, I.deltaNum, I.deltaDen),
   (List.ofFn (fun e => (I.d.tail e).val),
    List.ofFn (fun e => (I.d.head e).val),
    List.ofFn I.d.cVNum,
    List.ofFn I.d.cENum,
    List.ofFn I.ellNum))

/-- Validity predicate for `DualCertData`. -/
structure Valid : Prop where
  d_valid : I.d.Valid
  D_ell_pos : 1 ≤ I.D_ell
  deltaNum_pos : 1 ≤ I.deltaNum
  deltaDen_pos : 1 ≤ I.deltaDen

/-- Acceptance specification: valid denominator, length-`n` arrays, and the decoded potential
`out.phi` extends to a valid dual certificate `(yV, yE, out.phi)` with
`dualObj ≤ 2 * circCost + δ`. -/
def Accepts (hI : I.Valid) (out : DualCertOut) : Prop :=
  1 ≤ out.1.2 ∧ out.2.1.length = I.d.n ∧ out.2.2.length = I.d.n ∧
    ∃ yV yE,
      IsDualCert I.d.toDigraph (I.d.toCapacities hI.d_valid) I.ellReal yV yE out.phi ∧
      dualObj I.d.toDigraph (I.d.toCapacities hI.d_valid) yV yE ≤
        2 * circCost I.d.toDigraph (I.d.toCapacities hI.d_valid) I.ellReal + I.deltaReal

theorem Valid.R_ge_four (_h : I.Valid) : 4 ≤ I.R := by unfold R; omega

theorem ellNum_le_ellMax (e : Fin I.d.m) : I.ellNum e ≤ I.ellMax :=
  Finset.le_sup (f := I.ellNum) (Finset.mem_univ e)

theorem Valid.ellReal_nonneg (_h : I.Valid) (e : Fin I.d.m) : 0 ≤ I.ellReal e :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Valid.deltaReal_pos (h : I.Valid) : 0 < I.deltaReal :=
  div_pos (by exact_mod_cast h.deltaNum_pos) (by exact_mod_cast h.deltaDen_pos)

end DualCertData

/-! ## 2. 5-Gate `.div` Reciprocal Block Cost (`1 / (x₀ + γ)`) -/

section RecipCircuit

/-- Block map sending both groups `Fin 2` to the single block `Fin 1`. -/
def dcBlockMap : Fin 2 → Fin 1 := fun _ => ⟨0, by decide⟩

/-- 5-gate DAG computing `1 / (x 0 + gammaNum / U)` on `Fin 2`:
- Gate 0: `.input 0` (`x 0`)
- Gate 1: `.constant (gammaNum / U)` (`γ`)
- Gate 2: `.add 0 1` (`x 0 + γ`)
- Gate 3: `.constant (U / U)` (`1`)
- Gate 4: `.div 3 2` (`1 / (x 0 + γ)`). -/
noncomputable def recipDAG (gammaNum U : ℕ) : Circuit.DAG 2 5 :=
  (((((Circuit.DAG.empty.snoc (.input ⟨0, by decide⟩)).snoc
      (.constant ((gammaNum : ℝ) / U) (by positivity))).snoc
      (.add ⟨0, by decide⟩ ⟨1, by decide⟩)).snoc
      (.constant ((U : ℝ) / U) (by positivity))).snoc
      (.div ⟨3, by decide⟩ ⟨2, by decide⟩))

/-- 5-gate rational circuit computing `1 / (x 0 + gammaNum / U)`. -/
noncomputable def recipCircuit (gammaNum U : ℕ) : Circuit 2 where
  size := 5
  dag := recipDAG gammaNum U
  out := ⟨4, by decide⟩

theorem recipCircuit_cost_eq (gammaNum : ℕ) {U : ℕ} (hU : 0 < U) (x : Fin 2 → ℝ) :
    (recipCircuit gammaNum U).cost x = 1 / (x ⟨0, by decide⟩ + (gammaNum : ℝ) / U) := by
  have hUne : (U : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hU
  simp [recipCircuit, recipDAG, Circuit.cost, Circuit.DAG.values, Circuit.Gate.eval,
    div_self hUne]

theorem recipCircuit_safe {gammaNum U : ℕ} (hg : 0 < gammaNum) (hU : 0 < U) :
    (recipCircuit gammaNum U).SafeAtZero := by
  simp only [recipCircuit, recipDAG, Circuit.SafeAtZero, Circuit.DAG.Defined,
    Circuit.Gate.Defined, Circuit.DAG.values, Circuit.Gate.eval, true_and]
  have h1 : (0 : ℝ) < gammaNum := by exact_mod_cast hg
  have h2 : (0 : ℝ) < U := by exact_mod_cast hU
  have hpos : (0 : ℝ) < 0 + (gammaNum : ℝ) / U := by positivity
  exact ne_of_gt hpos

theorem recipCircuit_supported (gammaNum U : ℕ) :
    (recipCircuit gammaNum U).Supported { j : Fin 2 | dcBlockMap j = ⟨0, by decide⟩ } := by
  simp [recipCircuit, recipDAG, Circuit.Supported, Circuit.DAG.Supported, Circuit.Gate.Supported,
    dcBlockMap]

theorem recipCircuit_convex {gammaNum U : ℕ} (hg : 0 < gammaNum) (hU : 0 < U) :
    ConvexOn ℝ (Nonneg 2) (recipCircuit gammaNum U).cost := by
  have hγ : (0 : ℝ) < (gammaNum : ℝ) / U :=
    div_pos (by exact_mod_cast hg) (by exact_mod_cast hU)
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  · intro x hx y hy a b ha hb hab
    simp only [recipCircuit_cost_eq gammaNum hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set t1 : ℝ := x ⟨0, by decide⟩ + (gammaNum : ℝ) / U
    set t2 : ℝ := y ⟨0, by decide⟩ + (gammaNum : ℝ) / U
    have ht1 : 0 < t1 := by
      have : 0 ≤ x ⟨0, by decide⟩ := hx ⟨0, by decide⟩
      dsimp only [t1]; linarith
    have ht2 : 0 < t2 := by
      have : 0 ≤ y ⟨0, by decide⟩ := hy ⟨0, by decide⟩
      dsimp only [t2]; linarith
    have hcomb : a * x ⟨0, by decide⟩ + b * y ⟨0, by decide⟩ + (gammaNum : ℝ) / U =
        a * t1 + b * t2 := by
      dsimp only [t1, t2]
      calc a * x ⟨0, by decide⟩ + b * y ⟨0, by decide⟩ + (gammaNum : ℝ) / U
          = a * x ⟨0, by decide⟩ + b * y ⟨0, by decide⟩ + (a + b) * ((gammaNum : ℝ) / U) := by
            rw [hab, one_mul]
        _ = a * (x ⟨0, by decide⟩ + (gammaNum : ℝ) / U) +
              b * (y ⟨0, by decide⟩ + (gammaNum : ℝ) / U) := by ring
    rw [hcomb]
    have hden : 0 < a * t1 + b * t2 := by
      by_cases ha0 : a = 0
      · subst ha0; nlinarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    have hdiff :
        (a * (1 / t1) + b * (1 / t2)) - 1 / (a * t1 + b * t2) =
          a * b * (t1 - t2) ^ 2 / (t1 * t2 * (a * t1 + b * t2)) := by
      have h1 : t1 ≠ 0 := ne_of_gt ht1
      have h2 : t2 ≠ 0 := ne_of_gt ht2
      have h3 : a * t1 + b * t2 ≠ 0 := ne_of_gt hden
      field_simp [h1, h2, h3]
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    have hnn : 0 ≤ a * b * (t1 - t2) ^ 2 / (t1 * t2 * (a * t1 + b * t2)) := by positivity
    linarith

/-- `BlockCost` package for the 5-gate reciprocal block cost `1 / (x 0 + γ)`. -/
noncomputable def recipBlockCost {gammaNum U : ℕ} (hg : 0 < gammaNum) (hU : 0 < U) :
    Circuit.BlockCost dcBlockMap ⟨0, by decide⟩ where
  circuit := recipCircuit gammaNum U
  safe := recipCircuit_safe hg hU
  support := recipCircuit_supported gammaNum U
  convex := recipCircuit_convex hg hU

theorem recipCircuit_formalDegree (gammaNum U : ℕ) :
    (recipCircuit gammaNum U).formalDegree = 2 := by
  simp [recipCircuit, recipDAG, Circuit.formalDegree, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem recipCircuit_degrees_le (gammaNum U : ℕ) (i : Fin 5) :
    (recipDAG gammaNum U).degrees[i.val] ≤ 2 := by
  fin_cases i <;> simp [recipDAG, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem recipDAG_gridConstants {gammaNum U : ℕ} (hg : gammaNum ≤ U ^ 2) (hU : 1 ≤ U) :
    GridConstants U (recipDAG gammaNum U) := by
  have hU_sq : U ≤ U ^ 2 := by nlinarith
  refine ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨gammaNum, hg, rfl⟩⟩, trivial⟩, ⟨U, hU_sq, rfl⟩⟩, trivial⟩

/-- Exact row table of `recipCircuit` under `circuitRows U`. -/
theorem recipCircuit_rows_eq (gammaNum : ℕ) {U : ℕ} (hU : 0 < U) :
    circuitRows U (recipCircuit gammaNum U) =
      [[4], [0, 0, 0], [1, gammaNum, 0], [2, 0, 1], [1, U, 0], [4, 3, 2]] := by
  have hU' : (U : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hU
  simp only [circuitRows, recipCircuit, recipDAG, gateRows, gateRow, List.nil_append,
    List.cons_append]
  rw [div_mul_cancel₀ _ hU', div_mul_cancel₀ _ hU', Nat.floor_natCast, Nat.floor_natCast]

/-- Exact 23-word flat encoding of the 5-gate reciprocal circuit section. -/
theorem recipCircuit_encodeSec_eq (gammaNum : ℕ) {U : ℕ} (hU : 0 < U) :
    encodeSec (circuitRows U (recipCircuit gammaNum U)) =
      [6, 1, 4, 3, 0, 0, 0, 3, 1, gammaNum, 0, 3, 2, 0, 1, 3, 1, U, 0, 3, 4, 3, 2] := by
  rw [recipCircuit_rows_eq gammaNum hU]
  rfl

end RecipCircuit

/-! ## 3. Vertex-Split Gate Digraph & SCC Exactness -/

/-- Vertex-split gate digraph `G_gate` (`2n` vertices, `n + m` arcs) in `BlockFlow.Digraph`:
- Arc `a < n`: vertex gate `2a → 2a + 1`,
- Arc `a = n + e`: original arc `2 * tail e + 1 → 2 * head e`. -/
def gateDigraph {n m : ℕ} (G : MathDigraph n m) : BFDigraph (2 * n) (n + m) where
  tail a :=
    if h : a.val < n then ⟨2 * a.val, by omega⟩
    else ⟨2 * (G.tail ⟨a.val - n, by omega⟩).val + 1,
      by have := (G.tail ⟨a.val - n, by omega⟩).isLt; omega⟩
  head a :=
    if h : a.val < n then ⟨2 * a.val + 1, by omega⟩
    else ⟨2 * (G.head ⟨a.val - n, by omega⟩).val,
      by have := (G.head ⟨a.val - n, by omega⟩).isLt; omega⟩

/-- Build the `FlatGraph` of `G_gate` directly from `DualCertFlat`. -/
def buildGateFlat (x : DualCertFlat) : FlatGraph :=
  let n := x.1.1
  let m := x.1.2.1
  let tail := x.2.1
  let head := x.2.2.1
  let gTail := (List.range (n + m)).map fun a =>
    if a < n then 2 * a else 2 * tail.getD (a - n) 0 + 1
  let gHead := (List.range (n + m)).map fun a =>
    if a < n then 2 * a + 1 else 2 * head.getD (a - n) 0
  ((2 * n, n + m), (gTail, gHead))

theorem buildGateFlat_spec (I : DualCertData) :
    FlatGraphSpec (gateDigraph I.d.toDigraph) (buildGateFlat I.toFlat) := by
  refine ⟨rfl, rfl, by simp [buildGateFlat, DualCertData.toFlat],
    by simp [buildGateFlat, DualCertData.toFlat], ?_, ?_⟩
  · intro a
    simp only [buildGateFlat, DualCertData.toFlat, gateDigraph]
    rw [List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map, List.getElem_range]
    split_ifs with ha
    · rfl
    · have he : a.val - I.d.n < I.d.m := by omega
      rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_ofFn]
      rfl
  · intro a
    simp only [buildGateFlat, DualCertData.toFlat, gateDigraph]
    rw [List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map, List.getElem_range]
    split_ifs with ha
    · rfl
    · have he : a.val - I.d.n < I.d.m := by omega
      rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_ofFn]
      rfl

/-- Helper: reachability from `2v` to `y` in `G_gate` with `y ≠ 2v` must pass through `2v + 1`. -/
private theorem gateDigraph_reach_from_in {n m : ℕ} (G : MathDigraph n m)
    {v : Fin n} {y : Fin (2 * n)}
    (hreach : Reachable (gateDigraph G) ⟨2 * v.val, by omega⟩ y)
    (hne : y ≠ ⟨2 * v.val, by omega⟩) :
    Reachable (gateDigraph G) ⟨2 * v.val + 1, by omega⟩ y := by
  cases hreach with
  | refl => exact absurd rfl hne
  | step a htail hhead w =>
    have ha_lt : a.val < n := by
      by_contra hge
      have ht : ((gateDigraph G).tail a).val = 2 * (G.tail ⟨a.val - n, by omega⟩).val + 1 := by
        simp [gateDigraph, hge]
      have heq := congrArg Fin.val htail
      dsimp only at heq
      omega
    have ha_eq : a.val = v.val := by
      have ht : ((gateDigraph G).tail a).val = 2 * a.val := by simp [gateDigraph, ha_lt]
      have heq := congrArg Fin.val htail
      dsimp only at heq
      omega
    have hh : (gateDigraph G).head a = ⟨2 * v.val + 1, by omega⟩ := by
      apply Fin.ext
      simp [gateDigraph, ha_eq]
    rw [hh] at hhead
    exact hhead ▸ w

/-- Topological order on `G` induced by `sccTopo` on `G_gate`: `comp[v] := compGate[2v]`. -/
theorem gateTopo_le {n m : ℕ} (G : MathDigraph n m) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph G) topo) (e : Fin m) :
    topo.2.1.getD (2 * (G.tail e).val) 0 ≤ topo.2.1.getD (2 * (G.head e).val) 0 := by
  have h1 := ht.topo ⟨(G.tail e).val, by omega⟩
  have h2 := ht.topo ⟨n + e.val, by omega⟩
  have ht1 : ((gateDigraph G).tail ⟨(G.tail e).val, by omega⟩).val = 2 * (G.tail e).val := by
    simp [gateDigraph, (G.tail e).isLt]
  have hh1 : ((gateDigraph G).head ⟨(G.tail e).val, by omega⟩).val = 2 * (G.tail e).val + 1 := by
    simp [gateDigraph, (G.tail e).isLt]
  have ht2 : ((gateDigraph G).tail ⟨n + e.val, by omega⟩).val = 2 * (G.tail e).val + 1 := by
    simp [gateDigraph]
  have hh2 : ((gateDigraph G).head ⟨n + e.val, by omega⟩).val = 2 * (G.head e).val := by
    simp [gateDigraph]
  rw [ht1, hh1] at h1
  rw [ht2, hh2] at h2
  exact le_trans h1 h2

/-- An original arc `e` is intra-SCC in `G_gate` iff `compGate[2 * tail e] = compGate[2 * head e]`. -/
theorem gateTopo_intra_iff {n m : ℕ} (G : MathDigraph n m) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph G) topo) (e : Fin m) :
    topo.2.2.getD (n + e.val) 0 = 1 ↔
      topo.2.1.getD (2 * (G.tail e).val) 0 = topo.2.1.getD (2 * (G.head e).val) 0 := by
  have hi := ht.intra_iff ⟨n + e.val, by omega⟩
  have ht2 : ((gateDigraph G).tail ⟨n + e.val, by omega⟩).val = 2 * (G.tail e).val + 1 := by
    simp [gateDigraph]
  have hh2 : ((gateDigraph G).head ⟨n + e.val, by omega⟩).val = 2 * (G.head e).val := by
    simp [gateDigraph]
  rw [ht2, hh2] at hi
  have h1 := ht.topo ⟨(G.tail e).val, by omega⟩
  have h2 := ht.topo ⟨n + e.val, by omega⟩
  have ht1 : ((gateDigraph G).tail ⟨(G.tail e).val, by omega⟩).val = 2 * (G.tail e).val := by
    simp [gateDigraph, (G.tail e).isLt]
  have hh1 : ((gateDigraph G).head ⟨(G.tail e).val, by omega⟩).val = 2 * (G.tail e).val + 1 := by
    simp [gateDigraph, (G.tail e).isLt]
  rw [ht1, hh1] at h1
  rw [ht2, hh2] at h2
  rw [hi]
  constructor
  · intro heq
    have hreach : Reachable (gateDigraph G)
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩
        ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩ :=
      ((ht.equiv_iff ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩).mp heq).2
    -- Also `2*(tail e) → 2*(tail e) + 1 → 2*(head e)` and if `2*(head e) ↝ 2*(tail e) + 1`:
    -- wait: we need `2*(head e) ↝ 2*(tail e)`! Look at the last step reaching `2*(tail e) + 1`:
    -- the ONLY arc entering `2*(tail e) + 1` is the gate arc `2*(tail e) → 2*(tail e) + 1`!
    -- Even simpler: prove `compGate[2*u] = compGate[2*u+1]` from `2*v ↝ 2*u+1`!
    have hback_in : Reachable (gateDigraph G)
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩
        ⟨2 * (G.tail e).val, by have := (G.tail e).isLt; omega⟩ := by
      have aux : ∀ x y : Fin (2 * n), Reachable (gateDigraph G) x y →
          x ≠ y → ∀ u : Fin n, y = ⟨2 * u.val + 1, by omega⟩ →
            Reachable (gateDigraph G) x ⟨2 * u.val, by omega⟩ := by
        intro x y hr
        induction hr with
        | refl => intro hne; exact absurd rfl hne
        | @step x1 y1 z1 a hta hhd hr1 ih =>
          intro hne u hy
          by_cases h1 : y1 = z1
          · subst h1
            have ha_lt : a.val < n := by
              by_contra hge
              have hh : ((gateDigraph G).head a).val =
                  2 * (G.head ⟨a.val - n, by omega⟩).val := by simp [gateDigraph, hge]
              have hhy := congrArg Fin.val (hhd.trans hy)
              dsimp only at hhy
              omega
            have ha_eq : a.val = u.val := by
              have hh : ((gateDigraph G).head a).val = 2 * a.val + 1 := by
                simp [gateDigraph, ha_lt]
              have hhy := congrArg Fin.val (hhd.trans hy)
              dsimp only at hhy
              omega
            have ht_eq : x1 = ⟨2 * u.val, by omega⟩ := by
              rw [← hta]; apply Fin.ext; simp [gateDigraph, ha_eq]
            rw [ht_eq]; exact Reachable.refl _
          · exact Reachable.step a hta hhd (ih h1 u hy)
      have hne : (⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩ : Fin (2 * n)) ≠
          ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      exact aux _ _ hreach hne (G.tail e) rfl
    have hfwd_in : Reachable (gateDigraph G)
        ⟨2 * (G.tail e).val, by have := (G.tail e).isLt; omega⟩
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩ := by
      have h1_step : Reachable (gateDigraph G)
          ⟨2 * (G.tail e).val, by have := (G.tail e).isLt; omega⟩
          ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩ :=
        Reachable.step ⟨(G.tail e).val, by omega⟩
          (by apply Fin.ext; simp [gateDigraph, (G.tail e).isLt])
          (by apply Fin.ext; simp [gateDigraph, (G.tail e).isLt])
          (Reachable.refl _)
      have h2_step : Reachable (gateDigraph G)
          ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩
          ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩ :=
        Reachable.step ⟨n + e.val, by omega⟩
          (by apply Fin.ext; simp [gateDigraph])
          (by apply Fin.ext; simp [gateDigraph])
          (Reachable.refl _)
      exact Reachable.trans h1_step h2_step
    exact (ht.equiv_iff _ _).mpr ⟨hfwd_in, hback_in⟩
  · intro heq
    omega

/-- Every intra-SCC original arc `e` activates BOTH its tail and head vertex gates in `G_gate`. -/
theorem gateTopo_vertex_active {n m : ℕ} (G : MathDigraph n m) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph G) topo) {e : Fin m}
    (he : topo.2.2.getD (n + e.val) 0 = 1) :
    topo.2.2.getD (G.tail e).val 0 = 1 ∧ topo.2.2.getD (G.head e).val 0 = 1 := by
  have heq := (gateTopo_intra_iff G ht e).mp he
  have h1 := ht.topo ⟨(G.tail e).val, by omega⟩
  have h2 := ht.topo ⟨n + e.val, by omega⟩
  have ht1 : ((gateDigraph G).tail ⟨(G.tail e).val, by omega⟩).val = 2 * (G.tail e).val := by
    simp [gateDigraph, (G.tail e).isLt]
  have hh1 : ((gateDigraph G).head ⟨(G.tail e).val, by omega⟩).val = 2 * (G.tail e).val + 1 := by
    simp [gateDigraph, (G.tail e).isLt]
  have ht2 : ((gateDigraph G).tail ⟨n + e.val, by omega⟩).val = 2 * (G.tail e).val + 1 := by
    simp [gateDigraph]
  have hh2 : ((gateDigraph G).head ⟨n + e.val, by omega⟩).val = 2 * (G.head e).val := by
    simp [gateDigraph]
  rw [ht1, hh1] at h1
  rw [ht2, hh2] at h2
  constructor
  · rw [ht.intra_iff ⟨(G.tail e).val, by omega⟩, ht1, hh1]
    omega
  · -- For `head e`, `2*(head e) ↝ 2*(tail e) + 1`, and `2*(head e) ≠ 2*(tail e) + 1`,
    -- so by `gateDigraph_reach_from_in`, `2*(head e) + 1 ↝ 2*(tail e) + 1 → 2*(head e)`!
    have hreach_ht : Reachable (gateDigraph G)
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩
        ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩ := by
      have hsame : topo.2.1.getD (2 * (G.tail e).val + 1) 0 =
          topo.2.1.getD (2 * (G.head e).val) 0 := by omega
      exact ((ht.equiv_iff ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩).mp hsame).2
    have hne : (⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩ : Fin (2 * n)) ≠
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hfrom_out := gateDigraph_reach_from_in G hreach_ht hne
    have hstep_back : Reachable (gateDigraph G)
        ⟨2 * (G.head e).val + 1, by have := (G.head e).isLt; omega⟩
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩ := by
      have h1_e : Reachable (gateDigraph G)
          ⟨2 * (G.tail e).val + 1, by have := (G.tail e).isLt; omega⟩
          ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩ :=
        Reachable.step ⟨n + e.val, by omega⟩
          (by apply Fin.ext; simp [gateDigraph])
          (by apply Fin.ext; simp [gateDigraph])
          (Reachable.refl _)
      exact Reachable.trans hfrom_out h1_e
    have hstep_fwd : Reachable (gateDigraph G)
        ⟨2 * (G.head e).val, by have := (G.head e).isLt; omega⟩
        ⟨2 * (G.head e).val + 1, by have := (G.head e).isLt; omega⟩ :=
      Reachable.step ⟨(G.head e).val, by omega⟩
        (by apply Fin.ext; simp [gateDigraph, (G.head e).isLt])
        (by apply Fin.ext; simp [gateDigraph, (G.head e).isLt])
        (Reachable.refl _)
    rw [ht.intra_iff ⟨(G.head e).val, by omega⟩]
    have ht_h : ((gateDigraph G).tail ⟨(G.head e).val, by omega⟩).val = 2 * (G.head e).val := by
      simp [gateDigraph, (G.head e).isLt]
    have hh_h : ((gateDigraph G).head ⟨(G.head e).val, by omega⟩).val =
        2 * (G.head e).val + 1 := by
      simp [gateDigraph, (G.head e).isLt]
    rw [ht_h, hh_h]
    exact (ht.equiv_iff _ _).mpr ⟨hstep_fwd, hstep_back⟩

/-- Every feasible circulation on `G` vanishes on every inter-SCC arc
(`comp[tail e] < comp[head e]`). -/
theorem circulation_zero_inter_scc {n m : ℕ} (G : MathDigraph n m) (c : Capacities G)
    {comp : Fin n → ℕ} (htop : ∀ e : Fin m, comp (G.tail e) ≤ comp (G.head e))
    {x : Fin m → ℝ} (hx : IsCirculation G c x)
    {e : Fin m} (hlt : comp (G.tail e) < comp (G.head e)) :
    x e = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v => comp v ≤ comp (G.tail e))
  have hsum_zero : ∑ v ∈ S, (G.outFlow x v - G.inFlow x v) = 0 :=
    Finset.sum_eq_zero (fun v _ => by rw [hx.balanced v, sub_self])
  have hsum_eq : ∑ v ∈ S, (G.outFlow x v - G.inFlow x v) =
      ∑ e' : Fin m, x e' * ((if G.tail e' ∈ S then (1 : ℝ) else 0) -
        (if G.head e' ∈ S then (1 : ℝ) else 0)) := by
    have h1 : ∑ v ∈ S, G.outFlow x v =
        ∑ e' : Fin m, x e' * (if G.tail e' ∈ S then (1 : ℝ) else 0) := by
      have h := G.sum_outFlow_mul x (fun v => if v ∈ S then (1 : ℝ) else 0)
      rw [← h]
      calc ∑ v ∈ S, G.outFlow x v
          = ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ S), G.outFlow x v := by
              congr 1; ext v; simp
        _ = ∑ v : Fin n, if v ∈ S then G.outFlow x v else 0 := Finset.sum_filter _ _
        _ = ∑ v : Fin n, (if v ∈ S then (1 : ℝ) else 0) * G.outFlow x v :=
            Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
    have h2 : ∑ v ∈ S, G.inFlow x v =
        ∑ e' : Fin m, x e' * (if G.head e' ∈ S then (1 : ℝ) else 0) := by
      have h := G.sum_inFlow_mul x (fun v => if v ∈ S then (1 : ℝ) else 0)
      rw [← h]
      calc ∑ v ∈ S, G.inFlow x v
          = ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ S), G.inFlow x v := by
              congr 1; ext v; simp
        _ = ∑ v : Fin n, if v ∈ S then G.inFlow x v else 0 := Finset.sum_filter _ _
        _ = ∑ v : Fin n, (if v ∈ S then (1 : ℝ) else 0) * G.inFlow x v :=
            Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
    rw [Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun e' _ => by ring)
  rw [hsum_eq] at hsum_zero
  have hterm_nn : ∀ e' : Fin m,
      0 ≤ x e' * ((if G.tail e' ∈ S then (1 : ℝ) else 0) -
        (if G.head e' ∈ S then (1 : ℝ) else 0)) := by
    intro e'
    have hle := htop e'
    by_cases ht' : G.tail e' ∈ S
    · by_cases hh' : G.head e' ∈ S
      · simp [ht', hh']
      · simp [ht', hh', hx.nonneg e']
    · have hh' : G.head e' ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
        omega
      simp [ht', hh']
  have he_le : x e * ((if G.tail e ∈ S then (1 : ℝ) else 0) -
      (if G.head e ∈ S then (1 : ℝ) else 0)) ≤ 0 := by
    have hle := Finset.single_le_sum (fun e' _ => hterm_nn e') (Finset.mem_univ e)
    rwa [hsum_zero] at hle
  have ht_in : G.tail e ∈ S := by simp [S]
  have hh_out : G.head e ∉ S := by simp [S]; omega
  simp only [ht_in, hh_out, ↓reduceIte, sub_zero, mul_one] at he_le
  linarith [hx.nonneg e]

/-! ## 4. Explicit-`φ` Infinite-Capacity Zeroing Lemma -/

/-- Explicit-`φ` version of `DualCert.zero_inf_dualCert`: the constructed certificate uses
the EXACT potential `φ(v) = τ * pOut(v)`. -/
theorem zero_inf_dualCert_phi {n m : ℕ} (G : MathDigraph n m) (c : Capacities G)
    (hm_pos : 0 < m)
    {ℓ : Fin m → ℝ} {zV : Fin n → ℝ} {zE : Fin m → ℝ}
    (hz : IsGateCirc G c zV zE) (pIn pOut : Fin n → ℝ) {τ gap : ℝ}
    (_hgap_nonneg : 0 ≤ gap)
    (hgap : gateK G c ℓ pIn pOut τ - ∑ e : Fin m, zE e * ℓ e ≤ gap) :
    ∃ yV yE,
      IsDualCert G c ℓ yV yE (fun v => τ * pOut v) ∧
      dualObj G c yV yE ≤ (∑ e : Fin m, zE e * ℓ e) + (5 / 4 : ℝ) * gap := by
  have hcBar_pos : 0 < cBar G c := cBar_pos_of_pos_m G c hm_pos
  let yTV : Fin n → ℝ := fun v => max (τ * (pOut v - pIn v)) 0
  let yTE : Fin m → ℝ := fun e => max (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e))) 0
  let φ : Fin n → ℝ := fun v => τ * pOut v
  have hyTV_nn : ∀ v, 0 ≤ yTV v := fun _ => le_max_right _ _
  have hyTE_nn : ∀ e, 0 ≤ yTE e := fun _ => le_max_right _ _
  have hcov_tilde : ∀ e : Fin m,
      ℓ e ≤ yTV (G.head e) + yTE e + φ (G.tail e) - φ (G.head e) := fun e => by
    have h1 : τ * (pOut (G.head e) - pIn (G.head e)) ≤ yTV (G.head e) := le_max_left _ _
    have h2 : ℓ e - τ * (pOut (G.tail e) - pIn (G.head e)) ≤ yTE e := le_max_left _ _
    dsimp only [φ]; linarith
  have hcs : ∑ e : Fin m, zE e * ℓ e ≤
      (∑ v : Fin n, zV v * yTV v) + (∑ e : Fin m, zE e * yTE e) := by
    have hV : ∑ v : Fin n, zV v * (τ * (pOut v - pIn v)) ≤ ∑ v : Fin n, zV v * yTV v :=
      Finset.sum_le_sum (fun v _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hz.zV_nonneg v))
    have hE : ∑ e : Fin m, zE e * (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e))) ≤
        ∑ e : Fin m, zE e * yTE e :=
      Finset.sum_le_sum (fun e _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hz.zE_nonneg e))
    have htel := hz.potential_sum_zero pIn pOut
    have hsum_eq : (∑ v : Fin n, zV v * (τ * (pOut v - pIn v))) +
        (∑ e : Fin m, zE e * (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e)))) =
        (∑ e : Fin m, zE e * ℓ e) -
          τ * ((∑ v : Fin n, zV v * (pIn v - pOut v)) +
            (∑ e : Fin m, zE e * (pOut (G.tail e) - pIn (G.head e)))) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have hV' : ∑ v : Fin n, zV v * (τ * (pOut v - pIn v)) =
          -(∑ v : Fin n, τ * (zV v * (pIn v - pOut v))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hE' : ∑ e : Fin m, zE e * (ℓ e - τ * (pOut (G.tail e) - pIn (G.head e))) =
          (∑ e : Fin m, zE e * ℓ e) -
            ∑ e : Fin m, τ * (zE e * (pOut (G.tail e) - pIn (G.head e))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun e _ => by ring)
      linarith
    rw [htel, mul_zero, sub_zero] at hsum_eq
    linarith
  have hslack_le : (∑ v : Fin n, (cGateV G c v - zV v) * yTV v) +
      (∑ e : Fin m, (cGateE G c e - zE e) * yTE e) ≤ gap := by
    have hdecomp : (∑ v : Fin n, (cGateV G c v - zV v) * yTV v) +
        (∑ e : Fin m, (cGateE G c e - zE e) * yTE e) =
        gateK G c ℓ pIn pOut τ -
          ((∑ v : Fin n, zV v * yTV v) + (∑ e : Fin m, zE e * yTE e)) := by
      unfold gateK
      have hV : ∑ v : Fin n, (cGateV G c v - zV v) * yTV v =
          (∑ v : Fin n, cGateV G c v * yTV v) - ∑ v : Fin n, zV v * yTV v := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun v _ => by ring)
      have hE : ∑ e : Fin m, (cGateE G c e - zE e) * yTE e =
          (∑ e : Fin m, cGateE G c e * yTE e) - ∑ e : Fin m, zE e * yTE e := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun e _ => by ring)
      dsimp only [yTV, yTE] at hV hE ⊢
      linarith
    linarith
  let S_inf : ℝ :=
    (∑ v : Fin n, if c.cV v = none then yTV v else 0) +
      (∑ e : Fin m, if c.cE e = none then yTE e else 0)
  have hS_inf_nn : 0 ≤ S_inf :=
    add_nonneg
      (Finset.sum_nonneg fun v _ => by split_ifs <;> first | exact hyTV_nn v | exact le_rfl)
      (Finset.sum_nonneg fun e _ => by split_ifs <;> first | exact hyTE_nn e | exact le_rfl)
  have h4cBar_S : 4 * cBar G c * S_inf ≤ gap := by
    have hV_lb : 4 * cBar G c * (∑ v : Fin n, if c.cV v = none then yTV v else 0) ≤
        ∑ v : Fin n, (cGateV G c v - zV v) * yTV v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · have hcg : cGateV G c v = 5 * cBar G c := by simp [cGateV, hv]
        rw [hcg]; nlinarith [hz.zV_le_cBar v, hyTV_nn v]
      · rw [mul_zero]; exact mul_nonneg (by linarith [hz.zV_le v]) (hyTV_nn v)
    have hE_lb : 4 * cBar G c * (∑ e : Fin m, if c.cE e = none then yTE e else 0) ≤
        ∑ e : Fin m, (cGateE G c e - zE e) * yTE e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      split_ifs with he
      · have hcg : cGateE G c e = 5 * cBar G c := by simp [cGateE, he]
        rw [hcg]; nlinarith [hz.zE_le_cBar e, hyTE_nn e]
      · rw [mul_zero]; exact mul_nonneg (by linarith [hz.zE_le e]) (hyTE_nn e)
    dsimp only [S_inf]; linarith
  let yV : Fin n → ℝ := fun v => if (c.cV v).isSome then yTV v + S_inf else 0
  let yE : Fin m → ℝ := fun e => if (c.cE e).isSome then yTE e + S_inf else 0
  refine ⟨yV, yE, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v; dsimp only [yV]; split_ifs <;> linarith [hyTV_nn v]
  · intro e; dsimp only [yE]; split_ifs <;> linarith [hyTE_nn e]
  · intro v hv; simp [yV, hv]
  · intro e he; simp [yE, he]
  · intro e
    have hy_ge : yTV (G.head e) + yTE e ≤ yV (G.head e) + yE e := by
      cases hv : c.cV (G.head e) with
      | some r =>
        cases he : c.cE e with
        | some s => simp only [yV, yE, hv, he, Option.isSome_some, ↓reduceIte]; linarith
        | none =>
          have hleS : yTE e ≤ S_inf := by
            have h1 : yTE e ≤ ∑ e' : Fin m, if c.cE e' = none then yTE e' else 0 := by
              simpa [he] using Finset.single_le_sum
                (f := fun e' : Fin m => if c.cE e' = none then yTE e' else 0)
                (fun e' _ => by split_ifs <;> first | exact hyTE_nn e' | exact le_rfl)
                (Finset.mem_univ e)
            have h2 : 0 ≤ ∑ v : Fin n, if c.cV v = none then yTV v else 0 :=
              Finset.sum_nonneg fun v _ => by
                split_ifs <;> first | exact hyTV_nn v | exact le_rfl
            dsimp only [S_inf]; linarith
          simp only [yV, yE, hv, he, Option.isSome_some, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, add_zero]
          linarith
      | none =>
        rcases c.arc_finite e with hce | hcv
        · cases he : c.cE e with
          | none => simp [he] at hce
          | some s =>
            have hleS : yTV (G.head e) ≤ S_inf := by
              have h1 : yTV (G.head e) ≤ ∑ v : Fin n, if c.cV v = none then yTV v else 0 := by
                simpa [hv] using Finset.single_le_sum
                  (f := fun v : Fin n => if c.cV v = none then yTV v else 0)
                  (fun v _ => by split_ifs <;> first | exact hyTV_nn v | exact le_rfl)
                  (Finset.mem_univ (G.head e))
              have h2 : 0 ≤ ∑ e' : Fin m, if c.cE e' = none then yTE e' else 0 :=
                Finset.sum_nonneg fun e' _ => by
                  split_ifs <;> first | exact hyTE_nn e' | exact le_rfl
              dsimp only [S_inf]; linarith
            simp only [yV, yE, hv, he, Option.isSome_some, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, zero_add]
            linarith
        · simp [hv] at hcv
    linarith [hcov_tilde e]
  · have hobj_le : dualObj G c yV yE ≤ gateK G c ℓ pIn pOut τ + cBar G c * S_inf := by
      unfold dualObj gateK cBar
      have hV_le : ∑ v : Fin n, (c.cV v).toReal * yV v ≤
          (∑ v : Fin n, cGateV G c v * yTV v) + (∑ v : Fin n, (c.cV v).toReal) * S_inf := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        cases hv : c.cV v with
        | none =>
          simp only [yV, hv, Cap.toReal_none, zero_mul, add_zero, cGateV]
          exact mul_nonneg (by linarith [cBar_nonneg G c]) (hyTV_nn v)
        | some r =>
          simp only [yV, hv, Cap.toReal_some, Option.isSome_some, ↓reduceIte, cGateV]; linarith
      have hE_le : ∑ e : Fin m, (c.cE e).toReal * yE e ≤
          (∑ e : Fin m, cGateE G c e * yTE e) + (∑ e : Fin m, (c.cE e).toReal) * S_inf := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        cases he : c.cE e with
        | none =>
          simp only [yE, he, Cap.toReal_none, zero_mul, add_zero, cGateE]
          exact mul_nonneg (by linarith [cBar_nonneg G c]) (hyTE_nn e)
        | some r =>
          simp only [yE, he, Cap.toReal_some, Option.isSome_some, ↓reduceIte, cGateE]; linarith
      dsimp only [yTV, yTE] at hV_le hE_le
      linarith
    linarith

/-! ## 5. Degenerate Case (`hasPosIntra = 0`) -/

/-- Sum of `ellNum` over `0..m-1` for `K_top` in the degenerate case. -/
def dcSumEll (ellNum : List ℕ) (m : ℕ) : ℕ :=
  (List.range m).foldl (fun acc e => acc + ellNum.getD e 0) 0

/-- Degenerate-case extractor when no intra-SCC arc has positive length:
sets `φ₀ ≡ 0`, `K_top = (∑ e, ellNum[e]) / D_ell`, `φ(v) = K_top * (numComps - compGate[2v])`. -/
def dcDegenerate (x : DualCertFlat) (numComps : ℕ) (compGate : List ℕ) : DualCertOut :=
  let n := x.1.1
  let m := x.1.2.1
  let D_ell := x.1.2.2.2.1
  let ellNum := x.2.2.2.2.2
  let kTop := dcSumEll ellNum m
  let phiPos := (List.range n).map fun v => kTop * (numComps - compGate.getD (2 * v) 0)
  let phiNeg := (List.range n).map fun _ => (0 : ℕ)
  ((1, D_ell), (phiPos, phiNeg))

private theorem dcSumEll_eq (I : DualCertData) :
    dcSumEll (List.ofFn I.ellNum) I.d.m = ∑ e : Fin I.d.m, I.ellNum e := by
  unfold dcSumEll
  have hfold : ∀ k : ℕ, k ≤ I.d.m →
      (List.range k).foldl (fun acc e => acc + (List.ofFn I.ellNum).getD e 0) 0 =
        ∑ e ∈ (Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k), I.ellNum e := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hget : (List.ofFn I.ellNum).getD k 0 = I.ellNum ⟨k, by omega⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      rw [hget]
      have hfilt : (Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k + 1) =
          insert ⟨k, by omega⟩
            ((Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k)) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), Nat.add_comm]
  have h := hfold I.d.m le_rfl
  simpa using h

/-- Correctness of `dcDegenerate`: when every intra-SCC arc has `ellNum e = 0`,
`dcDegenerate` produces an exact zero-cost dual certificate (`dualObj = 0`). -/
theorem dcDegenerate_accepts (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo)
    (hzero : ∀ e : Fin I.d.m, topo.2.2.getD (I.d.n + e.val) 0 = 1 → I.ellNum e = 0) :
    let out := dcDegenerate I.toFlat topo.1 topo.2.1
    out.1.1 = 1 ∧ I.Accepts hI out := by
  intro out
  refine ⟨rfl, hI.D_ell_pos, by simp [out, dcDegenerate, DualCertData.toFlat],
    by simp [out, dcDegenerate, DualCertData.toFlat], ?_⟩
  let G := I.d.toDigraph
  let c := I.d.toCapacities hI.d_valid
  let comp : Fin I.d.n → ℕ := fun v => topo.2.1.getD (2 * v.val) 0
  have htop : ∀ e : Fin I.d.m, comp (G.tail e) ≤ comp (G.head e) := fun e => gateTopo_le G ht e
  have hintra : ∀ e : Fin I.d.m, comp (G.tail e) = comp (G.head e) →
      I.ellReal e ≤ (0 : ℝ) + 0 + 0 - 0 := by
    intro e heq
    have hi : topo.2.2.getD (I.d.n + e.val) 0 = 1 := (gateTopo_intra_iff G ht e).mpr heq
    have hz : I.ellNum e = 0 := hzero e hi
    simp [DualCertData.ellReal, hz]
  have hcert := topological_shift_dualCert G c comp topo.1 htop
    (yV := fun _ => 0) (yE := fun _ => 0) (φ₀ := fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) hintra
  have hphi_eq : out.phi =
      (fun u : Fin I.d.n => (0 : ℝ) +
        (∑ e : Fin I.d.m, max (I.ellReal e + 0 - 0) 0) * ((topo.1 : ℝ) - (comp u : ℝ))) := by
    funext u
    have hcomp_le : comp u ≤ topo.1 :=
      le_of_lt (ht.comp_lt ⟨2 * u.val, by omega⟩)
    have hK : (∑ e : Fin I.d.m, max (I.ellReal e + 0 - 0) 0) =
        ((dcSumEll (List.ofFn I.ellNum) I.d.m : ℕ) : ℝ) / (I.D_ell : ℝ) := by
      rw [dcSumEll_eq I, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [add_zero, sub_zero, max_eq_left (DualCertData.Valid.ellReal_nonneg I hI e)]
      rfl
    rw [hK, zero_add]
    unfold DualCertOut.phi
    dsimp only [out, dcDegenerate, DualCertData.toFlat]
    have hpos_get : ((List.range I.d.n).map fun v =>
        dcSumEll (List.ofFn I.ellNum) I.d.m * (topo.1 - topo.2.1.getD (2 * v) 0)).getD u.val 0 =
        dcSumEll (List.ofFn I.ellNum) I.d.m * (topo.1 - topo.2.1.getD (2 * u.val) 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map, List.getElem_range]
    have hneg_get : ((List.range I.d.n).map fun _ => (0 : ℕ)).getD u.val 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map]
    rw [hpos_get, hneg_get]
    dsimp only [comp] at hcomp_le ⊢
    simp only [Nat.cast_zero, sub_zero, Nat.cast_mul, Nat.cast_sub hcomp_le]
    ring
  refine ⟨fun _ => 0, fun _ => 0, hphi_eq ▸ hcert, ?_⟩
  have hobj0 : dualObj G c (fun _ => 0) (fun _ => 0) = 0 := by simp [dualObj]
  rw [hobj0]
  have hc0 : 0 ≤ circCost G c I.ellReal := circCost_nonneg G c I.ellReal
  linarith [hI.deltaReal_pos]

/-! ## 6. Non-Degenerate Active-Gate `CircData` & Flat Stream Emitter -/

/-- Intra-SCC active-arc indices `actArcs ⊆ {0..n+m-1}` in ascending order. -/
def dcActArcs (n m : ℕ) (intraMaskGate : List ℕ) : List ℕ :=
  (List.range (n + m)).filter fun a => decide (intraMaskGate.getD a 0 = 1)

/-- Intra-SCC finite-capacity sum `cBarInNum = ∑_{v} cVNum[v] + ∑_{e ∈ E_in} cENum[e]`. -/
def dcCBarInNum (x : DualCertFlat) (intraMaskGate : List ℕ) : ℕ :=
  let n := x.1.1
  let m := x.1.2.1
  let cVNum := x.2.2.2.1
  let cENum := x.2.2.2.2.1
  let sV := (List.range n).foldl (fun acc v => acc + cVNum.getD v 0) 0
  let sE := (List.range m).foldl (fun acc e =>
    if intraMaskGate.getD (n + e) 0 = 1 then acc + cENum.getD e 0 else acc) 0
  sV + sE

/-- Maximum `ellNum[e]` over `0..m-1`. -/
def dcEllMax (ellNum : List ℕ) (m : ℕ) : ℕ :=
  (List.range m).foldl (fun acc e => max acc (ellNum.getD e 0)) 0

/-- Whether there exists an intra-SCC original arc with positive length (`0` or `1`). -/
def dcHasPosIntra (x : DualCertFlat) (intraMaskGate : List ℕ) : ℕ :=
  let n := x.1.1
  let m := x.1.2.1
  let ellNum := x.2.2.2.2.2
  (List.range m).foldl (fun acc e =>
    if intraMaskGate.getD (n + e) 0 = 1 ∧ 0 < ellNum.getD e 0 then 1 else acc) 0

/-- Scaling multiplier `dcMult` satisfying all `CircData.Valid` and `10 (u + δ) ≤ U_c` bounds. -/
def dcMult (n m cBarInNum ellMax deltaNum deltaDen : ℕ) : ℕ :=
  max (2 * (n + m) + 2)
    (max (5 * cBarInNum)
      (max ellMax
        (max deltaDen
          (max deltaNum
            (10 * (m * cBarInNum * ellMax + deltaNum) + 1)))))

/-- Common `CircData` grid denominator `U_c = 8 * U * D_ell * deltaDen * dcMult`. -/
def dcU (U D_ell deltaDen mult : ℕ) : ℕ :=
  8 * U * D_ell * deltaDen * mult

/-- Compacted active-gate arc arrays built in RAM for both `CircData` emission and
postprocessing: `((mAct, cBarInNum, ellMax, mult, U_c), (aTail, aHead, aCap, aLen, aStart))`. -/
abbrev DcActiveMeta := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev DcActiveArrays := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
abbrev DcActive := DcActiveMeta × DcActiveArrays

/-- Pure functional builder for the compacted active-gate arc arrays. -/
def dcBuildActive (x : DualCertFlat) (intraMaskGate hCirc : List ℕ) : DcActive :=
  let n := x.1.1
  let m := x.1.2.1
  let U := x.1.2.2.1
  let D_ell := x.1.2.2.2.1
  let deltaNum := x.1.2.2.2.2.1
  let deltaDen := x.1.2.2.2.2.2
  let tail := x.2.1
  let head := x.2.2.1
  let cVNum := x.2.2.2.1
  let cENum := x.2.2.2.2.1
  let ellNum := x.2.2.2.2.2
  let cBarIn := dcCBarInNum x intraMaskGate
  let lMax := dcEllMax ellNum m
  let mult := dcMult n m cBarIn lMax deltaNum deltaDen
  let Uc := dcU U D_ell deltaDen mult
  let arcs := dcActArcs n m intraMaskGate
  let mAct := arcs.length
  let aTail := (List.range mAct).map fun k =>
    let a := arcs.getD k 0
    if a < n then 2 * a else 2 * tail.getD (a - n) 0 + 1
  let aHead := (List.range mAct).map fun k =>
    let a := arcs.getD k 0
    if a < n then 2 * a + 1 else 2 * head.getD (a - n) 0
  let aCap := (List.range mAct).map fun k =>
    let a := arcs.getD k 0
    if a < n then
      let r := cVNum.getD a 0; if r = 0 then 5 * cBarIn else r
    else
      let r := cENum.getD (a - n) 0; if r = 0 then 5 * cBarIn else r
  let aLen := (List.range mAct).map fun k =>
    let a := arcs.getD k 0
    if a < n then 0 else ellNum.getD (a - n) 0
  let aStart := (List.range mAct).map fun k =>
    let a := arcs.getD k 0
    hCirc.getD a 0
  ((mAct, cBarIn, lMax, mult, Uc), (aTail, aHead, aCap, aLen, aStart))

/-- Exact flat stream length of `Code.encode (Value := ℕ) dcCircData.sections`:
`43 + 12 * mAct + 6 * n`. -/
def dcCircStreamLen (n mAct : ℕ) : ℕ := 43 + 12 * mAct + 6 * n

/-- Word `idx` of `Code.encode (Value := ℕ) dcCircData.sections`, computable in `O(1)` time. -/
def dcEmitCircWord (z : DualCertMeta × DcActive) (idx : ℕ) : ℕ :=
  let n := z.1.1
  let U := z.1.2.2.1
  let D_ell := z.1.2.2.2.1
  let deltaNum := z.1.2.2.2.2.1
  let deltaDen := z.1.2.2.2.2.2
  let mAct := z.2.1.1
  let mult := z.2.1.2.2.2.1
  let Uc := z.2.1.2.2.2.2
  let epsC := U * D_ell * deltaDen * mult
  let uOverU := 8 * D_ell * deltaDen * mult
  let uOverDell := 8 * U * deltaDen * mult
  let gammaNum := deltaNum * (8 * U * D_ell * mult)
  let aTail := z.2.2.1
  let aHead := z.2.2.2.1
  let aCap := z.2.2.2.2.1
  let aLen := z.2.2.2.2.2.1
  let aStart := z.2.2.2.2.2.2
  let eEnd := 9 + 9 * mAct
  let vEnd := eEnd + 1 + 6 * n
  let gStart := vEnd + 5
  let gEnd := gStart + 3 * mAct
  let cStart := gEnd + 5
  if idx < 9 then
    if idx = 0 then 7
    else if idx = 1 then 1
    else if idx = 2 then 5
    else if idx = 3 then 2 * n
    else if idx = 4 then mAct
    else if idx = 5 then Uc
    else if idx = 6 then epsC
    else if idx = 7 then 1
    else mAct
  else if idx < eEnd then
    let off := idx - 9
    let k := off / 9
    let r := off % 9
    if r = 0 then 8
    else if r = 1 then aTail.getD k 0
    else if r = 2 then aHead.getD k 0
    else if r = 5 then aCap.getD k 0 * uOverU
    else if r = 7 then aStart.getD k 0
    else 0
  else if idx < vEnd then
    if idx = eEnd then 2 * n
    else
      let off := idx - (eEnd + 1)
      if off % 3 = 0 then 2 else 0
  else if idx < gStart then
    let r := idx - vEnd
    if r = 0 then 1
    else if r = 1 then 2
    else if r = 2 then 2
    else if r = 3 then 1
    else mAct
  else if idx < gEnd then
    let off := idx - gStart
    let k := off / 3
    let r := off % 3
    let l := aLen.getD k 0
    if r = 0 then 2
    else if r = 1 then (if 0 < l then 0 else 1)
    else (if 0 < l then l * uOverDell else 1)
  else if idx < cStart then
    let r := idx - gEnd
    if r = 0 then 2
    else if r = 1 then 1
    else if r = 2 then 0
    else if r = 3 then 1
    else 0
  else
    let r := idx - cStart
    if r = 0 then 6
    else if r = 1 then 1
    else if r = 2 then 4
    else if r = 3 then 3
    else if r = 4 then 0
    else if r = 5 then 0
    else if r = 6 then 0
    else if r = 7 then 3
    else if r = 8 then 1
    else if r = 9 then gammaNum
    else if r = 10 then 0
    else if r = 11 then 3
    else if r = 12 then 2
    else if r = 13 then 0
    else if r = 14 then 1
    else if r = 15 then 3
    else if r = 16 then 1
    else if r = 17 then Uc
    else if r = 18 then 0
    else if r = 19 then 3
    else if r = 20 then 4
    else if r = 21 then 3
    else 2

/-- Full emitted flat `CircInput` stream. -/
def dcEmitCircStream (z : DualCertMeta × DcActive) : List ℕ :=
  (List.range (dcCircStreamLen z.1.1 z.2.1.1)).map (dcEmitCircWord z)

/-! ### Mathematical `CircData` & Intra-SCC Subgraph Correspondence -/

/-- Intra-SCC original arcs `E_in ⊆ Fin I.d.m` (in ascending order). -/
def dcIntraOrigArcs (I : DualCertData) (topo : SccTopoOut) : List (Fin I.d.m) :=
  (List.finRange I.d.m).filter fun e => decide (topo.2.2.getD (I.d.n + e.val) 0 = 1)

/-- Intra-SCC subgraph `G_in` of `I.d.toDigraph`. -/
def dcIntraGraph (I : DualCertData) (topo : SccTopoOut) :
    MathDigraph I.d.n (dcIntraOrigArcs I topo).length where
  tail k := I.d.tail ((dcIntraOrigArcs I topo)[k.val]'k.isLt)
  head k := I.d.head ((dcIntraOrigArcs I topo)[k.val]'k.isLt)

/-- Restricted capacities `c_in` on `G_in`. -/
noncomputable def dcIntraCaps (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut) :
    Capacities (dcIntraGraph I topo) where
  cV v := (I.d.toCapacities hI.d_valid).cV v
  cE k := (I.d.toCapacities hI.d_valid).cE ((dcIntraOrigArcs I topo)[k.val]'k.isLt)
  cV_pos v := (I.d.toCapacities hI.d_valid).cV_pos v
  cE_pos _ := (I.d.toCapacities hI.d_valid).cE_pos _
  arc_finite _ := (I.d.toCapacities hI.d_valid).arc_finite _

/-- Restricted arc lengths `ℓ_in` on `G_in`. -/
noncomputable def dcIntraEll (I : DualCertData) (topo : SccTopoOut) :
    Fin (dcIntraOrigArcs I topo).length → ℝ :=
  fun k => I.ellReal ((dcIntraOrigArcs I topo)[k.val]'k.isLt)

/-- Exact identity `dcCBarInNum = d.U * cBar G_in c_in`. -/
theorem dcCBarInNum_eq (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut) :
    ((dcCBarInNum I.toFlat topo.2.2 : ℕ) : ℝ) =
      (I.d.U : ℝ) * cBar (dcIntraGraph I topo) (dcIntraCaps I hI topo) := by
  have hU_ne : (I.d.U : ℝ) ≠ 0 := ne_of_gt hI.d_valid.U_pos_real
  have hsV : ((List.range I.d.n).foldl
      (fun acc v => acc + (List.ofFn I.d.cVNum).getD v 0) 0 : ℕ) =
      ∑ v : Fin I.d.n, I.d.cVNum v := by
    have hfold : ∀ k : ℕ, k ≤ I.d.n →
        (List.range k).foldl (fun acc v => acc + (List.ofFn I.d.cVNum).getD v 0) 0 =
          ∑ v ∈ (Finset.univ : Finset (Fin I.d.n)).filter (fun v => v.val < k), I.d.cVNum v := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
        have hf : (Finset.univ : Finset (Fin I.d.n)).filter (fun v => v.val < k + 1) =
            insert ⟨k, by omega⟩
              ((Finset.univ : Finset (Fin I.d.n)).filter (fun v => v.val < k)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hf, Finset.sum_insert (by simp), Nat.add_comm]
    simpa using hfold I.d.n le_rfl
  have hsE : ((List.range I.d.m).foldl
      (fun acc e => if topo.2.2.getD (I.d.n + e) 0 = 1 then
        acc + (List.ofFn I.d.cENum).getD e 0 else acc) 0 : ℕ) =
      ∑ k : Fin (dcIntraOrigArcs I topo).length,
        I.d.cENum ((dcIntraOrigArcs I topo)[k.val]'k.isLt) := by
    have hfold : ∀ k : ℕ, k ≤ I.d.m →
        (List.range k).foldl (fun acc e => if topo.2.2.getD (I.d.n + e) 0 = 1 then
          acc + (List.ofFn I.d.cENum).getD e 0 else acc) 0 =
          ∑ e ∈ (Finset.univ : Finset (Fin I.d.m)).filter
            (fun e => e.val < k ∧ topo.2.2.getD (I.d.n + e.val) 0 = 1), I.d.cENum e := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        by_cases hi : topo.2.2.getD (I.d.n + k) 0 = 1
        · rw [if_pos hi, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
          have hf : (Finset.univ : Finset (Fin I.d.m)).filter
              (fun e => e.val < k + 1 ∧ topo.2.2.getD (I.d.n + e.val) 0 = 1) =
              insert ⟨k, by omega⟩ ((Finset.univ : Finset (Fin I.d.m)).filter
                (fun e => e.val < k ∧ topo.2.2.getD (I.d.n + e.val) 0 = 1)) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            constructor
            · rintro ⟨hlt, h1⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h' | rfl
              · exact Or.inr ⟨h', h1⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨h', h1⟩)
              · exact ⟨Nat.lt_succ_self _, hi⟩
              · exact ⟨by omega, h1⟩
          rw [hf, Finset.sum_insert (by simp), Nat.add_comm]
        · rw [if_neg hi]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, h1⟩; exact ⟨by omega, h1⟩
          · rintro ⟨hlt, h1⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h' | heq
            · exact ⟨h', h1⟩
            · rw [heq] at h1; exact absurd h1 hi
    have h1 := hfold I.d.m le_rfl
    have hfilt : (Finset.univ : Finset (Fin I.d.m)).filter
        (fun e => e.val < I.d.m ∧ topo.2.2.getD (I.d.n + e.val) 0 = 1) =
        (Finset.univ : Finset (Fin I.d.m)).filter
          (fun e => topo.2.2.getD (I.d.n + e.val) 0 = 1) := by
      ext e; simp
    rw [hfilt] at h1
    rw [h1]
    symm
    have hnd : (dcIntraOrigArcs I topo).Nodup := (List.nodup_finRange I.d.m).filter _
    refine Finset.sum_nbij (fun k : Fin (dcIntraOrigArcs I topo).length =>
      (dcIntraOrigArcs I topo)[k.val]'k.isLt) ?_ ?_ ?_ ?_
    · intro k _
      have hm := List.getElem_mem k.isLt
      simp only [dcIntraOrigArcs, List.mem_filter, decide_eq_true_eq] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.2
    · intro a _ b _ hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hm : e ∈ dcIntraOrigArcs I topo := by
        simp only [dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact he
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
    · intro _ _; rfl
  unfold dcCBarInNum DualCertData.toFlat cBar dcIntraCaps
  dsimp only
  rw [hsV, hsE, Nat.cast_add, mul_add, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
    dsimp only [DirectedCutData.toSpectralData]
    by_cases hv : I.d.cVNum v = 0
    · simp [hv]
    · simp [hv, mul_div_cancel₀ _ hU_ne]
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
    dsimp only [DirectedCutData.toSpectralData]
    by_cases he : I.d.cENum ((dcIntraOrigArcs I topo)[k.val]'k.isLt) = 0
    · simp [he]
    · simp [he, mul_div_cancel₀ _ hU_ne]

/-- Exact identity `dcEllMax = I.ellMax`. -/
theorem dcEllMax_eq (I : DualCertData) :
    dcEllMax (List.ofFn I.ellNum) I.d.m = I.ellMax := by
  unfold dcEllMax DualCertData.ellMax
  have hfold : ∀ k : ℕ, k ≤ I.d.m →
      (List.range k).foldl (fun acc e => max acc ((List.ofFn I.ellNum).getD e 0)) 0 =
        ((Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k)).sup I.ellNum := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hf : (Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k + 1) =
          insert ⟨k, by omega⟩
            ((Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k)) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hf, Finset.sup_insert]
      exact max_comm _ _
  simpa using hfold I.d.m le_rfl

/-- Exact characterization of `dcHasPosIntra`. -/
theorem dcHasPosIntra_eq_one_iff (I : DualCertData) (topo : SccTopoOut) :
    dcHasPosIntra I.toFlat topo.2.2 = 1 ↔
      ∃ e : Fin I.d.m, topo.2.2.getD (I.d.n + e.val) 0 = 1 ∧ 0 < I.ellNum e := by
  unfold dcHasPosIntra DualCertData.toFlat
  dsimp only
  have hfold : ∀ k : ℕ, k ≤ I.d.m →
      ((List.range k).foldl (fun acc e =>
        if topo.2.2.getD (I.d.n + e) 0 = 1 ∧ 0 < (List.ofFn I.ellNum).getD e 0 then 1 else acc) 0 = 1 ↔
        ∃ e : Fin I.d.m, e.val < k ∧ topo.2.2.getD (I.d.n + e.val) 0 = 1 ∧ 0 < I.ellNum e) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [List.getD_eq_getElem (List.ofFn I.ellNum) 0 (by simp; omega), List.getElem_ofFn]
      by_cases hnow : topo.2.2.getD (I.d.n + k) 0 = 1 ∧ 0 < I.ellNum ⟨k, by omega⟩
      · rw [if_pos hnow]
        exact ⟨fun _ => ⟨⟨k, by omega⟩, Nat.lt_succ_self _, hnow.1, hnow.2⟩, fun _ => rfl⟩
      · rw [if_neg hnow, ih (by omega)]
        constructor
        · rintro ⟨e, hlt, h1, h2⟩; exact ⟨e, by omega, h1, h2⟩
        · rintro ⟨e, hlt, h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h' | heq
          · exact ⟨e, h', h1, h2⟩
          · have he' : e = ⟨k, by omega⟩ := Fin.ext heq
            rw [he'] at h1 h2; exact absurd ⟨h1, h2⟩ hnow
  have h := hfold I.d.m le_rfl
  simpa [Fin.isLt] using h

theorem dcHasPosIntra_01 (x : DualCertFlat) (intraMaskGate : List ℕ) :
    dcHasPosIntra x intraMaskGate = 0 ∨ dcHasPosIntra x intraMaskGate = 1 := by
  unfold dcHasPosIntra
  dsimp only
  have hfold : ∀ (l : List ℕ) (acc : ℕ), (acc = 0 ∨ acc = 1) →
      let r := l.foldl (fun acc e =>
        if intraMaskGate.getD (x.1.1 + e) 0 = 1 ∧ 0 < x.2.2.2.2.2.getD e 0 then 1 else acc) acc
      r = 0 ∨ r = 1 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a l ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      split_ifs
      · exact Or.inr rfl
      · exact h
  exact hfold _ 0 (Or.inl rfl)

/-- Every intra-SCC circulation value equals the full circulation value:
`circCost G_in c_in ℓ_in = circCost G c ℓ`. -/
theorem circCost_intra_eq (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) :
    circCost (dcIntraGraph I topo) (dcIntraCaps I hI topo) (dcIntraEll I topo) =
      circCost I.d.toDigraph (I.d.toCapacities hI.d_valid) I.ellReal := by
  classical
  let G := I.d.toDigraph
  let c := I.d.toCapacities hI.d_valid
  let Gin := dcIntraGraph I topo
  let cin := dcIntraCaps I hI topo
  let ellIn := dcIntraEll I topo
  let arcs := dcIntraOrigArcs I topo
  have hnd : arcs.Nodup := (List.nodup_finRange I.d.m).filter _
  have hmem_iff : ∀ e : Fin I.d.m, e ∈ arcs ↔ topo.2.2.getD (I.d.n + e.val) 0 = 1 := fun e => by
    simp [arcs, dcIntraOrigArcs]
  have hcomp_eq : ∀ e : Fin I.d.m, e ∈ arcs ↔
      topo.2.1.getD (2 * (G.tail e).val) 0 = topo.2.1.getD (2 * (G.head e).val) 0 := fun e =>
    (hmem_iff e).trans (gateTopo_intra_iff G ht e)
  apply le_antisymm
  · -- `circCost Gin ≤ circCost G`: extend any `xin` on `Gin` by `0` outside `arcs`.
    apply csSup_le (circCost_set_nonempty Gin cin ellIn)
    rintro _ ⟨xin, hxin, rfl⟩
    let x : Fin I.d.m → ℝ := fun e =>
      if hm : e ∈ arcs then xin ⟨arcs.idxOf e, List.idxOf_lt_length_iff.mpr hm⟩ else 0
    have hx_get : ∀ k : Fin arcs.length, x (arcs[k.val]'k.isLt) = xin k := fun k => by
      have hm : arcs[k.val]'k.isLt ∈ arcs := List.getElem_mem k.isLt
      simp only [x, dif_pos hm]
      congr 1; apply Fin.ext
      exact List.Nodup.idxOf_getElem hnd k.val k.isLt
    have hx_inflow : ∀ v : Fin I.d.n, G.inFlow x v = Gin.inFlow xin v := fun v => by
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inArcs
      have hsub :
          ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.head e = v), x e =
            ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.head e = v ∧ e ∈ arcs), x e := by
        symm
        refine Finset.sum_subset (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.1) ?_
        intro e he hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hnot
        have hm : e ∉ arcs := fun h => hnot ⟨he, h⟩
        simp [x, hm]
      rw [hsub]
      symm
      refine Finset.sum_nbij (fun k : Fin arcs.length => arcs[k.val]'k.isLt) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk, List.getElem_mem k.isLt⟩
      · intro a _ b _ hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he.2
        refine ⟨⟨idx, hidx⟩, ?_, hget⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gin, dcIntraGraph]
        dsimp only [arcs] at hget
        rw [hget]; exact he.1
      · intro k _; exact (hx_get k).symm
    have hx_outflow : ∀ v : Fin I.d.n, G.outFlow x v = Gin.outFlow xin v := fun v => by
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outArcs
      have hsub :
          ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.tail e = v), x e =
            ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.tail e = v ∧ e ∈ arcs), x e := by
        symm
        refine Finset.sum_subset (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.1) ?_
        intro e he hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hnot
        have hm : e ∉ arcs := fun h => hnot ⟨he, h⟩
        simp [x, hm]
      rw [hsub]
      symm
      refine Finset.sum_nbij (fun k : Fin arcs.length => arcs[k.val]'k.isLt) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk, List.getElem_mem k.isLt⟩
      · intro a _ b _ hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he.2
        refine ⟨⟨idx, hidx⟩, ?_, hget⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gin, dcIntraGraph]
        dsimp only [arcs] at hget
        rw [hget]; exact he.1
      · intro k _; exact (hx_get k).symm
    have hx_circ : IsCirculation G c x := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e; dsimp only [x]; split_ifs with hm
        · exact hxin.nonneg _
        · exact le_rfl
      · intro e; dsimp only [x]; split_ifs with hm
        · have hle := hxin.capE ⟨arcs.idxOf e, List.idxOf_lt_length_iff.mpr hm⟩
          change Cap.leReal _ (c.cE (arcs[arcs.idxOf e]'(List.idxOf_lt_length_iff.mpr hm))) at hle
          rwa [List.getElem_idxOf] at hle
        · cases hce : c.cE e with
          | none => trivial
          | some r => have hp := c.cE_pos e; rw [hce] at hp; exact le_of_lt hp
      · intro v; rw [hx_inflow v, hx_outflow v]; exact hxin.balanced v
      · intro v; rw [hx_inflow v]; exact hxin.capV v
    have hobj : ∑ k : Fin arcs.length, xin k * ellIn k = ∑ e : Fin I.d.m, x e * I.ellReal e := by
      have hsub :
          ∑ e : Fin I.d.m, x e * I.ellReal e =
            ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => e ∈ arcs), x e * I.ellReal e := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro e _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp [x, hnot]
      rw [hsub]
      refine Finset.sum_nbij (fun k : Fin arcs.length => arcs[k.val]'k.isLt) ?_ ?_ ?_ ?_
      · intro k _; simp [List.getElem_mem k.isLt]
      · intro a _ b _ hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
        exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
      · intro k _; rw [hx_get k]; rfl
    rw [hobj]
    exact le_csSup (circCost_set_bddAbove G c I.ellReal) ⟨x, hx_circ, rfl⟩
  · -- `circCost G ≤ circCost Gin`: any circulation `x` on `G` vanishes outside `arcs`.
    apply csSup_le (circCost_set_nonempty G c I.ellReal)
    rintro _ ⟨x, hx, rfl⟩
    have hx_zero : ∀ e : Fin I.d.m, e ∉ arcs → x e = 0 := fun e hnot => by
      have hne : topo.2.1.getD (2 * (G.tail e).val) 0 ≠ topo.2.1.getD (2 * (G.head e).val) 0 :=
        fun heq => hnot ((hcomp_eq e).mpr heq)
      have hlt : topo.2.1.getD (2 * (G.tail e).val) 0 < topo.2.1.getD (2 * (G.head e).val) 0 :=
        lt_of_le_of_ne (gateTopo_le G ht e) hne
      exact circulation_zero_inter_scc G c
        (comp := fun v => topo.2.1.getD (2 * v.val) 0) (gateTopo_le G ht) hx hlt
    let xin : Fin arcs.length → ℝ := fun k => x (arcs[k.val]'k.isLt)
    have hxin_inflow : ∀ v : Fin I.d.n, Gin.inFlow xin v = G.inFlow x v := fun v => by
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inArcs
      have hsub :
          ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.head e = v), x e =
            ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.head e = v ∧ e ∈ arcs), x e := by
        symm
        refine Finset.sum_subset (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.1) ?_
        intro e he hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hnot
        exact hx_zero e (fun hm => hnot ⟨he, hm⟩)
      rw [hsub]
      refine Finset.sum_nbij (fun k : Fin arcs.length => arcs[k.val]'k.isLt) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk, List.getElem_mem k.isLt⟩
      · intro a _ b _ hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he.2
        refine ⟨⟨idx, hidx⟩, ?_, hget⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gin, dcIntraGraph]
        dsimp only [arcs] at hget
        rw [hget]; exact he.1
      · intro _ _; rfl
    have hxin_outflow : ∀ v : Fin I.d.n, Gin.outFlow xin v = G.outFlow x v := fun v => by
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outArcs
      have hsub :
          ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.tail e = v), x e =
            ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => G.tail e = v ∧ e ∈ arcs), x e := by
        symm
        refine Finset.sum_subset (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.1) ?_
        intro e he hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hnot
        exact hx_zero e (fun hm => hnot ⟨he, hm⟩)
      rw [hsub]
      refine Finset.sum_nbij (fun k : Fin arcs.length => arcs[k.val]'k.isLt) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk, List.getElem_mem k.isLt⟩
      · intro a _ b _ hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he.2
        refine ⟨⟨idx, hidx⟩, ?_, hget⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Gin, dcIntraGraph]
        dsimp only [arcs] at hget
        rw [hget]; exact he.1
      · intro _ _; rfl
    have hxin_circ : IsCirculation Gin cin xin :=
      ⟨fun k => hx.nonneg _, fun k => hx.capE _,
       fun v => by rw [hxin_inflow v, hxin_outflow v]; exact hx.balanced v,
       fun v => by rw [hxin_inflow v]; exact hx.capV v⟩
    have hobj : ∑ e : Fin I.d.m, x e * I.ellReal e = ∑ k : Fin arcs.length, xin k * ellIn k := by
      have hsub :
          ∑ e : Fin I.d.m, x e * I.ellReal e =
            ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => e ∈ arcs), x e * I.ellReal e := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro e _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [hx_zero e hnot, zero_mul]
      rw [hsub]
      symm
      refine Finset.sum_nbij (fun k : Fin arcs.length => arcs[k.val]'k.isLt) ?_ ?_ ?_ ?_
      · intro k _; simp [List.getElem_mem k.isLt]
      · intro a _ b _ hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
        exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
      · intro _ _; rfl
    rw [hobj]
    exact le_csSup (circCost_set_bddAbove Gin cin ellIn) ⟨xin, hxin_circ, rfl⟩

/-! ### Active-Gate `CircData` Construction (Non-Degenerate Case) -/

/-- Exact `CircData` corresponding to `dcEmitCircStream` when `dcHasPosIntra = 1`. -/
noncomputable def dcCircData (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut)
    (hcirc : List ℕ) : CircData :=
  let act := dcBuildActive I.toFlat topo.2.2 hcirc
  let n := I.d.n
  let mAct := act.1.1
  let mult := act.1.2.2.2.1
  let Uc := act.1.2.2.2.2
  let epsC := I.d.U * I.D_ell * I.deltaDen * mult
  let uOverU := 8 * I.D_ell * I.deltaDen * mult
  let uOverDell := 8 * I.d.U * I.deltaDen * mult
  let gammaNum := I.deltaNum * (8 * I.d.U * I.D_ell * mult)
  have hmult_pos : 1 ≤ mult := by
    dsimp only [mult, act, dcBuildActive, dcMult]
    exact le_trans (by omega : 1 ≤ 2 * (I.d.n + I.d.m) + 2) (le_max_left _ _)
  have hg_pos : 0 < gammaNum := by
    have h1 := hI.deltaNum_pos; have h2 := hI.d_valid.U_pos; have h3 := hI.D_ell_pos
    dsimp only [gammaNum]; positivity
  have hU_pos : 0 < Uc := by
    have h2 := hI.d_valid.U_pos; have h3 := hI.D_ell_pos; have h4 := hI.deltaDen_pos
    dsimp only [Uc, act, dcBuildActive, dcU]; positivity
  have htail_lt : ∀ k : Fin mAct, act.2.1.getD k.val 0 < 2 * n := fun k => by
    have hk : k.val < (dcActArcs I.d.n I.d.m topo.2.2).length := k.isLt
    have hmem : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk ∈
        dcActArcs I.d.n I.d.m topo.2.2 := List.getElem_mem hk
    have ha_lt : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk < I.d.n + I.d.m :=
      List.mem_range.mp (List.mem_filter.mp hmem).1
    dsimp only [act, dcBuildActive, DualCertData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hk]
    split_ifs with hlt
    · omega
    · have he : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk - I.d.n < I.d.m := by omega
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact he), List.getElem_ofFn]
      have := (I.d.tail ⟨_, he⟩).isLt
      omega
  have hhead_lt : ∀ k : Fin mAct, act.2.2.1.getD k.val 0 < 2 * n := fun k => by
    have hk : k.val < (dcActArcs I.d.n I.d.m topo.2.2).length := k.isLt
    have hmem : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk ∈
        dcActArcs I.d.n I.d.m topo.2.2 := List.getElem_mem hk
    have ha_lt : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk < I.d.n + I.d.m :=
      List.mem_range.mp (List.mem_filter.mp hmem).1
    dsimp only [act, dcBuildActive, DualCertData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hk]
    split_ifs with hlt
    · omega
    · have he : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk - I.d.n < I.d.m := by omega
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact he), List.getElem_ofFn]
      have := (I.d.head ⟨_, he⟩).isLt
      omega
  { n := 2 * n
    m := mAct
    U := Uc
    eps := epsC
    delta := 1
    tail := fun k => ⟨act.2.1.getD k.val 0, htail_lt k⟩
    head := fun k => ⟨act.2.2.1.getD k.val 0, hhead_lt k⟩
    lower := fun _ => 0
    upper := fun k => ((act.2.2.2.1.getD k.val 0 * uOverU : ℕ) : ℤ)
    start := fun k => ((act.2.2.2.2.2.getD k.val 0 : ℕ) : ℤ)
    demand := fun _ => 0
    J := 2
    K := 1
    group := fun k => if 0 < act.2.2.2.2.1.getD k.val 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    coeff := fun k =>
      let l := act.2.2.2.2.1.getD k.val 0
      if 0 < l then l * uOverDell else 1
    block := dcBlockMap
    cost := fun B =>
      have hB : B = ⟨0, by decide⟩ := Subsingleton.elim _ _
      hB ▸ recipBlockCost hg_pos hU_pos }

/-! ### Active-Gate Array Lemmas & `dcCircData_valid` -/

theorem dcActArcs_nodup (n m : ℕ) (intraMaskGate : List ℕ) :
    (dcActArcs n m intraMaskGate).Nodup :=
  (List.nodup_range).filter _

theorem dcActArcs_mem_iff (n m : ℕ) (intraMaskGate : List ℕ) (a : ℕ) :
    a ∈ dcActArcs n m intraMaskGate ↔ a < n + m ∧ intraMaskGate.getD a 0 = 1 := by
  simp [dcActArcs]

theorem dcActArcs_length_le (n m : ℕ) (intraMaskGate : List ℕ) :
    (dcActArcs n m intraMaskGate).length ≤ n + m :=
  (List.length_filter_le _ _).trans (by simp)

theorem dcCBarInNum_pos_of_posIntra (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    1 ≤ dcCBarInNum I.toFlat topo.2.2 := by
  obtain ⟨e, he_intra, _⟩ := (dcHasPosIntra_eq_one_iff I topo).mp hpos
  have heq := dcCBarInNum_eq I hI topo
  have hU : (0 : ℝ) < (I.d.U : ℝ) := hI.d_valid.U_pos_real
  have hmem : e ∈ dcIntraOrigArcs I topo := by
    simp only [dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact he_intra
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  have hpos_m : 0 < (dcIntraOrigArcs I topo).length := Nat.lt_of_le_of_lt (Nat.zero_le _) hidx
  have hcb_pos : 0 < cBar (dcIntraGraph I topo) (dcIntraCaps I hI topo) :=
    cBar_pos_of_pos_m (dcIntraGraph I topo) (dcIntraCaps I hI topo) hpos_m
  have hreal : (0 : ℝ) < (dcCBarInNum I.toFlat topo.2.2 : ℕ) := by
    rw [heq]; exact mul_pos hU hcb_pos
  exact_mod_cast hreal

theorem dcBuildActive_aCap_real (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut)
    (hcirc : List ℕ) (k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length) :
    let act := dcBuildActive I.toFlat topo.2.2 hcirc
    let a := (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt
    ((act.2.2.2.1.getD k.val 0 : ℕ) : ℝ) / (I.d.U : ℝ) =
      if h : a < I.d.n then
        cGateV (dcIntraGraph I topo) (dcIntraCaps I hI topo) ⟨a, h⟩
      else
        let hm : a ∈ dcActArcs I.d.n I.d.m topo.2.2 := List.getElem_mem k.isLt
        have ha_lt : a < I.d.n + I.d.m := ((dcActArcs_mem_iff _ _ _ _).mp hm).1
        have hi : topo.2.2.getD a 0 = 1 := ((dcActArcs_mem_iff _ _ _ _).mp hm).2
        have hmemE : (⟨a - I.d.n, by omega⟩ : Fin I.d.m) ∈ dcIntraOrigArcs I topo := by
          simp only [dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          have : I.d.n + (a - I.d.n) = a := by omega
          rwa [this]
        cGateE (dcIntraGraph I topo) (dcIntraCaps I hI topo)
          ⟨(dcIntraOrigArcs I topo).idxOf ⟨a - I.d.n, by omega⟩,
            List.idxOf_lt_length_iff.mpr hmemE⟩ := by
  intro act a
  have hU_ne : (I.d.U : ℝ) ≠ 0 := ne_of_gt hI.d_valid.U_pos_real
  have hcbar := dcCBarInNum_eq I hI topo
  dsimp only [act, dcBuildActive, DualCertData.toFlat]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ k.isLt]
  by_cases hlt : a < I.d.n
  · rw [dif_pos hlt]
    change ((if a < I.d.n then _ else _ : ℕ) : ℝ) / (I.d.U : ℝ) = _
    rw [if_pos hlt]
    have hgetV : (List.ofFn I.d.cVNum).getD a 0 = I.d.cVNum ⟨a, hlt⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
    rw [hgetV]
    by_cases hv : I.d.cVNum ⟨a, hlt⟩ = 0
    · simp only [hv, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      have hcg : cGateV (dcIntraGraph I topo) (dcIntraCaps I hI topo) ⟨a, hlt⟩ =
          5 * cBar (dcIntraGraph I topo) (dcIntraCaps I hI topo) := by
        unfold cGateV
        have hnone : (dcIntraCaps I hI topo).cV ⟨a, hlt⟩ = none := by
          simp [dcIntraCaps, DirectedCutData.toCapacities, DirectedSpectralData.toCapacities,
            DirectedCutData.toSpectralData, hv]
        simp [hnone]
      rw [hcg, show dcCBarInNum ((I.d.n, I.d.m, I.d.U, I.D_ell, I.deltaNum, I.deltaDen),
          List.ofFn fun e => (I.d.tail e).val, List.ofFn fun e => (I.d.head e).val,
          List.ofFn I.d.cVNum, List.ofFn I.d.cENum, List.ofFn I.ellNum) topo.2.2 =
          dcCBarInNum I.toFlat topo.2.2 from rfl, hcbar]
      field_simp [hU_ne]
    · simp only [hv, ↓reduceIte]
      unfold cGateV
      have hsome : (dcIntraCaps I hI topo).cV ⟨a, hlt⟩ =
          some ((I.d.cVNum ⟨a, hlt⟩ : ℝ) / (I.d.U : ℝ)) := by
        simp [dcIntraCaps, DirectedCutData.toCapacities, DirectedSpectralData.toCapacities,
          DirectedCutData.toSpectralData, hv]
      simp [hsome]
  · rw [dif_neg hlt]
    change ((if a < I.d.n then _ else _ : ℕ) : ℝ) / (I.d.U : ℝ) = _
    rw [if_neg hlt]
    have hm : a ∈ dcActArcs I.d.n I.d.m topo.2.2 := List.getElem_mem k.isLt
    have ha_lt : a < I.d.n + I.d.m := ((dcActArcs_mem_iff _ _ _ _).mp hm).1
    have he_lt : a - I.d.n < I.d.m := by omega
    have hgetE : (List.ofFn I.d.cENum).getD (a - I.d.n) 0 = I.d.cENum ⟨a - I.d.n, he_lt⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [he_lt]), List.getElem_ofFn]
    have hi : topo.2.2.getD a 0 = 1 := ((dcActArcs_mem_iff _ _ _ _).mp hm).2
    have hmemE : (⟨a - I.d.n, he_lt⟩ : Fin I.d.m) ∈ dcIntraOrigArcs I topo := by
      simp only [dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      rw [show I.d.n + (a - I.d.n) = a by omega]; exact hi
    have hidxE : (dcIntraOrigArcs I topo).idxOf ⟨a - I.d.n, he_lt⟩ <
        (dcIntraOrigArcs I topo).length := List.idxOf_lt_length_iff.mpr hmemE
    rw [hgetE]
    by_cases he : I.d.cENum ⟨a - I.d.n, he_lt⟩ = 0
    · simp only [he, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      have hcg : cGateE (dcIntraGraph I topo) (dcIntraCaps I hI topo)
          ⟨(dcIntraOrigArcs I topo).idxOf ⟨a - I.d.n, he_lt⟩, hidxE⟩ =
          5 * cBar (dcIntraGraph I topo) (dcIntraCaps I hI topo) := by
        unfold cGateE
        have hnone : (dcIntraCaps I hI topo).cE
            ⟨(dcIntraOrigArcs I topo).idxOf ⟨a - I.d.n, he_lt⟩, hidxE⟩ = none := by
          simp only [dcIntraCaps, DirectedCutData.toCapacities, DirectedSpectralData.toCapacities,
            DirectedCutData.toSpectralData, List.getElem_idxOf, he, ↓reduceIte]
        simp [hnone]
      rw [hcg, show dcCBarInNum ((I.d.n, I.d.m, I.d.U, I.D_ell, I.deltaNum, I.deltaDen),
          List.ofFn fun e => (I.d.tail e).val, List.ofFn fun e => (I.d.head e).val,
          List.ofFn I.d.cVNum, List.ofFn I.d.cENum, List.ofFn I.ellNum) topo.2.2 =
          dcCBarInNum I.toFlat topo.2.2 from rfl, hcbar]
      field_simp [hU_ne]
    · simp only [he, ↓reduceIte]
      unfold cGateE
      have hsome : (dcIntraCaps I hI topo).cE
          ⟨(dcIntraOrigArcs I topo).idxOf ⟨a - I.d.n, he_lt⟩, hidxE⟩ =
          some ((I.d.cENum ⟨a - I.d.n, he_lt⟩ : ℝ) / (I.d.U : ℝ)) := by
        simp only [dcIntraCaps, DirectedCutData.toCapacities, DirectedSpectralData.toCapacities,
          DirectedCutData.toSpectralData, List.getElem_idxOf, he, ↓reduceIte]
      simp [hsome]

theorem dcBuildActive_aCap_bounds (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (hcirc : List ℕ) (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1)
    (k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length) :
    let act := dcBuildActive I.toFlat topo.2.2 hcirc
    1 ≤ act.2.2.2.1.getD k.val 0 ∧
      act.2.2.2.1.getD k.val 0 ≤ 5 * dcCBarInNum I.toFlat topo.2.2 := by
  intro act
  have hcbar_pos : 1 ≤ dcCBarInNum I.toFlat topo.2.2 := dcCBarInNum_pos_of_posIntra I hI hpos
  have hcbar_eq := dcCBarInNum_eq I hI topo
  have hcap_real := dcBuildActive_aCap_real I hI topo hcirc k
  have hU_pos : (0 : ℝ) < (I.d.U : ℝ) := hI.d_valid.U_pos_real
  set a := (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt
  have hle_5cb :
      ((act.2.2.2.1.getD k.val 0 : ℕ) : ℝ) / (I.d.U : ℝ) ≤
        5 * cBar (dcIntraGraph I topo) (dcIntraCaps I hI topo) := by
    rw [hcap_real]
    split_ifs with hlt
    · unfold cGateV
      cases hv : (dcIntraCaps I hI topo).cV ⟨a, hlt⟩ with
      | none => exact le_rfl
      | some r =>
        have hle : r ≤ cBar (dcIntraGraph I topo) (dcIntraCaps I hI topo) := by
          unfold cBar
          have h1 : r ≤ ∑ v : Fin I.d.n, ((dcIntraCaps I hI topo).cV v).toReal := by
            have h0 := Finset.single_le_sum
              (f := fun v : Fin I.d.n => ((dcIntraCaps I hI topo).cV v).toReal)
              (fun v _ => Cap.toReal_nonneg (Cap.isNonneg_of_isPos ((dcIntraCaps I hI topo).cV_pos v)))
              (Finset.mem_univ (⟨a, hlt⟩ : Fin I.d.n))
            simpa [hv] using h0
          have h2 : 0 ≤ ∑ j : Fin (dcIntraOrigArcs I topo).length,
              ((dcIntraCaps I hI topo).cE j).toReal :=
            Finset.sum_nonneg fun j _ =>
              Cap.toReal_nonneg (Cap.isNonneg_of_isPos ((dcIntraCaps I hI topo).cE_pos j))
          linarith
        linarith [cBar_nonneg (dcIntraGraph I topo) (dcIntraCaps I hI topo)]
    · dsimp only
      have hm : a ∈ dcActArcs I.d.n I.d.m topo.2.2 := List.getElem_mem k.isLt
      have ha_lt : a < I.d.n + I.d.m := ((dcActArcs_mem_iff _ _ _ _).mp hm).1
      have hi : topo.2.2.getD a 0 = 1 := ((dcActArcs_mem_iff _ _ _ _).mp hm).2
      have hmemE : (⟨a - I.d.n, by omega⟩ : Fin I.d.m) ∈ dcIntraOrigArcs I topo := by
        simp only [dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        have : I.d.n + (a - I.d.n) = a := by omega
        rwa [this]
      let j0 : Fin (dcIntraOrigArcs I topo).length :=
        ⟨(dcIntraOrigArcs I topo).idxOf ⟨a - I.d.n, by omega⟩, List.idxOf_lt_length_iff.mpr hmemE⟩
      change cGateE (dcIntraGraph I topo) (dcIntraCaps I hI topo) j0 ≤ _
      unfold cGateE
      cases he : (dcIntraCaps I hI topo).cE j0 with
      | none => exact le_rfl
      | some r =>
        have hle : r ≤ cBar (dcIntraGraph I topo) (dcIntraCaps I hI topo) := by
          unfold cBar
          have h1 : r ≤ ∑ j : Fin (dcIntraOrigArcs I topo).length,
              ((dcIntraCaps I hI topo).cE j).toReal := by
            have h0 := Finset.single_le_sum
              (f := fun j : Fin (dcIntraOrigArcs I topo).length =>
                ((dcIntraCaps I hI topo).cE j).toReal)
              (fun j _ => Cap.toReal_nonneg (Cap.isNonneg_of_isPos ((dcIntraCaps I hI topo).cE_pos j)))
              (Finset.mem_univ j0)
            simpa [he] using h0
          have h2 : 0 ≤ ∑ v : Fin I.d.n, ((dcIntraCaps I hI topo).cV v).toReal :=
            Finset.sum_nonneg fun v _ =>
              Cap.toReal_nonneg (Cap.isNonneg_of_isPos ((dcIntraCaps I hI topo).cV_pos v))
          linarith
        linarith [cBar_nonneg (dcIntraGraph I topo) (dcIntraCaps I hI topo)]
  have hle_nat : act.2.2.2.1.getD k.val 0 ≤ 5 * dcCBarInNum I.toFlat topo.2.2 := by
    have hmul : ((act.2.2.2.1.getD k.val 0 : ℕ) : ℝ) ≤
        5 * ((dcCBarInNum I.toFlat topo.2.2 : ℕ) : ℝ) := by
      have h1 := (div_le_iff₀ hU_pos).mp hle_5cb
      rw [hcbar_eq]; linarith
    exact_mod_cast hmul
  have hge1 : 1 ≤ act.2.2.2.1.getD k.val 0 := by
    dsimp only [act, dcBuildActive, DualCertData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt),
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ k.isLt]
    rw [show dcCBarInNum ((I.d.n, I.d.m, I.d.U, I.D_ell, I.deltaNum, I.deltaDen),
        List.ofFn fun e => (I.d.tail e).val, List.ofFn fun e => (I.d.head e).val,
        List.ofFn I.d.cVNum, List.ofFn I.d.cENum, List.ofFn I.ellNum) topo.2.2 =
        dcCBarInNum I.toFlat topo.2.2 from rfl]
    split_ifs <;> omega
  exact ⟨hge1, hle_nat⟩

theorem dcCBarInNum_le_poly (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut) :
    dcCBarInNum I.toFlat topo.2.2 ≤ (I.d.n + I.d.m) * I.d.U ^ 2 := by
  have hU_pos : (0 : ℝ) < (I.d.U : ℝ) := hI.d_valid.U_pos_real
  have hcbar := dcCBarInNum_eq I hI topo
  have hV : ∑ v : Fin I.d.n, ((dcIntraCaps I hI topo).cV v).toReal ≤
      (I.d.n : ℝ) * (I.d.U : ℝ) := by
    calc ∑ v : Fin I.d.n, ((dcIntraCaps I hI topo).cV v).toReal
        ≤ ∑ _v : Fin I.d.n, (I.d.U : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          unfold dcIntraCaps DirectedCutData.toCapacities DirectedSpectralData.toCapacities
          dsimp only [DirectedCutData.toSpectralData]
          by_cases hv : I.d.cVNum v = 0
          · simp [hv]
          · simp only [hv, ↓reduceIte, Cap.toReal_some]
            have hle : (I.d.cVNum v : ℝ) ≤ (I.d.U : ℝ) ^ 2 := by
              exact_mod_cast hI.d_valid.cV_le v
            rw [div_le_iff₀ hU_pos]; linarith
      _ = (I.d.n : ℝ) * (I.d.U : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hE : ∑ j : Fin (dcIntraOrigArcs I topo).length, ((dcIntraCaps I hI topo).cE j).toReal ≤
      (I.d.m : ℝ) * (I.d.U : ℝ) := by
    have hlen : ((dcIntraOrigArcs I topo).length : ℝ) ≤ (I.d.m : ℝ) := by
      exact_mod_cast (List.length_filter_le _ _).trans (by simp)
    calc ∑ j : Fin (dcIntraOrigArcs I topo).length, ((dcIntraCaps I hI topo).cE j).toReal
        ≤ ∑ _j : Fin (dcIntraOrigArcs I topo).length, (I.d.U : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold dcIntraCaps DirectedCutData.toCapacities DirectedSpectralData.toCapacities
          dsimp only [DirectedCutData.toSpectralData]
          by_cases he : I.d.cENum ((dcIntraOrigArcs I topo)[j.val]'j.isLt) = 0
          · simp [he]
          · simp only [he, ↓reduceIte, Cap.toReal_some]
            have hle : (I.d.cENum ((dcIntraOrigArcs I topo)[j.val]'j.isLt) : ℝ) ≤
                (I.d.U : ℝ) ^ 2 := by
              exact_mod_cast hI.d_valid.cE_le _
            rw [div_le_iff₀ hU_pos]; linarith
      _ = ((dcIntraOrigArcs I topo).length : ℝ) * (I.d.U : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (I.d.m : ℝ) * (I.d.U : ℝ) := mul_le_mul_of_nonneg_right hlen (le_of_lt hU_pos)
  have hreal : ((dcCBarInNum I.toFlat topo.2.2 : ℕ) : ℝ) ≤
      (((I.d.n + I.d.m) * I.d.U ^ 2 : ℕ) : ℝ) := by
    rw [hcbar]; unfold cBar; push_cast; nlinarith
  exact_mod_cast hreal

private theorem dcCircData_balance (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (v : Fin (dcCircData I hI topo hcirc).n) :
    (dcCircData I hI topo hcirc).graph.inflow (R := ℤ) (dcCircData I hI topo hcirc).start v = 0 := by
  let act := dcBuildActive I.toFlat topo.2.2 hcirc
  let d := dcCircData I hI topo hcirc
  let arcs := dcActArcs I.d.n I.d.m topo.2.2
  have hnd : arcs.Nodup := dcActArcs_nodup I.d.n I.d.m topo.2.2
  have hgate := hh.inflow_zero_int v
  rw [← hgate]
  unfold BlockFlow.Digraph.inflow
  have hsub :
      ∑ a : Fin (I.d.n + I.d.m),
        ((if (gateDigraph I.d.toDigraph).head a = v then (hcirc.getD a.val 0 : ℤ) else 0) -
         (if (gateDigraph I.d.toDigraph).tail a = v then (hcirc.getD a.val 0 : ℤ) else 0)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (I.d.n + I.d.m) => a.val ∈ arcs),
        ((if (gateDigraph I.d.toDigraph).head a = v then (hcirc.getD a.val 0 : ℤ) else 0) -
         (if (gateDigraph I.d.toDigraph).tail a = v then (hcirc.getD a.val 0 : ℤ) else 0)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hnot1 : topo.2.2.getD a.val 0 ≠ 1 := fun h1 =>
      hnot ((dcActArcs_mem_iff _ _ _ _).mpr ⟨a.isLt, h1⟩)
    have hdiff : topo.2.1.getD ((gateDigraph I.d.toDigraph).tail a).val 0 ≠
        topo.2.1.getD ((gateDigraph I.d.toDigraph).head a).val 0 :=
      fun heq => hnot1 ((ht.intra_iff a).mpr heq)
    rw [hh.inter_zero a hdiff]; simp
  rw [hsub]
  refine Finset.sum_nbij (fun k : Fin arcs.length =>
    (⟨arcs[k.val]'k.isLt,
      ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt)).1⟩ :
      Fin (I.d.n + I.d.m))) ?_ ?_ ?_ ?_
  · intro k _; simp
  · intro k1 _ k2 _ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val heq))
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha
    exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, Fin.ext hget⟩
  · intro k _
    have hk : k.val < (dcActArcs I.d.n I.d.m topo.2.2).length := k.isLt
    have ha_lt : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk < I.d.n + I.d.m :=
      ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem hk)).1
    have hst : d.start k = (hcirc.getD ((dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk) 0 : ℤ) := by
      change ((act.2.2.2.2.2.getD k.val 0 : ℕ) : ℤ) = _
      dsimp only [act, dcBuildActive, DualCertData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
        List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hk]
    have htl : d.graph.tail k =
        (gateDigraph I.d.toDigraph).tail ⟨(dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk, ha_lt⟩ := by
      apply Fin.ext
      change act.2.1.getD k.val 0 = _
      dsimp only [act, dcBuildActive, DualCertData.toFlat, gateDigraph]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
        List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hk]
      by_cases hlt : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk < I.d.n
      · rw [if_pos hlt, dif_pos hlt]
      · rw [if_neg hlt, dif_neg hlt]
        have he : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk - I.d.n < I.d.m := by omega
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact he), List.getElem_ofFn]
        rfl
    have hhd : d.graph.head k =
        (gateDigraph I.d.toDigraph).head ⟨(dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk, ha_lt⟩ := by
      apply Fin.ext
      change act.2.2.1.getD k.val 0 = _
      dsimp only [act, dcBuildActive, DualCertData.toFlat, gateDigraph]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
        List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hk]
      by_cases hlt : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk < I.d.n
      · rw [if_pos hlt, dif_pos hlt]
      · rw [if_neg hlt, dif_neg hlt]
        have he : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk - I.d.n < I.d.m := by omega
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact he), List.getElem_ofFn]
        rfl
    rw [hst, htl, hhd]; rfl

private theorem dcCircData_start_cost (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (hcirc : List ℕ) :
    let d := dcCircData I hI topo hcirc
    ∑ B : Fin d.K, (d.cost B).circuit.cost (d.load d.startFlow) ≤ (d.U : ℝ) := by
  intro d
  set act := dcBuildActive I.toFlat topo.2.2 hcirc
  set cBarIn := dcCBarInNum I.toFlat topo.2.2
  set lMax := dcEllMax (List.ofFn I.ellNum) I.d.m
  set mult := dcMult I.d.n I.d.m cBarIn lMax I.deltaNum I.deltaDen
  set Uc := dcU I.d.U I.D_ell I.deltaDen mult
  set gammaNum := I.deltaNum * (8 * I.d.U * I.D_ell * mult)
  have hU_pos : 1 ≤ I.d.U := hI.d_valid.U_pos
  have hDell_pos : 1 ≤ I.D_ell := hI.D_ell_pos
  have hdNum_pos : 1 ≤ I.deltaNum := hI.deltaNum_pos
  have hdDen_pos : 1 ≤ I.deltaDen := hI.deltaDen_pos
  have hmult_dd : I.deltaDen ≤ mult :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hmult_pos : 1 ≤ mult := le_trans (by omega : 1 ≤ 2 * (I.d.n + I.d.m) + 2) (le_max_left _ _)
  have hUc_pos : 1 ≤ Uc := by
    have h1 := Nat.mul_pos hU_pos hDell_pos
    have h2 := Nat.mul_pos hdDen_pos hmult_pos
    dsimp only [Uc, dcU]; nlinarith
  have hmult_le_Uc : mult ≤ Uc := by
    have h1 : 1 ≤ 8 * I.d.U * I.D_ell * I.deltaDen := by
      have := Nat.mul_pos hU_pos hDell_pos; nlinarith
    calc mult = 1 * mult := (one_mul _).symm
      _ ≤ (8 * I.d.U * I.D_ell * I.deltaDen) * mult := Nat.mul_le_mul_right _ h1
      _ = Uc := by dsimp only [Uc, dcU]
  have huniv : (Finset.univ : Finset (Fin d.K)) = {⟨0, by change 0 < 1; decide⟩} := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
  rw [huniv, Finset.sum_singleton]
  change (recipCircuit gammaNum Uc).cost (d.load d.startFlow) ≤ (Uc : ℝ)
  rw [recipCircuit_cost_eq gammaNum (by omega)]
  have hload_nn : 0 ≤ d.load d.startFlow ⟨0, by change 0 < 2; decide⟩ := by
    unfold CircData.load NetData.startFlow NetData.val
    refine Finset.sum_nonneg fun k _ => ?_
    have h1 : (0 : ℝ) ≤ (d.coeff k : ℝ) / (Uc : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (d.start k : ℝ) / (Uc : ℝ) - ((0 : ℤ) : ℝ) / (Uc : ℝ) := by
      simp only [Int.cast_zero, zero_div, sub_zero]
      change (0 : ℝ) ≤ ((act.2.2.2.2.2.getD k.val 0 : ℕ) : ℝ) / (Uc : ℝ)
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_nonneg h1 h2
  have hgamma_eq : (gammaNum : ℝ) / (Uc : ℝ) = I.deltaReal := by
    unfold DualCertData.deltaReal
    dsimp only [gammaNum, Uc, dcU]
    have h1 : (I.d.U : ℝ) ≠ 0 := ne_of_gt hI.d_valid.U_pos_real
    have h2 : (I.D_ell : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDell_pos
    have h3 : (I.deltaDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdDen_pos
    have h4 : (mult : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hmult_pos
    push_cast; field_simp [h1, h2, h3, h4]
  rw [hgamma_eq]
  have hdel_pos : 0 < I.deltaReal := hI.deltaReal_pos
  calc 1 / (d.load d.startFlow ⟨0, by change 0 < 2; decide⟩ + I.deltaReal)
      ≤ 1 / I.deltaReal := one_div_le_one_div_of_le hdel_pos (by linarith)
    _ = (I.deltaDen : ℝ) / (I.deltaNum : ℝ) := by
        unfold DualCertData.deltaReal; rw [one_div_div]
    _ ≤ (I.deltaDen : ℝ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hdNum_pos)
    _ ≤ (Uc : ℝ) := by exact_mod_cast hmult_dd.trans hmult_le_Uc

/-- Complete validity proof for `dcCircData` when `dcHasPosIntra = 1`. -/
theorem dcCircData_valid (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    (dcCircData I hI topo hcirc).Valid := by
  set act := dcBuildActive I.toFlat topo.2.2 hcirc
  set d := dcCircData I hI topo hcirc
  set arcs := dcActArcs I.d.n I.d.m topo.2.2
  set cBarIn := dcCBarInNum I.toFlat topo.2.2
  set lMax := dcEllMax (List.ofFn I.ellNum) I.d.m
  set mult := dcMult I.d.n I.d.m cBarIn lMax I.deltaNum I.deltaDen
  set Uc := dcU I.d.U I.D_ell I.deltaDen mult
  set epsC := I.d.U * I.D_ell * I.deltaDen * mult
  set uOverU := 8 * I.D_ell * I.deltaDen * mult
  set uOverDell := 8 * I.d.U * I.deltaDen * mult
  set gammaNum := I.deltaNum * (8 * I.d.U * I.D_ell * mult)
  have hU_pos : 1 ≤ I.d.U := hI.d_valid.U_pos
  have hDell_pos : 1 ≤ I.D_ell := hI.D_ell_pos
  have hdNum_pos : 1 ≤ I.deltaNum := hI.deltaNum_pos
  have hdDen_pos : 1 ≤ I.deltaDen := hI.deltaDen_pos
  have hmult_nm : 2 * (I.d.n + I.d.m) + 2 ≤ mult := le_max_left _ _
  have hmult_cb : 5 * cBarIn ≤ mult := (le_max_left _ _).trans (le_max_right _ _)
  have hmult_lm : lMax ≤ mult :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hmult_dd : I.deltaDen ≤ mult :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hmult_dn : I.deltaNum ≤ mult :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hmult_pos : 1 ≤ mult := by omega
  have hUc_eq : Uc = 8 * epsC := by dsimp only [Uc, epsC, dcU]; ring
  have hUc_pos : 1 ≤ Uc := by
    have h1 := Nat.mul_pos hU_pos hDell_pos
    have h2 := Nat.mul_pos hdDen_pos hmult_pos
    dsimp only [Uc, dcU]; nlinarith
  have hmult_le_Uc : mult ≤ Uc := by
    have h1 : 1 ≤ 8 * I.d.U * I.D_ell * I.deltaDen := by
      have := Nat.mul_pos hU_pos hDell_pos; nlinarith
    calc mult = 1 * mult := (one_mul _).symm
      _ ≤ (8 * I.d.U * I.D_ell * I.deltaDen) * mult := Nat.mul_le_mul_right _ h1
      _ = Uc := by dsimp only [Uc, dcU]
  have huOverU_le_Uc : uOverU ≤ Uc := by
    calc uOverU = 1 * (8 * I.D_ell * I.deltaDen * mult) := (one_mul _).symm
      _ ≤ I.d.U * (8 * I.D_ell * I.deltaDen * mult) := Nat.mul_le_mul_right _ hU_pos
      _ = Uc := by dsimp only [Uc, dcU]; ring
  have huOverDell_le_Uc : uOverDell ≤ Uc := by
    calc uOverDell = 1 * (8 * I.d.U * I.deltaDen * mult) := (one_mul _).symm
      _ ≤ I.D_ell * (8 * I.d.U * I.deltaDen * mult) := Nat.mul_le_mul_right _ hDell_pos
      _ = Uc := by dsimp only [Uc, dcU]; ring
  have hstart_bounds : ∀ k : Fin arcs.length,
      1 ≤ act.2.2.2.2.2.getD k.val 0 ∧
      act.2.2.2.2.2.getD k.val 0 ≤ 2 * (I.d.n + I.d.m) + 1 := by
    intro k
    have hk : k.val < (dcActArcs I.d.n I.d.m topo.2.2).length := k.isLt
    have hm : arcs[k.val]'k.isLt ∈ arcs := List.getElem_mem k.isLt
    have ⟨ha_lt, hi⟩ := (dcActArcs_mem_iff I.d.n I.d.m topo.2.2 _).mp hm
    have hsame := (ht.intra_iff ⟨arcs[k.val]'k.isLt, ha_lt⟩).mp hi
    have hb := hh.intra_bounds ⟨arcs[k.val]'k.isLt, ha_lt⟩ hsame
    dsimp only [act, dcBuildActive, DualCertData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hk]
    exact hb
  have haLen_le : ∀ k : Fin arcs.length, act.2.2.2.2.1.getD k.val 0 ≤ lMax := by
    intro k
    have hk : k.val < (dcActArcs I.d.n I.d.m topo.2.2).length := k.isLt
    have hm : arcs[k.val]'k.isLt ∈ arcs := List.getElem_mem k.isLt
    have ha_lt : arcs[k.val]'k.isLt < I.d.n + I.d.m :=
      ((dcActArcs_mem_iff I.d.n I.d.m topo.2.2 _).mp hm).1
    dsimp only [act, dcBuildActive, DualCertData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hk]
    split_ifs with hlt
    · exact Nat.zero_le _
    · have he : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk - I.d.n < I.d.m := by
        change arcs[k.val]'k.isLt - I.d.n < I.d.m
        have hlt' : ¬ arcs[k.val]'k.isLt < I.d.n := hlt
        omega
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact he), List.getElem_ofFn]
      have hlm : lMax = I.ellMax := dcEllMax_eq I
      rw [hlm]; exact I.ellNum_le_ellMax ⟨_, he⟩
  have hnet : d.toNetData.Valid :=
    { eps_pos := by
        change 1 ≤ epsC
        have := Nat.mul_pos hU_pos hDell_pos
        have := Nat.mul_pos this hdDen_pos
        dsimp only [epsC]; nlinarith
      eps_le := by change epsC ≤ Uc; omega
      delta_pos := le_rfl
      delta_le := hUc_pos
      lower_small := fun _ => by change (0 : ℤ).natAbs ≤ Uc ^ 2; simp
      upper_small := fun k => by
        change ((act.2.2.2.1.getD k.val 0 * uOverU : ℕ) : ℤ).natAbs ≤ Uc ^ 2
        simp only [Int.natAbs_natCast]
        have hcap := (dcBuildActive_aCap_bounds I hI hcirc hpos k).2
        calc act.2.2.2.1.getD k.val 0 * uOverU
            ≤ mult * Uc := Nat.mul_le_mul (hcap.trans hmult_cb) huOverU_le_Uc
          _ ≤ Uc * Uc := Nat.mul_le_mul_right _ hmult_le_Uc
          _ = Uc ^ 2 := by ring
      start_small := fun k => by
        change ((act.2.2.2.2.2.getD k.val 0 : ℕ) : ℤ).natAbs ≤ Uc ^ 2
        simp only [Int.natAbs_natCast]
        have hs := (hstart_bounds k).2
        have h1 : act.2.2.2.2.2.getD k.val 0 ≤ Uc := (by omega : _ ≤ mult).trans hmult_le_Uc
        calc act.2.2.2.2.2.getD k.val 0 ≤ Uc := h1
          _ ≤ Uc * Uc := Nat.le_mul_of_pos_left _ hUc_pos
          _ = Uc ^ 2 := by ring
      demand_small := fun _ => by change (0 : ℤ).natAbs ≤ Uc ^ 2; simp
      interior := fun k => by
        have ⟨hs1, hs2⟩ := hstart_bounds k
        have hc1 := (dcBuildActive_aCap_bounds I hI hcirc hpos k).1
        have hmult_le_uOverU : mult ≤ uOverU := by
          have h1 : 1 ≤ 8 * I.D_ell * I.deltaDen := by
            have := Nat.mul_pos hDell_pos hdDen_pos; nlinarith
          calc mult = 1 * mult := (one_mul _).symm
            _ ≤ (8 * I.D_ell * I.deltaDen) * mult := Nat.mul_le_mul_right _ h1
            _ = uOverU := by dsimp only [uOverU]
        have hu_gt : act.2.2.2.2.2.getD k.val 0 < act.2.2.2.1.getD k.val 0 * uOverU := by
          have h1 : uOverU ≤ act.2.2.2.1.getD k.val 0 * uOverU := Nat.le_mul_of_pos_left _ hc1
          omega
        change (0 : ℤ) < (act.2.2.2.2.2.getD k.val 0 : ℤ) ∧
          (act.2.2.2.2.2.getD k.val 0 : ℤ) < ((act.2.2.2.1.getD k.val 0 * uOverU : ℕ) : ℤ)
        exact ⟨by exact_mod_cast hs1, by exact_mod_cast hu_gt⟩
      balance := fun v => dcCircData_balance I hI ht hh v }
  have honto : Function.Surjective d.group := by
    obtain ⟨e0, he0_intra, he0_pos⟩ := (dcHasPosIntra_eq_one_iff I topo).mp hpos
    intro j
    fin_cases j
    · have hmem : I.d.n + e0.val ∈ arcs :=
        (dcActArcs_mem_iff _ _ _ _).mpr ⟨by omega, he0_intra⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hidx' : idx < (dcActArcs I.d.n I.d.m topo.2.2).length := hidx
      refine ⟨⟨idx, hidx⟩, ?_⟩
      change (if 0 < act.2.2.2.2.1.getD idx 0 then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩) = _
      have hlen_eq : act.2.2.2.2.1.getD idx 0 = I.ellNum e0 := by
        dsimp only [act, dcBuildActive, DualCertData.toFlat]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hidx'),
          List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ hidx', hget]
        rw [if_neg (by omega), show I.d.n + e0.val - I.d.n = e0.val by omega]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact e0.isLt),
          List.getElem_ofFn]
      rw [hlen_eq, if_pos he0_pos]; rfl
    · have hact_v := (gateTopo_vertex_active I.d.toDigraph ht (e := e0) he0_intra).2
      have hmem : (I.d.head e0).val ∈ arcs :=
        (dcActArcs_mem_iff _ _ _ _).mpr ⟨by have := (I.d.head e0).isLt; omega, hact_v⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hidx' : idx < (dcActArcs I.d.n I.d.m topo.2.2).length := hidx
      refine ⟨⟨idx, hidx⟩, ?_⟩
      change (if 0 < act.2.2.2.2.1.getD idx 0 then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩) = _
      have hlen_eq : act.2.2.2.2.1.getD idx 0 = 0 := by
        dsimp only [act, dcBuildActive, DualCertData.toFlat]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hidx'),
          List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ hidx', hget, if_pos (I.d.head e0).isLt]
      rw [hlen_eq]; rfl
  have hgamma_le : gammaNum ≤ Uc ^ 2 := by
    have h1 : 8 * I.d.U * I.D_ell * mult ≤ Uc := by
      calc 8 * I.d.U * I.D_ell * mult
          = 1 * (8 * I.d.U * I.D_ell * mult) := (one_mul _).symm
        _ ≤ I.deltaDen * (8 * I.d.U * I.D_ell * mult) := Nat.mul_le_mul_right _ hdDen_pos
        _ = Uc := by dsimp only [Uc, dcU]; ring
    calc gammaNum = I.deltaNum * (8 * I.d.U * I.D_ell * mult) := rfl
      _ ≤ Uc * Uc := Nat.mul_le_mul (hmult_dn.trans hmult_le_Uc) h1
      _ = Uc ^ 2 := by ring
  have hdeg_ge : 2 ≤ d.degree := by
    unfold CircData.degree
    have h1 : (d.cost ⟨0, by change 0 < 1; decide⟩).circuit.formalDegree ≤
        Finset.univ.sup (fun B : Fin d.K => (d.cost B).circuit.formalDegree) :=
      Finset.le_sup (f := fun B : Fin d.K => (d.cost B).circuit.formalDegree)
        (Finset.mem_univ (⟨0, by change 0 < 1; decide⟩ : Fin d.K))
    have h2 : (d.cost ⟨0, by change 0 < 1; decide⟩).circuit.formalDegree = 2 := by
      change (recipCircuit gammaNum Uc).formalDegree = 2
      exact recipCircuit_formalDegree _ _
    omega
  refine
    { net := hnet
      onto := honto
      coeff_pos := fun k => by
        change 1 ≤ if 0 < act.2.2.2.2.1.getD k.val 0 then
          act.2.2.2.2.1.getD k.val 0 * uOverDell else 1
        split_ifs with hlt
        · have h1 : 1 ≤ uOverDell := by
            have := Nat.mul_pos hU_pos hdDen_pos; dsimp only [uOverDell]; nlinarith
          exact Nat.mul_pos hlt h1
        · exact le_rfl
      coeff_le := fun k => by
        change (if 0 < act.2.2.2.2.1.getD k.val 0 then
          act.2.2.2.2.1.getD k.val 0 * uOverDell else 1) ≤ Uc ^ 2
        split_ifs
        · calc act.2.2.2.2.1.getD k.val 0 * uOverDell
              ≤ mult * Uc := Nat.mul_le_mul ((haLen_le k).trans hmult_lm) huOverDell_le_Uc
            _ ≤ Uc * Uc := Nat.mul_le_mul_right _ hmult_le_Uc
            _ = Uc ^ 2 := by ring
        · calc 1 ≤ Uc := hUc_pos
            _ ≤ Uc * Uc := Nat.le_mul_of_pos_left Uc hUc_pos
            _ = Uc ^ 2 := by ring
      constants := fun B => by
        have hB : B = ⟨0, by change 0 < 1; decide⟩ :=
          Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
        subst hB
        exact recipDAG_gridConstants hgamma_le hUc_pos
      gates := fun B i => by
        have hB : B = ⟨0, by change 0 < 1; decide⟩ :=
          Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
        subst hB
        exact (recipCircuit_degrees_le gammaNum Uc i).trans hdeg_ge
      start_cost := dcCircData_start_cost I hI hcirc }

/-- Valid `CircInput` built from `dcCircData`. -/
noncomputable def dcCircInput (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) : CircInput :=
  ⟨dcCircData I hI topo hcirc, dcCircData_valid I hI ht hh hpos⟩

theorem dcCircInput_size_le (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    PublicInput.size (dcCircInput I hI ht hh hpos) ≤ 600 * (I.d.n + I.d.m + 1) := by
  set d := dcCircData I hI topo hcirc
  have hk : blockArity dcBlockMap = 2 := by
    unfold blockArity
    have hsup : (Finset.univ.sup fun B : Fin 1 => (members dcBlockMap B).card) = 2 := by
      have hu : (Finset.univ : Finset (Fin 1)) = {⟨0, by decide⟩} := by
        ext B; simp [Subsingleton.elim B ⟨0, by decide⟩]
      rw [hu, Finset.sup_singleton]
      have hm : members dcBlockMap ⟨0, by decide⟩ = Finset.univ := by
        ext j; simp [members, dcBlockMap]
      rw [hm]; decide
    omega
  have hsz : d.size ≤ 5 := by
    unfold CircData.size
    refine Finset.sup_le fun B _ => ?_
    have hB : B = ⟨0, by change 0 < 1; decide⟩ :=
      Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
    subst hB; exact le_rfl
  have hdeg : d.degree ≤ 2 := by
    unfold CircData.degree
    have hsup : (Finset.univ.sup fun B : Fin d.K => (d.cost B).circuit.formalDegree) ≤ 2 := by
      refine Finset.sup_le fun B _ => ?_
      have hB : B = ⟨0, by change 0 < 1; decide⟩ :=
        Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
      subst hB
      change (recipCircuit _ _).formalDegree ≤ 2
      rw [recipCircuit_formalDegree]
    omega
  have hdiv : d.U / d.eps = 8 := by
    set mult := (dcBuildActive I.toFlat topo.2.2 hcirc).1.2.2.2.1
    change dcU I.d.U I.D_ell I.deltaDen mult / (I.d.U * I.D_ell * I.deltaDen * mult) = 8
    have hmult1 : 1 ≤ mult := by
      dsimp only [mult, dcBuildActive, dcMult]
      exact le_trans (by omega : 1 ≤ 2 * (I.d.n + I.d.m) + 2) (le_max_left _ _)
    have hpos_e : 0 < I.d.U * I.D_ell * I.deltaDen * mult := by
      have := hI.d_valid.U_pos; have := hI.D_ell_pos; have := hI.deltaDen_pos; positivity
    have heq : dcU I.d.U I.D_ell I.deltaDen mult =
        8 * (I.d.U * I.D_ell * I.deltaDen * mult) := by unfold dcU; ring
    rw [heq]; exact Nat.mul_div_cancel 8 hpos_e
  have hmAct : d.m ≤ I.d.n + I.d.m := dcActArcs_length_le I.d.n I.d.m topo.2.2
  change solverSize d.n d.m d.K (blockArity dcBlockMap)
    (d.size + blockArity dcBlockMap + 1) d.degree d.U d.eps ≤ _
  unfold solverSize
  rw [hk, hdiv]
  have hsqrt : Nat.sqrt 8 = 2 := by
    have h1 : 2 ≤ Nat.sqrt 8 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 8 < 3 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  rw [hsqrt]
  have h1 : d.n + d.m * 2 ^ 2 * (2 ^ 2 + (d.size + 2 + 1)) +
      d.K * (1 + (d.size + 2 + 1)) + 1 ≤ 50 * (I.d.n + I.d.m + 1) := by
    change 2 * I.d.n + d.m * 4 * (4 + (d.size + 2 + 1)) + 1 * (1 + (d.size + 2 + 1)) + 1 ≤ _
    nlinarith
  have h2 : (d.n + d.m * 2 ^ 2 * (2 ^ 2 + (d.size + 2 + 1)) +
      d.K * (1 + (d.size + 2 + 1)) + 1) * d.degree * (2 + 1) ≤
      (50 * (I.d.n + I.d.m + 1)) * 2 * 3 :=
    Nat.mul_le_mul_right 3 (Nat.mul_le_mul h1 hdeg)
  omega

theorem dcU_le_poly (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut) :
    let act := dcBuildActive I.toFlat topo.2.2 []
    act.1.2.2.2.2 ≤ 240 * I.R ^ 8 := by
  intro act
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have hnR : I.d.n ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmR : I.d.m ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hUR : I.d.U ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hDR : I.D_ell ≤ I.R := by unfold DualCertData.R; omega
  have hlmR : dcEllMax (List.ofFn I.ellNum) I.d.m ≤ I.R := by
    rw [dcEllMax_eq]; unfold DualCertData.R; omega
  have hdnR : I.deltaNum ≤ I.R := by unfold DualCertData.R; omega
  have hddR : I.deltaDen ≤ I.R := by unfold DualCertData.R; omega
  have hcbR : dcCBarInNum I.toFlat topo.2.2 ≤ 2 * I.R ^ 3 := by
    calc dcCBarInNum I.toFlat topo.2.2
        ≤ (I.d.n + I.d.m) * I.d.U ^ 2 := dcCBarInNum_le_poly I hI topo
      _ ≤ (I.R + I.R) * I.R ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hUR 2)
      _ = 2 * I.R ^ 3 := by ring
  have hR_pos : 1 ≤ I.R := by omega
  have hR1 : I.R ≤ I.R ^ 5 := by
    calc I.R = I.R ^ 1 := (pow_one _).symm
      _ ≤ I.R ^ 5 := Nat.pow_le_pow_right hR_pos (by omega)
  have hR3 : I.R ^ 3 ≤ I.R ^ 5 := Nat.pow_le_pow_right hR_pos (by omega)
  have hmultR : dcMult I.d.n I.d.m (dcCBarInNum I.toFlat topo.2.2)
      (dcEllMax (List.ofFn I.ellNum) I.d.m) I.deltaNum I.deltaDen ≤ 30 * I.R ^ 5 := by
    unfold dcMult
    refine max_le (by nlinarith) (max_le (by nlinarith)
      (max_le (by omega) (max_le (by omega) (max_le (by omega) ?_))))
    have hprod : I.d.m * dcCBarInNum I.toFlat topo.2.2 * dcEllMax (List.ofFn I.ellNum) I.d.m ≤
        2 * I.R ^ 5 := by
      calc I.d.m * dcCBarInNum I.toFlat topo.2.2 * dcEllMax (List.ofFn I.ellNum) I.d.m
          ≤ I.R * (2 * I.R ^ 3) * I.R := Nat.mul_le_mul (Nat.mul_le_mul hmR hcbR) hlmR
        _ = 2 * I.R ^ 5 := by ring
    have hR10 : 10 * I.R + 1 ≤ 10 * I.R ^ 5 := by
      have h4 : 4 ^ 4 ≤ I.R ^ 4 := Nat.pow_le_pow_left hR4 4
      have h5 : I.R ^ 5 = I.R * I.R ^ 4 := by ring
      nlinarith
    nlinarith
  dsimp only [act, dcBuildActive, dcU]
  calc 8 * I.d.U * I.D_ell * I.deltaDen *
        dcMult I.d.n I.d.m (dcCBarInNum I.toFlat topo.2.2)
          (dcEllMax (List.ofFn I.ellNum) I.d.m) I.deltaNum I.deltaDen
      ≤ 8 * I.R * I.R * I.R * (30 * I.R ^ 5) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hUR) hDR) hddR) hmultR
    _ = 240 * I.R ^ 8 := by ring

theorem dcCircInput_R_ge (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    I.R ≤ PublicInput.R (dcCircInput I hI ht hh hpos) := by
  set d := dcCircData I hI topo hcirc
  change I.R ≤ 2 * max (2 + d.n + d.m + d.K + d.U + d.size) d.degree
  have h1 : I.d.R ≤ 2 * (I.d.n + I.d.m) + 8 * I.d.U + 4 := by
    unfold DirectedCutData.R; omega
  have hU_ge : 2 * (I.d.n + I.d.m) + 8 + I.D_ell + I.ellMax + I.deltaNum + I.deltaDen ≤ d.U := by
    set cBarIn := dcCBarInNum I.toFlat topo.2.2
    set lMax := dcEllMax (List.ofFn I.ellNum) I.d.m
    set mult := dcMult I.d.n I.d.m cBarIn lMax I.deltaNum I.deltaDen
    have hU1 := hI.d_valid.U_pos; have hD1 := hI.D_ell_pos; have hdd1 := hI.deltaDen_pos
    have hnm1 : 2 * (I.d.n + I.d.m) + 2 ≤ mult := le_max_left _ _
    have hm1 : 6 ≤ mult := by have := hI.d_valid.n_ge_two; omega
    have hlm : I.ellMax ≤ mult := by
      rw [← dcEllMax_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hdn : I.deltaNum ≤ mult :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hdd : I.deltaDen ≤ mult :=
      (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hDD : I.D_ell ≤ I.d.U * I.D_ell * I.deltaDen * mult := by
      have : 1 ≤ I.d.U * I.deltaDen * mult := by nlinarith [Nat.mul_pos hU1 hdd1]
      calc I.D_ell = I.D_ell * 1 := (mul_one _).symm
        _ ≤ I.D_ell * (I.d.U * I.deltaDen * mult) := Nat.mul_le_mul_left _ this
        _ = I.d.U * I.D_ell * I.deltaDen * mult := by ring
    have hM : mult ≤ I.d.U * I.D_ell * I.deltaDen * mult := by
      have : 1 ≤ I.d.U * I.D_ell * I.deltaDen := by nlinarith [Nat.mul_pos hU1 hD1]
      calc mult = 1 * mult := (one_mul _).symm
        _ ≤ (I.d.U * I.D_ell * I.deltaDen) * mult := Nat.mul_le_mul_right _ this
    change 2 * (I.d.n + I.d.m) + 8 + I.D_ell + I.ellMax + I.deltaNum + I.deltaDen ≤
      8 * I.d.U * I.D_ell * I.deltaDen * mult
    linarith
  have h8U_le : 8 * I.d.U ≤ d.U := by
    set mult := (dcBuildActive I.toFlat topo.2.2 hcirc).1.2.2.2.1
    have hm1 : 1 ≤ mult := by
      dsimp only [mult, dcBuildActive, dcMult, DualCertData.toFlat]
      exact le_trans (by omega : 1 ≤ 2 * (I.d.n + I.d.m) + 2) (le_max_left _ _)
    have : 1 ≤ I.D_ell * I.deltaDen * mult := by
      have := Nat.mul_pos hI.D_ell_pos hI.deltaDen_pos; nlinarith
    change 8 * I.d.U ≤ 8 * I.d.U * I.D_ell * I.deltaDen * mult
    calc 8 * I.d.U = (8 * I.d.U) * 1 := (mul_one _).symm
      _ ≤ (8 * I.d.U) * (I.D_ell * I.deltaDen * mult) := Nat.mul_le_mul_left _ this
      _ = 8 * I.d.U * I.D_ell * I.deltaDen * mult := by ring
  unfold DualCertData.R
  have hmax : 2 * (2 + d.n + d.m + d.K + d.U + d.size) ≤
      2 * max (2 + d.n + d.m + d.K + d.U + d.size) d.degree :=
    Nat.mul_le_mul_left 2 (le_max_left _ _)
  have hdn : d.n = 2 * I.d.n := rfl
  have hdK : d.K = 1 := rfl
  omega

theorem dcCircInput_R_le (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    PublicInput.R (dcCircInput I hI ht hh hpos) ≤ 600 * I.R ^ 8 := by
  set d := dcCircData I hI topo hcirc
  change 2 * max (2 + d.n + d.m + d.K + d.U + d.size) d.degree ≤ _
  have hU_le : d.U ≤ 240 * I.R ^ 8 := dcU_le_poly I hI topo
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have hnR : I.d.n ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmR : I.d.m ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmAct : d.m ≤ I.d.n + I.d.m := dcActArcs_length_le I.d.n I.d.m topo.2.2
  have hsz : d.size ≤ 5 := by
    unfold CircData.size; refine Finset.sup_le fun B _ => ?_
    have hB : B = ⟨0, by change 0 < 1; decide⟩ :=
      Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
    subst hB; exact le_rfl
  have hdeg : d.degree ≤ 2 := by
    unfold CircData.degree
    have : (Finset.univ.sup fun B : Fin d.K => (d.cost B).circuit.formalDegree) ≤ 2 := by
      refine Finset.sup_le fun B _ => ?_
      have hB : B = ⟨0, by change 0 < 1; decide⟩ :=
        Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
      subst hB
      change (recipCircuit _ _).formalDegree ≤ 2; rw [recipCircuit_formalDegree]
    omega
  have hR_le8 : I.R ≤ I.R ^ 8 := by
    calc I.R = I.R ^ 1 := (pow_one _).symm
      _ ≤ I.R ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_le8 : 1 ≤ I.R ^ 8 := by nlinarith
  have hd_n : d.n = 2 * I.d.n := rfl
  have hd_K : d.K = 1 := rfl
  omega

theorem dcCircInput_logScale_le (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    logScale (dcCircInput I hI ht hh hpos) ≤ 14 * (Nat.clog 2 I.R + 1) := by
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have hRle := dcCircInput_R_le I hI ht hh hpos
  have h600 : 600 ≤ I.R ^ 5 := by
    have : (4 : ℕ) ^ 5 ≤ I.R ^ 5 := Nat.pow_le_pow_left hR4 5
    omega
  have hRpow : PublicInput.R (dcCircInput I hI ht hh hpos) ≤ I.R ^ 13 := by
    calc PublicInput.R (dcCircInput I hI ht hh hpos)
        ≤ 600 * I.R ^ 8 := hRle
      _ ≤ I.R ^ 5 * I.R ^ 8 := Nat.mul_le_mul_right _ h600
      _ = I.R ^ 13 := by ring
  have hclog : Nat.clog 2 (PublicInput.R (dcCircInput I hI ht hh hpos)) ≤ 13 * Nat.clog 2 I.R := by
    have h1 : I.R ≤ 2 ^ Nat.clog 2 I.R := Nat.le_pow_clog (by decide) I.R
    have h2 : PublicInput.R (dcCircInput I hI ht hh hpos) ≤ 2 ^ (13 * Nat.clog 2 I.R) := by
      calc PublicInput.R (dcCircInput I hI ht hh hpos)
          ≤ I.R ^ 13 := hRpow
        _ ≤ (2 ^ Nat.clog 2 I.R) ^ 13 := Nat.pow_le_pow_left h1 13
        _ = 2 ^ (13 * Nat.clog 2 I.R) := by rw [← pow_mul, Nat.mul_comm]
    exact Nat.clog_le_of_le_pow h2
  unfold logScale
  omega

/-! ### Exact Flat Stream Emission Equality (`dcEmitCircStream_eq`) -/

private theorem dcFlatMap_uniform_getElem {k w : ℕ} (hw1 : 0 < w)
    (f : Fin k → List ℕ) (hw : ∀ i : Fin k, (f i).length = w)
    (idx : ℕ) (hidx : idx < ((List.ofFn f).flatMap id).length) :
    ((List.ofFn f).flatMap id)[idx]'hidx =
      (f ⟨idx / w, by
        have hlen : ((List.ofFn f).flatMap id).length = k * w := by
          rw [List.length_flatMap]
          have hm : (List.ofFn f).map (fun r => (id r).length) = List.replicate k w := by
            apply List.ext_getElem (by simp)
            intro i _ h2; simp [hw ⟨i, by simpa using h2⟩]
          rw [hm, List.sum_replicate, smul_eq_mul]
        rw [hlen] at hidx
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩)[idx % w]'(by
          rw [hw]; exact Nat.mod_lt _ hw1) := by
  have hlen : ∀ (m : ℕ) (g : Fin m → List ℕ), (∀ i, (g i).length = w) →
      ((List.ofFn g).flatMap id).length = m * w := by
    intro m g hg
    rw [List.length_flatMap]
    have hm : (List.ofFn g).map (fun r => (id r).length) = List.replicate m w := by
      apply List.ext_getElem (by simp)
      intro i _ h2; simp [hg ⟨i, by simpa using h2⟩]
    rw [hm, List.sum_replicate, smul_eq_mul]
  induction k generalizing idx with
  | zero => simp at hidx
  | succ k ih =>
    have h_eq : (List.ofFn f).flatMap id =
        f 0 ++ (List.ofFn (fun i : Fin k => f i.succ)).flatMap id := by
      rw [List.ofFn_succ, List.flatMap_cons, id_eq]
    have hidx_app : idx < (f 0 ++ (List.ofFn (fun i : Fin k => f i.succ)).flatMap id).length := by
      rwa [← h_eq]
    rw [List.getElem_of_eq h_eq hidx]
    by_cases hlt : idx < w
    · have hlt' : idx < (f 0).length := by rw [hw 0]; exact hlt
      rw [List.getElem_append_left hlt']
      have hd : idx / w = 0 := Nat.div_eq_of_lt hlt
      have hm : idx % w = idx := Nat.mod_eq_of_lt hlt
      congr 1
      · congr 1; exact Fin.ext hd.symm
      · exact hm.symm
    · have hge : (f 0).length ≤ idx := by rw [hw 0]; omega
      rw [List.getElem_append_right hge]
      have hidx' : idx - (f 0).length <
          ((List.ofFn (fun i : Fin k => f i.succ)).flatMap id).length := by
        rw [List.length_append] at hidx_app; omega
      rw [ih (fun i => f i.succ) (fun i => hw i.succ) (idx - (f 0).length) hidx']
      have heq_sub : idx - (f 0).length = idx - w := by rw [hw 0]
      have hd : (idx - w) / w + 1 = idx / w := by
        have hsub : idx = (idx - w) + w := by omega
        conv_rhs => rw [hsub, Nat.add_div_right _ hw1]
      have hm : (idx - w) % w = idx % w := by
        have : idx = (idx - w) + w := by omega
        conv_rhs => rw [this, Nat.add_mod_right]
      congr 1
      · congr 1; exact Fin.ext (by simp [heq_sub, hd])
      · rw [heq_sub, hm]

private theorem list_flatMap_eq_flatMap_id {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatMap id := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem list_getElem_append_left_of_le {α : Type*} (a b : List α) {i n : ℕ}
    (hlen : a.length = n) (h : i < n) (hi : i < (a ++ b).length) :
    (a ++ b)[i]'hi = a[i]'(hlen ▸ h) :=
  List.getElem_append_left (hlen ▸ h)

private theorem list_getElem_append_right_of_eq {α : Type*} (a b : List α) {i n : ℕ}
    (hlen : a.length = n) (h : n ≤ i) (hi : i < (a ++ b).length) :
    (a ++ b)[i]'hi = b[i - n]'(by rw [List.length_append, hlen] at hi; omega) := by
  have h1 : a.length ≤ i := hlen ▸ h
  rw [List.getElem_append_right h1]
  congr 1; omega

/-- Exact stream equality: `dcEmitCircStream` matches `Code.encode (dcCircData ...).sections`. -/
theorem dcEmitCircStream_eq (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut)
    (hcirc : List ℕ) :
    dcEmitCircStream (I.toFlat.1, dcBuildActive I.toFlat topo.2.2 hcirc) =
      Formalgo.Code.encode (Value := ℕ) (dcCircData I hI topo hcirc).sections := by
  let act := dcBuildActive I.toFlat topo.2.2 hcirc
  let d := dcCircData I hI topo hcirc
  let mAct := act.1.1
  let mult := act.1.2.2.2.1
  let Uc := act.1.2.2.2.2
  let epsC := I.d.U * I.D_ell * I.deltaDen * mult
  let gammaNum := I.deltaNum * (8 * I.d.U * I.D_ell * mult)
  have hmult_pos : 1 ≤ mult := by
    dsimp only [mult, act, dcBuildActive, dcMult]
    exact le_trans (by omega : 1 ≤ 2 * (I.d.n + I.d.m) + 2) (le_max_left _ _)
  have hUc_pos : 0 < Uc := by
    have := hI.d_valid.U_pos; have := hI.D_ell_pos; have := hI.deltaDen_pos
    dsimp only [Uc, act, dcBuildActive, dcU]; positivity
  -- Directly break down `Code.encode d.sections` into 7 explicit segments.
  let segE := (List.ofFn fun k : Fin mAct => d.edgeRow k).flatMap (fun r => r.length :: r)
  let segD := (List.ofFn fun v : Fin (2 * I.d.n) => NetData.signed (d.demand v)).flatMap
    (fun r => r.length :: r)
  let segG := (List.ofFn fun k : Fin mAct => [(d.group k).val, d.coeff k]).flatMap
    (fun r => r.length :: r)
  let segB := (List.ofFn fun j : Fin 2 => [(d.block j).val]).flatMap (fun r => r.length :: r)
  let segC := encodeSec (circuitRows Uc (recipCircuit gammaNum Uc))
  have hlenE : segE.length = 9 * mAct := by
    have := flatMap_ofFn_uniform_length (w := 8) d.edgeRow
      (fun _ => by simp [NetData.edgeRow, NetData.signed])
    change segE.length = mAct * 9 at this; omega
  have hlenD : segD.length = 6 * I.d.n := by
    have := flatMap_ofFn_uniform_length (w := 2)
      (fun v : Fin (2 * I.d.n) => NetData.signed (d.demand v))
      (fun _ => by simp [NetData.signed])
    change segD.length = (2 * I.d.n) * 3 at this; omega
  have hlenG : segG.length = 3 * mAct := by
    have := flatMap_ofFn_uniform_length (w := 2)
      (fun k : Fin mAct => [(d.group k).val, d.coeff k]) (fun _ => rfl)
    change segG.length = mAct * 3 at this; omega
  have hsegB_eq : segB = [1, 0, 1, 0] := by
    unfold segB
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hsegC_eq : segC =
      [6, 1, 4, 3, 0, 0, 0, 3, 1, gammaNum, 0, 3, 2, 0, 1, 3, 1, Uc, 0, 3, 4, 3, 2] :=
    recipCircuit_encodeSec_eq gammaNum hUc_pos
  have hflat : Formalgo.Code.encode (Value := ℕ) d.sections =
      [7, 1, 5, 2 * I.d.n, mAct, Uc, epsC, 1, mAct] ++
      segE ++ [2 * I.d.n] ++ segD ++
      [1, 2, 2, 1, mAct] ++ segG ++ [2] ++ segB ++ segC := by
    rw [code_encode_sections]
    unfold CircData.sections NetData.sections encodeSec
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append]
    have hcirc1 : (List.ofFn fun B : Fin d.K => circuitRows d.U (d.cost B).circuit) =
        [circuitRows Uc (recipCircuit gammaNum Uc)] := by
      change List.ofFn (fun _ : Fin 1 => circuitRows Uc (recipCircuit gammaNum Uc)) = _
      simp [List.ofFn_succ]
    rw [hcirc1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [segE, segD, segG, segB, segC, encodeSec, List.append_assoc, List.cons_append,
      List.nil_append]
    rfl
  have htotLen : (Formalgo.Code.encode (Value := ℕ) d.sections).length =
      dcCircStreamLen I.d.n mAct := by
    rw [hflat, hsegB_eq, hsegC_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]
    unfold dcCircStreamLen; omega
  -- Re-express `segE, segD, segG` as `flatMap id` of uniform-length `List.ofFn`.
  have hsegE_id : segE = (List.ofFn fun k : Fin mAct => (d.edgeRow k).length :: d.edgeRow k).flatMap id := by
    unfold segE; rw [list_flatMap_eq_flatMap_id, List.map_ofFn]; rfl
  have hsegD_id : segD = (List.ofFn fun v : Fin (2 * I.d.n) =>
      (NetData.signed (d.demand v)).length :: NetData.signed (d.demand v)).flatMap id := by
    unfold segD; rw [list_flatMap_eq_flatMap_id, List.map_ofFn]; rfl
  have hsegG_id : segG = (List.ofFn fun k : Fin mAct =>
      2 :: [(d.group k).val, d.coeff k]).flatMap id := by
    unfold segG; rw [list_flatMap_eq_flatMap_id, List.map_ofFn]; rfl
  apply List.ext_getElem
  · unfold dcEmitCircStream; rw [List.length_map, List.length_range, htotLen]; rfl
  · intro idx h1 h2
    unfold dcEmitCircStream
    rw [List.getElem_map, List.getElem_range]
    have hidx : idx < dcCircStreamLen I.d.n mAct := by
      have h' := h1
      simp only [dcEmitCircStream, List.length_map, List.length_range] at h'
      exact h'
    change dcEmitCircWord ((I.d.n, I.d.m, I.d.U, I.D_ell, I.deltaNum, I.deltaDen), act) idx =
      (Formalgo.Code.encode (Value := ℕ) d.sections)[idx]'(by rw [htotLen]; exact hidx)
    simp only [hflat]
    let eEnd := 9 + 9 * mAct
    let vEnd := eEnd + 1 + 6 * I.d.n
    let gStart := vEnd + 5
    let gEnd := gStart + 3 * mAct
    let cStart := gEnd + 5
    let p0 : List ℕ := [7, 1, 5, 2 * I.d.n, mAct, Uc, epsC, 1, mAct]
    let p1 := p0 ++ segE
    let p2 := p1 ++ [2 * I.d.n]
    let p3 := p2 ++ segD
    let p4 := p3 ++ [1, 2, 2, 1, mAct]
    let p5 := p4 ++ segG
    let p6 := p5 ++ [2]
    let p7 := p6 ++ segB
    have hp0 : p0.length = 9 := rfl
    have hp1 : p1.length = eEnd := by simp only [p1, List.length_append, hp0, hlenE]; rfl
    have hp2 : p2.length = eEnd + 1 := by simp only [p2, List.length_append, hp1]; rfl
    have hp3 : p3.length = vEnd := by simp only [p3, List.length_append, hp2, hlenD]; rfl
    have hp4 : p4.length = gStart := by simp only [p4, List.length_append, hp3]; rfl
    have hp5 : p5.length = gEnd := by simp only [p5, List.length_append, hp4, hlenG]; rfl
    have hp6 : p6.length = gEnd + 1 := by simp only [p6, List.length_append, hp5]; rfl
    have hp7 : p7.length = cStart := by
      simp only [p7, List.length_append, hp6, hsegB_eq, List.length_cons, List.length_nil]
      omega
    by_cases h0 : idx < 9
    · rw [list_getElem_append_left_of_le p7 segC hp7 (by omega),
        list_getElem_append_left_of_le p6 segB hp6 (by omega),
        list_getElem_append_left_of_le p5 [2] hp5 (by omega),
        list_getElem_append_left_of_le p4 segG hp4 (by omega),
        list_getElem_append_left_of_le p3 [1, 2, 2, 1, mAct] hp3 (by omega),
        list_getElem_append_left_of_le p2 segD hp2 (by omega),
        list_getElem_append_left_of_le p1 [2 * I.d.n] hp1 (by omega),
        list_getElem_append_left_of_le p0 segE hp0 (by omega)]
      interval_cases idx <;> simp [dcEmitCircWord, p0, mAct, mult, Uc, epsC]
    · by_cases hE : idx < eEnd
      · rw [list_getElem_append_left_of_le p7 segC hp7 (by omega),
          list_getElem_append_left_of_le p6 segB hp6 (by omega),
          list_getElem_append_left_of_le p5 [2] hp5 (by omega),
          list_getElem_append_left_of_le p4 segG hp4 (by omega),
          list_getElem_append_left_of_le p3 [1, 2, 2, 1, mAct] hp3 (by omega),
          list_getElem_append_left_of_le p2 segD hp2 (by omega),
          list_getElem_append_left_of_le p1 [2 * I.d.n] hp1 (by omega),
          list_getElem_append_right_of_eq p0 segE hp0 (by omega)]
        have hedgeRow_eq : ∀ k : Fin mAct,
            (d.edgeRow k).length :: d.edgeRow k =
              [8, act.2.1.getD k.val 0, act.2.2.1.getD k.val 0, 0, 0,
               act.2.2.2.1.getD k.val 0 * (8 * I.D_ell * I.deltaDen * mult), 0,
               act.2.2.2.2.2.getD k.val 0, 0] := fun k => by
          simp only [NetData.edgeRow, NetData.signed, d, dcCircData, List.cons_append,
            List.nil_append, List.length_cons, List.length_nil, Int.toNat_natCast, neg_zero,
            Int.toNat_zero]
          have h1 : (-(↑(act.2.2.2.1.getD k.val 0 *
              (8 * I.D_ell * I.deltaDen * mult)) : ℤ)).toNat = 0 :=
            Int.toNat_eq_zero.mpr (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
          have h2 : (-(↑(act.2.2.2.2.2.getD k.val 0) : ℤ)).toNat = 0 :=
            Int.toNat_eq_zero.mpr (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
          rw [h1, h2]
        conv_rhs => simp only [hsegE_id]
        rw [dcFlatMap_uniform_getElem (by omega : 0 < 9) _
          (fun _ => by simp [NetData.edgeRow, NetData.signed])]
        simp only [hedgeRow_eq]
        dsimp only [dcEmitCircWord]
        rw [if_neg h0, if_pos hE]
        obtain ⟨r, hr, hrem_lt⟩ : ∃ r, (idx - 9) % 9 = r ∧ r < 9 :=
          ⟨_, rfl, Nat.mod_lt _ (by omega)⟩
        interval_cases r <;> simp only [hr] <;> rfl
      · by_cases hV : idx < vEnd
        · rw [list_getElem_append_left_of_le p7 segC hp7 (by omega),
            list_getElem_append_left_of_le p6 segB hp6 (by omega),
            list_getElem_append_left_of_le p5 [2] hp5 (by omega),
            list_getElem_append_left_of_le p4 segG hp4 (by omega),
            list_getElem_append_left_of_le p3 [1, 2, 2, 1, mAct] hp3 (by omega)]
          by_cases hV0 : idx = eEnd
          · rw [list_getElem_append_left_of_le p2 segD hp2 (by omega),
              list_getElem_append_right_of_eq p1 [2 * I.d.n] hp1 (by omega)]
            dsimp only [dcEmitCircWord]
            rw [if_neg h0, if_neg hE, if_pos hV, if_pos hV0]
            simp [hV0]
          · rw [list_getElem_append_right_of_eq p2 segD hp2 (by omega)]
            conv_rhs => simp only [hsegD_id]
            rw [dcFlatMap_uniform_getElem (by omega : 0 < 3) _
              (fun _ => by simp [NetData.signed])]
            dsimp only [dcEmitCircWord]
            rw [if_neg h0, if_neg hE, if_pos hV, if_neg hV0]
            dsimp only [d, dcCircData, NetData.signed, eEnd, mAct]
            obtain ⟨r, hr, hlt3⟩ : ∃ r, (idx - (9 + 9 * act.1.1 + 1)) % 3 = r ∧ r < 3 :=
              ⟨_, rfl, Nat.mod_lt _ (by omega)⟩
            interval_cases r <;> simp only [hr] <;> rfl
        · by_cases hGS : idx < gStart
          · rw [list_getElem_append_left_of_le p7 segC hp7 (by omega),
              list_getElem_append_left_of_le p6 segB hp6 (by omega),
              list_getElem_append_left_of_le p5 [2] hp5 (by omega),
              list_getElem_append_left_of_le p4 segG hp4 (by omega),
              list_getElem_append_right_of_eq p3 [1, 2, 2, 1, mAct] hp3 (by omega)]
            dsimp only [dcEmitCircWord]
            rw [if_neg h0, if_neg hE, if_neg hV, if_pos hGS]
            dsimp only [vEnd, eEnd, mAct]
            obtain ⟨r, hr, hlt5⟩ : ∃ r, idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n) = r ∧ r < 5 :=
              ⟨_, rfl, by omega⟩
            interval_cases r <;> simp only [hr] <;> rfl
          · by_cases hGE : idx < gEnd
            · rw [list_getElem_append_left_of_le p7 segC hp7 (by omega),
                list_getElem_append_left_of_le p6 segB hp6 (by omega),
                list_getElem_append_left_of_le p5 [2] hp5 (by omega),
                list_getElem_append_right_of_eq p4 segG hp4 (by omega)]
              conv_rhs => simp only [hsegG_id]
              rw [dcFlatMap_uniform_getElem (by omega : 0 < 3) _ (fun _ => rfl)]
              dsimp only [dcEmitCircWord]
              rw [if_neg h0, if_neg hE, if_neg hV, if_neg hGS, if_pos hGE]
              dsimp only [d, dcCircData, gStart, vEnd, eEnd, mAct]
              obtain ⟨r, hr, hlt3⟩ :
                  ∃ r, (idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5)) % 3 = r ∧ r < 3 :=
                ⟨_, rfl, Nat.mod_lt _ (by omega)⟩
              interval_cases r <;> simp only [hr]
              · rfl
              · change (if 0 < act.2.2.2.2.1.getD _ 0 then 0 else 1) =
                  ((if 0 < act.2.2.2.2.1.getD _ 0 then (⟨0, by decide⟩ : Fin 2)
                    else ⟨1, by decide⟩).val)
                split_ifs <;> rfl
              · rfl
            · by_cases hCS : idx < cStart
              · rw [list_getElem_append_left_of_le p7 segC hp7 (by omega)]
                by_cases hCS0 : idx = gEnd
                · rw [list_getElem_append_left_of_le p6 segB hp6 (by omega),
                    list_getElem_append_right_of_eq p5 [2] hp5 (by omega)]
                  dsimp only [dcEmitCircWord]
                  rw [if_neg h0, if_neg hE, if_neg hV, if_neg hGS, if_neg hGE, if_pos hCS]
                  have h0' : idx - gEnd = 0 := by omega
                  rw [if_pos h0']; simp [hCS0]
                · rw [list_getElem_append_right_of_eq p6 segB hp6 (by omega)]
                  have hsub1 : idx - (gEnd + 1) = idx - gEnd - 1 := by omega
                  dsimp only [dcEmitCircWord]
                  rw [if_neg h0, if_neg hE, if_neg hV, if_neg hGS, if_neg hGE, if_pos hCS]
                  simp only [hsegB_eq, hsub1]
                  dsimp only [gEnd, gStart, vEnd, eEnd, mAct]
                  obtain ⟨r, hr, hge1, hlt5⟩ :
                      ∃ r, idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5 + 3 * act.1.1) = r ∧
                        1 ≤ r ∧ r < 5 := ⟨_, rfl, by omega, by omega⟩
                  interval_cases r <;> simp only [hr] <;> rfl
              · rw [list_getElem_append_right_of_eq p7 segC hp7 (by omega)]
                dsimp only [dcEmitCircWord]
                rw [if_neg h0, if_neg hE, if_neg hV, if_neg hGS, if_neg hGE, if_neg hCS]
                simp only [hsegC_eq]
                dsimp only [cStart, gEnd, gStart, vEnd, eEnd, mAct]
                obtain ⟨r, hr, hlt23⟩ :
                    ∃ r, idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5 + 3 * act.1.1 + 5) = r ∧
                      r < 23 := ⟨_, rfl, by unfold dcCircStreamLen at hidx; omega⟩
                interval_cases r <;> simp only [hr] <;> rfl

/-! ## 7. Non-Degenerate Postprocessing (`dcPostprocess`) & End-to-End Correctness -/

/-- Exact pure-functional postprocessing after `circSolverRegion` returns `y`:
extracts `(dpPos, dpNeg)` on active arcs, runs `breakpointMin`, cancels `D_y` in `φ₀ = τ* · pOut`,
computes exact `K_top` in units of `1 / (tauDen * D_ell)`, and returns
`((y.1, tauDen * D_ell), (phiPos, phiNeg))`. -/
def dcPostprocess (x : DualCertFlat) (topo : SccTopoOut) (act : DcActive) (y : Output) :
    DualCertOut :=
  let n := x.1.1
  let m := x.1.2.1
  let D_ell := x.1.2.2.2.1
  let tail := x.2.1
  let head := x.2.2.1
  let ellNum := x.2.2.2.2.2
  let numComps := topo.1
  let compGate := topo.2.1
  let intraMask := topo.2.2
  let mAct := act.1.1
  let lMax := act.1.2.2.1
  let aTail := act.2.1
  let aHead := act.2.2.1
  let aCap := act.2.2.2.1
  let aLen := act.2.2.2.2.1
  let prices := y.2.2.2
  let dpPos := (List.range mAct).map fun k =>
    (prices.getD (aTail.getD k 0) (0, 0)).1 + (prices.getD (aHead.getD k 0) (0, 0)).2
  let dpNeg := (List.range mAct).map fun k =>
    (prices.getD (aTail.getD k 0) (0, 0)).2 + (prices.getD (aHead.getD k 0) (0, 0)).1
  let dMax := (List.range mAct).foldl (fun acc k =>
    max acc (dpPos.getD k 0 - dpNeg.getD k 0)) 0
  let L_bp := max 1 lMax
  let D_bp := max 1 dMax
  let tau := breakpointMin ((mAct, L_bp, D_bp), (aCap, aLen, dpPos, dpNeg))
  let tauNum := tau.1
  let tauDen := tau.2
  let phi0Pos := (List.range n).map fun v =>
    if intraMask.getD v 0 = 1 then tauNum * (prices.getD (2 * v + 1) (0, 0)).1 else 0
  let phi0Neg := (List.range n).map fun v =>
    if intraMask.getD v 0 = 1 then tauNum * (prices.getD (2 * v + 1) (0, 0)).2 else 0
  let kTop := (List.range m).foldl (fun acc e =>
    let u := tail.getD e 0
    let v := head.getD e 0
    let lhs := ellNum.getD e 0 * tauDen + phi0Pos.getD v 0 + phi0Neg.getD u 0
    let rhs := phi0Neg.getD v 0 + phi0Pos.getD u 0
    acc + (lhs - rhs)) 0
  let phiPos := (List.range n).map fun v =>
    phi0Pos.getD v 0 + kTop * (numComps - compGate.getD (2 * v) 0)
  ((y.1, tauDen * D_ell), (phiPos, phi0Neg))

private theorem dcOrig_mem_arcs (I : DualCertData) (topo : SccTopoOut)
    (j : Fin (dcIntraOrigArcs I topo).length) :
    I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val ∈ dcActArcs I.d.n I.d.m topo.2.2 := by
  have hm : (dcIntraOrigArcs I topo)[j.val]'j.isLt ∈ dcIntraOrigArcs I topo :=
    List.getElem_mem j.isLt
  simp only [dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hm
  exact (dcActArcs_mem_iff _ _ _ _).mpr
    ⟨by have := ((dcIntraOrigArcs I topo)[j.val]'j.isLt).isLt; omega, hm⟩

private noncomputable def dcPIn (I : DualCertData) (topo : SccTopoOut) (y : Output) :
    Fin I.d.n → ℝ := fun v =>
  if topo.2.2.getD v.val 0 = 1 then y.price (n := 2 * I.d.n) ⟨2 * v.val, by omega⟩ else 0

private noncomputable def dcPOut (I : DualCertData) (topo : SccTopoOut) (y : Output) :
    Fin I.d.n → ℝ := fun v =>
  if topo.2.2.getD v.val 0 = 1 then y.price (n := 2 * I.d.n) ⟨2 * v.val + 1, by omega⟩ else 0

private noncomputable def dcToGateV (I : DualCertData) (topo : SccTopoOut)
    (g : Fin (dcActArcs I.d.n I.d.m topo.2.2).length → ℝ) : Fin I.d.n → ℝ := fun v =>
  if hm : v.val ∈ dcActArcs I.d.n I.d.m topo.2.2 then
    g ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩
  else 0

private noncomputable def dcToGateE (I : DualCertData) (topo : SccTopoOut)
    (g : Fin (dcActArcs I.d.n I.d.m topo.2.2).length → ℝ) :
    Fin (dcIntraOrigArcs I topo).length → ℝ := fun j =>
  g ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf (I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val),
    List.idxOf_lt_length_iff.mpr (dcOrig_mem_arcs I topo j)⟩

private theorem dcSum_active (I : DualCertData) (hI : I.Valid) (topo : SccTopoOut)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1)
    (fv : Fin I.d.n → ℝ) (fe : Fin (dcIntraOrigArcs I topo).length → ℝ)
    (fk : Fin (dcActArcs I.d.n I.d.m topo.2.2).length → ℝ)
    (hfv0 : ∀ v : Fin I.d.n, v.val ∉ dcActArcs I.d.n I.d.m topo.2.2 → fv v = 0)
    (hfv : ∀ v : Fin I.d.n, (hm : v.val ∈ dcActArcs I.d.n I.d.m topo.2.2) →
      fk ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩ = fv v)
    (hfe : ∀ j : Fin (dcIntraOrigArcs I topo).length,
      fk ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf
          (I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val),
        List.idxOf_lt_length_iff.mpr (dcOrig_mem_arcs I topo j)⟩ = fe j) :
    ∑ k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length, fk k =
      (∑ v : Fin I.d.n, fv v) + (∑ j : Fin (dcIntraOrigArcs I topo).length, fe j) := by
  classical
  let arcs := dcActArcs I.d.n I.d.m topo.2.2
  have hnd : arcs.Nodup := dcActArcs_nodup I.d.n I.d.m topo.2.2
  let origArcs := dcIntraOrigArcs I topo
  have hndO : origArcs.Nodup := (List.nodup_finRange I.d.m).filter _
  have horig_mem_arcs := dcOrig_mem_arcs I topo
  have hsplit : ∑ k : Fin arcs.length, fk k =
      (∑ k ∈ Finset.univ.filter (fun k : Fin arcs.length => arcs[k.val]'k.isLt < I.d.n), fk k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin arcs.length => ¬ arcs[k.val]'k.isLt < I.d.n), fk k) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  congr 1
  · have hsub : ∑ v : Fin I.d.n, fv v =
        ∑ v ∈ Finset.univ.filter (fun v : Fin I.d.n => v.val ∈ arcs), fv v := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro v _ hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact hfv0 v hnot
    rw [hsub]
    refine Finset.sum_nbij (fun k : Fin arcs.length =>
      if h : arcs[k.val]'k.isLt < I.d.n then (⟨arcs[k.val]'k.isLt, h⟩ : Fin I.d.n)
      else ⟨0, by have := hI.d_valid.n_ge_two; omega⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simp [hk, List.getElem_mem k.isLt]
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      simp only [dif_pos hk1, dif_pos hk2] at heq
      have hv : arcs[k1.val]'k1.isLt = arcs[k2.val]'k2.isLt := congrArg Fin.val heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv)
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv
      refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · have hlt : arcs[idx]'hidx < I.d.n := by omega
        simp only [dif_pos hlt]
        exact Fin.ext hget
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [dif_pos hk]
      have hm : arcs[k.val]'k.isLt ∈ arcs := List.getElem_mem k.isLt
      have hidx_eq : (⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf (arcs[k.val]'k.isLt),
          List.idxOf_lt_length_iff.mpr hm⟩ : Fin (dcActArcs I.d.n I.d.m topo.2.2).length) = k :=
        Fin.ext (List.Nodup.idxOf_getElem hnd k.val k.isLt)
      have h := hfv ⟨arcs[k.val]'k.isLt, hk⟩ hm
      rwa [hidx_eq] at h
  · refine Finset.sum_nbij (fun k : Fin arcs.length =>
      let a := arcs[k.val]'k.isLt
      if h : a < I.d.n then ⟨0, by
        obtain ⟨e0, he0, _⟩ := (dcHasPosIntra_eq_one_iff I topo).mp hpos
        have hm : e0 ∈ origArcs := by
          simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          exact he0
        exact List.length_pos_of_mem hm⟩
      else
        have ha_lt : a < I.d.n + I.d.m :=
          ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt)).1
        have hi : topo.2.2.getD a 0 = 1 :=
          ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt)).2
        have hmE : (⟨a - I.d.n, by omega⟩ : Fin I.d.m) ∈ origArcs := by
          simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          rwa [show I.d.n + (a - I.d.n) = a by omega]
        ⟨origArcs.idxOf ⟨a - I.d.n, by omega⟩, List.idxOf_lt_length_iff.mpr hmE⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      simp only [dif_neg hk1, dif_neg hk2, Fin.mk.injEq] at heq
      have ha1 := ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k1.isLt))
      have ha2 := ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k2.isLt))
      have hm1 : (⟨arcs[k1.val]'k1.isLt - I.d.n, by omega⟩ : Fin I.d.m) ∈ origArcs := by
        simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        rw [show I.d.n + (arcs[k1.val]'k1.isLt - I.d.n) = arcs[k1.val]'k1.isLt by omega]
        exact ha1.2
      have hm2 : (⟨arcs[k2.val]'k2.isLt - I.d.n, by omega⟩ : Fin I.d.m) ∈ origArcs := by
        simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        rw [show I.d.n + (arcs[k2.val]'k2.isLt - I.d.n) = arcs[k2.val]'k2.isLt by omega]
        exact ha2.2
      have hget1 : origArcs[origArcs.idxOf ⟨arcs[k1.val]'k1.isLt - I.d.n, by omega⟩]'(
          List.idxOf_lt_length_iff.mpr hm1) = ⟨arcs[k1.val]'k1.isLt - I.d.n, by omega⟩ :=
        List.getElem_idxOf _
      have hget2 : origArcs[origArcs.idxOf ⟨arcs[k2.val]'k2.isLt - I.d.n, by omega⟩]'(
          List.idxOf_lt_length_iff.mpr hm2) = ⟨arcs[k2.val]'k2.isLt - I.d.n, by omega⟩ :=
        List.getElem_idxOf _
      have hfin_eq : (⟨arcs[k1.val]'k1.isLt - I.d.n, by omega⟩ : Fin I.d.m) =
          ⟨arcs[k2.val]'k2.isLt - I.d.n, by omega⟩ := by
        rw [← hget1, ← hget2]; congr 1
      have hval_eq : arcs[k1.val]'k1.isLt = arcs[k2.val]'k2.isLt := by
        have := congrArg Fin.val hfin_eq; dsimp only at this; omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval_eq)
    · intro j _
      have hm := horig_mem_arcs j
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
      have hget' : arcs[idx]'hidx = I.d.n + (origArcs[j.val]'j.isLt).val := hget
      refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · have hnot : ¬ arcs[idx]'hidx < I.d.n := by omega
        simp only [dif_neg hnot]
        apply Fin.ext
        have hfin : (⟨arcs[idx]'hidx - I.d.n, by omega⟩ : Fin I.d.m) = origArcs[j.val]'j.isLt := by
          apply Fin.ext; dsimp only; omega
        simp only [hfin]
        exact List.Nodup.idxOf_getElem hndO j.val j.isLt
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [dif_neg hk]
      have ha := ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt))
      have hmE : (⟨arcs[k.val]'k.isLt - I.d.n, by omega⟩ : Fin I.d.m) ∈ origArcs := by
        simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        rw [show I.d.n + (arcs[k.val]'k.isLt - I.d.n) = arcs[k.val]'k.isLt by omega]
        exact ha.2
      set j : Fin origArcs.length :=
        ⟨origArcs.idxOf ⟨arcs[k.val]'k.isLt - I.d.n, by omega⟩, List.idxOf_lt_length_iff.mpr hmE⟩
      have hj_val : I.d.n + (origArcs[j.val]'j.isLt).val = arcs[k.val]'k.isLt := by
        have hg : origArcs[j.val]'j.isLt = ⟨arcs[k.val]'k.isLt - I.d.n, by omega⟩ :=
          List.getElem_idxOf _
        rw [hg]; dsimp only; omega
      have hidx_eq : (⟨arcs.idxOf (I.d.n + (origArcs[j.val]'j.isLt).val),
          List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩ : Fin arcs.length) = k := by
        apply Fin.ext; simp only [hj_val]
        exact List.Nodup.idxOf_getElem hnd k.val k.isLt
      have h := hfe j
      rwa [hidx_eq] at h

private theorem dcDp_active (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) (y : Output)
    (k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length) :
    let cIn := dcCircInput I hI ht hh hpos
    let I_b := cIn.1.problem cIn.2.toShape
    let a := (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt
    y.price (n := 2 * I.d.n) (I_b.G.tail k) - y.price (n := 2 * I.d.n) (I_b.G.head k) =
      if h : a < I.d.n then dcPIn I topo y ⟨a, h⟩ - dcPOut I topo y ⟨a, h⟩
      else
        have ha_lt : a < I.d.n + I.d.m :=
          ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt)).1
        dcPOut I topo y (I.d.tail ⟨a - I.d.n, by omega⟩) -
          dcPIn I topo y (I.d.head ⟨a - I.d.n, by omega⟩) := by
  intro cIn I_b a
  have hIbn : I_b.n = 2 * I.d.n := rfl
  let act := dcBuildActive I.toFlat topo.2.2 hcirc
  let G := I.d.toDigraph
  have hm : a ∈ dcActArcs I.d.n I.d.m topo.2.2 := List.getElem_mem k.isLt
  have ⟨ha_lt, hi⟩ := (dcActArcs_mem_iff _ _ _ _).mp hm
  have htl : (I_b.G.tail k).val =
      if hlt : a < I.d.n then 2 * a else 2 * (I.d.tail ⟨a - I.d.n, by omega⟩).val + 1 := by
    change act.2.1.getD k.val 0 = _
    dsimp only [act, dcBuildActive, DualCertData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt),
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ k.isLt]
    split_ifs with hlt
    · rfl
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  have hhd : (I_b.G.head k).val =
      if hlt : a < I.d.n then 2 * a + 1 else 2 * (I.d.head ⟨a - I.d.n, by omega⟩).val := by
    change act.2.2.1.getD k.val 0 = _
    dsimp only [act, dcBuildActive, DualCertData.toFlat]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt),
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ k.isLt]
    split_ifs with hlt
    · rfl
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  split_ifs with hlt
  · have ht_fin : I_b.G.tail k = ⟨2 * a, by omega⟩ := Fin.ext (by simpa [hlt] using htl)
    have hh_fin : I_b.G.head k = ⟨2 * a + 1, by omega⟩ := Fin.ext (by simpa [hlt] using hhd)
    rw [ht_fin, hh_fin]; simp only [dcPIn, dcPOut, hi, ↓reduceIte]; rfl
  · have he : a - I.d.n < I.d.m := by omega
    have hi_e : topo.2.2.getD (I.d.n + (⟨a - I.d.n, he⟩ : Fin I.d.m).val) 0 = 1 := by
      dsimp only; rw [show I.d.n + (a - I.d.n) = a by omega]; exact hi
    have hact_uv := gateTopo_vertex_active G ht (e := ⟨a - I.d.n, he⟩) hi_e
    have ht_fin : I_b.G.tail k = ⟨2 * (I.d.tail ⟨a - I.d.n, he⟩).val + 1, by
        have := (I.d.tail ⟨a - I.d.n, he⟩).isLt; omega⟩ := Fin.ext (by simpa [hlt] using htl)
    have hh_fin : I_b.G.head k = ⟨2 * (I.d.head ⟨a - I.d.n, he⟩).val, by
        have := (I.d.head ⟨a - I.d.n, he⟩).isLt; omega⟩ := Fin.ext (by simpa [hlt] using hhd)
    rw [ht_fin, hh_fin]
    simp only [dcPIn, dcPOut, G, DirectedCutData.toDigraph] at hact_uv ⊢
    rw [if_pos hact_uv.1, if_pos hact_uv.2]; rfl

/-- Steps 1–5 of `dcPostprocess_accepts`: from `AcceptsDual`, extract a valid gate circulation
`(zV, zE)` on `dcIntraGraph` and the reciprocal dual approximation at `ε₀ = 1/8`. -/
private theorem dcPostprocess_recip_approx (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1)
    {y : Output} (hacc : AcceptsDual ((dcCircInput I hI ht hh hpos).1.problem
      (dcCircInput I hI ht hh hpos).2.toShape)
      (dcCircInput I hI ht hh hpos).1.ε (dcCircInput I hI ht hh hpos).1.δ y) :
    let Gin := dcIntraGraph I topo
    let cin := dcIntraCaps I hI topo
    let ellIn := dcIntraEll I topo
    let zV := dcToGateV I topo (y.flow (m := (dcActArcs I.d.n I.d.m topo.2.2).length))
    let zE := dcToGateE I topo (y.flow (m := (dcActArcs I.d.n I.d.m topo.2.2).length))
    IsGateCirc Gin cin zV zE ∧
      1 / ((∑ j, zE j * ellIn j) + I.deltaReal) ≤
        (1 + 2 * (1 / 8 : ℝ)) *
          gateRecipDual Gin cin ellIn (dcPIn I topo y) (dcPOut I topo y) I.deltaReal := by
  classical
  let act := dcBuildActive I.toFlat topo.2.2 hcirc
  let cIn := dcCircInput I hI ht hh hpos
  let d := cIn.1
  let I_b := d.problem cIn.2.toShape
  let arcs := dcActArcs I.d.n I.d.m topo.2.2
  let Gin := dcIntraGraph I topo
  let cin := dcIntraCaps I hI topo
  let ellIn := dcIntraEll I topo
  let origArcs := dcIntraOrigArcs I topo
  have hIbn : I_b.n = 2 * I.d.n := rfl
  have hndO : origArcs.Nodup := (List.nodup_finRange I.d.m).filter _
  obtain ⟨_, _, _, hfeas, hobj_le⟩ := hacc
  have hU_rpos : (0 : ℝ) < (I.d.U : ℝ) := hI.d_valid.U_pos_real
  have hUc_rpos : (0 : ℝ) < (d.U : ℝ) := cIn.2.net.U_pos
  have hmult_pos : 1 ≤ act.1.2.2.2.1 := by
    dsimp only [act, dcBuildActive, dcMult]
    exact le_trans (by omega : 1 ≤ 2 * (I.d.n + I.d.m) + 2) (le_max_left _ _)
  have horig_mem_arcs := dcOrig_mem_arcs I topo
  have hsum_active := dcSum_active I hI topo hpos
  have hdp_active := dcDp_active I hI ht hh hpos y
  have hupper_eq : ∀ k : Fin arcs.length,
      I_b.upper k = ((act.2.2.2.1.getD k.val 0 : ℕ) : ℝ) / (I.d.U : ℝ) := by
    intro k
    change (((act.2.2.2.1.getD k.val 0 * (8 * I.D_ell * I.deltaDen * act.1.2.2.2.1) : ℕ) : ℤ) : ℝ) /
      (d.U : ℝ) = _
    have hdU : (d.U : ℝ) = (I.d.U : ℝ) * ((8 * I.D_ell * I.deltaDen * act.1.2.2.2.1 : ℕ) : ℝ) := by
      change (dcU I.d.U I.D_ell I.deltaDen act.1.2.2.2.1 : ℝ) = _
      unfold dcU; push_cast; ring
    have hfac_ne : ((8 * I.D_ell * I.deltaDen * act.1.2.2.2.1 : ℕ) : ℝ) ≠ 0 := by
      have := hI.D_ell_pos; have := hI.deltaDen_pos; positivity
    rw [hdU, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ hfac_ne]
  have hgamma_eq : ((I.deltaNum * (8 * I.d.U * I.D_ell * act.1.2.2.2.1) : ℕ) : ℝ) / (d.U : ℝ) =
      I.deltaReal := by
    unfold DualCertData.deltaReal
    have hdU : (d.U : ℝ) = (I.deltaDen : ℝ) * ((8 * I.d.U * I.D_ell * act.1.2.2.2.1 : ℕ) : ℝ) := by
      change (dcU I.d.U I.D_ell I.deltaDen act.1.2.2.2.1 : ℝ) = _
      unfold dcU; push_cast; ring
    have hfac_ne : ((8 * I.d.U * I.D_ell * act.1.2.2.2.1 : ℕ) : ℝ) ≠ 0 := by
      have := hI.d_valid.U_pos; have := hI.D_ell_pos; positivity
    rw [hdU, Nat.cast_mul, mul_div_mul_right _ _ hfac_ne]
  let pIn := dcPIn I topo y
  let pOut := dcPOut I topo y
  let toGateV := dcToGateV I topo
  let toGateE := dcToGateE I topo
  let c := I.d.toCapacities hI.d_valid
  -- Step 2: Objective & priceTerm formulas for any `g : Fin arcs.length → ℝ`.
  have hload0_eq : ∀ g : Fin arcs.length → ℝ,
      I_b.load g ⟨0, by change 0 < 2; decide⟩ = ∑ j : Fin origArcs.length, ellIn j * toGateE g j := by
    intro g
    unfold BlockInstance.load
    rw [Finset.sum_filter]
    have hsum := hsum_active (fun _ => 0) (fun j => ellIn j * toGateE g j)
      (fun k => if I_b.group k = ⟨0, by change 0 < 2; decide⟩ then
        I_b.coeff k * (g k - I_b.lower k) else 0)
      (fun _ _ => rfl)
      (fun v hm => by
        set k : Fin arcs.length := ⟨arcs.idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩
        have hlen0 : act.2.2.2.2.1.getD k.val 0 = 0 := by
          dsimp only [act, dcBuildActive, DualCertData.toFlat]
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ k.isLt]
          have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt = v.val := List.getElem_idxOf _
          rw [hg, if_pos v.isLt]
        have hgr : I_b.group k ≠ ⟨0, by change 0 < 2; decide⟩ := by
          change (if 0 < act.2.2.2.2.1.getD k.val 0 then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩) ≠ _
          rw [hlen0]
          simp only [lt_self_iff_false, ↓reduceIte]
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        simp [hgr])
      (fun j => by
        set k : Fin arcs.length :=
          ⟨arcs.idxOf (I.d.n + (origArcs[j.val]'j.isLt).val),
            List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
        have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt =
            I.d.n + (origArcs[j.val]'j.isLt).val := List.getElem_idxOf _
        have hlenE : act.2.2.2.2.1.getD k.val 0 = I.ellNum (origArcs[j.val]'j.isLt) := by
          dsimp only [act, dcBuildActive, DualCertData.toFlat]
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ k.isLt, hg]
          rw [if_neg (by omega), show I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n =
            (origArcs[j.val]'j.isLt).val by omega]
          rw [List.getD_eq_getElem _ _ (by simp [(origArcs[j.val]'j.isLt).isLt]), List.getElem_ofFn]
        have hlow : I_b.lower k = 0 := by change ((0 : ℤ) : ℝ) / (d.U : ℝ) = 0; simp
        rw [hlow, sub_zero]
        by_cases hposE : 0 < I.ellNum (origArcs[j.val]'j.isLt)
        · have hgr : I_b.group k = ⟨0, by change 0 < 2; decide⟩ := by
            change (if 0 < act.2.2.2.2.1.getD k.val 0 then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩) = _
            rw [hlenE, if_pos hposE]; rfl
          rw [if_pos hgr]
          have hco : I_b.coeff k = ellIn j := by
            change ((if 0 < act.2.2.2.2.1.getD k.val 0 then
              act.2.2.2.2.1.getD k.val 0 * (8 * I.d.U * I.deltaDen * act.1.2.2.2.1) else 1 : ℕ) : ℝ) /
              (d.U : ℝ) = _
            rw [hlenE, if_pos hposE]
            dsimp only [ellIn, dcIntraEll, DualCertData.ellReal]
            have hdU : (d.U : ℝ) = (I.D_ell : ℝ) * ((8 * I.d.U * I.deltaDen * act.1.2.2.2.1 : ℕ) : ℝ) := by
              change (dcU I.d.U I.D_ell I.deltaDen act.1.2.2.2.1 : ℝ) = _
              unfold dcU; push_cast; ring
            have hfac_ne : ((8 * I.d.U * I.deltaDen * act.1.2.2.2.1 : ℕ) : ℝ) ≠ 0 := by
              have := hI.d_valid.U_pos; have := hI.deltaDen_pos; positivity
            rw [hdU, Nat.cast_mul, mul_div_mul_right _ _ hfac_ne]
          rw [hco]; rfl
        · have hz : I.ellNum ((dcIntraOrigArcs I topo)[j.val]'j.isLt) = 0 := by
            dsimp only [origArcs] at hposE; omega
          have hgr : I_b.group k ≠ ⟨0, by change 0 < 2; decide⟩ := by
            change (if 0 < act.2.2.2.2.1.getD k.val 0 then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩) ≠ _
            rw [hlenE, hz]
            simp only [lt_self_iff_false, ↓reduceIte]
            intro h; exact absurd (congrArg Fin.val h) (by simp)
          rw [if_neg hgr]
          simp [ellIn, dcIntraEll, DualCertData.ellReal, hz])
    change (∑ k : Fin arcs.length, if I_b.group k = ⟨0, by change 0 < 2; decide⟩ then
      I_b.coeff k * (g k - I_b.lower k) else 0) = _
    rw [hsum, Finset.sum_const_zero, zero_add]
  have hobj_eq : ∀ g : Fin arcs.length → ℝ,
      I_b.objective g = 1 / ((∑ j : Fin origArcs.length, ellIn j * toGateE g j) + I.deltaReal) := by
    intro g
    unfold BlockInstance.objective BlockInstance.totalCost
    have huniv_K : (Finset.univ : Finset (Fin I_b.K)) = {⟨0, by change 0 < 1; decide⟩} := by
      ext B
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := B.isLt; change B.val < 1 at this; change B.val = 0; omega)
    rw [huniv_K, Finset.sum_singleton]
    change (recipCircuit _ d.U).cost (I_b.load g) = _
    rw [recipCircuit_cost_eq _ (by exact_mod_cast hUc_rpos)]
    exact congrArg (1 / ·) (congrArg₂ (· + ·) (hload0_eq g) hgamma_eq)
  have hprice_eq : ∀ g : Fin arcs.length → ℝ,
      priceTerm I_b (y.price (n := 2 * I.d.n)) g =
        ∑ a : Fin I.d.n ⊕ Fin origArcs.length,
          gateDp Gin pIn pOut a * Sum.elim (toGateV g) (toGateE g) a := by
    intro g
    unfold priceTerm BlockFlow.Digraph.inflow
    have hdem0 : ∀ u : Fin I_b.n, I_b.demand u = 0 := fun _ => by
      change ((0 : ℤ) : ℝ) / (d.U : ℝ) = 0; simp
    simp_rw [hdem0, zero_sub, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    have hswap : -(∑ u : Fin I_b.n, ∑ k : Fin arcs.length,
        y.price (n := I_b.n) u *
          ((if I_b.G.head k = u then g k else 0) - (if I_b.G.tail k = u then g k else 0))) =
        ∑ k : Fin arcs.length,
          (y.price (n := I_b.n) (I_b.G.tail k) - y.price (n := I_b.n) (I_b.G.head k)) * g k := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      let hu : Fin I_b.n := I_b.G.head k
      let tu : Fin I_b.n := I_b.G.tail k
      let gk : ℝ := g k
      change -(∑ u : Fin I_b.n, y.price (n := I_b.n) u *
          ((if hu = u then gk else 0) - (if tu = u then gk else 0))) =
        (y.price (n := I_b.n) tu - y.price (n := I_b.n) hu) * gk
      simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      ring
    change -(∑ u : Fin I_b.n, ∑ k : Fin arcs.length,
        y.price (n := I_b.n) u *
          ((if I_b.G.head k = u then g k else 0) - (if I_b.G.tail k = u then g k else 0))) = _
    rw [hswap, Fintype.sum_sum_type]
    change ∑ k : Fin arcs.length,
        (y.price (n := 2 * I.d.n) (I_b.G.tail k) - y.price (n := 2 * I.d.n) (I_b.G.head k)) * g k = _
    refine hsum_active _ _ _ ?_ ?_ ?_
    · intro v hnot
      have h0 : topo.2.2.getD v.val 0 ≠ 1 := fun h1 =>
        hnot ((dcActArcs_mem_iff _ _ _ _).mpr ⟨by omega, h1⟩)
      simp only [gateDp, Sum.elim_inl, pIn, pOut, dcPIn, dcPOut, if_neg h0, sub_self, zero_mul]
    · intro v hm
      set k : Fin arcs.length := ⟨arcs.idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩
      have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt = v.val := List.getElem_idxOf _
      have hdp := hdp_active k
      simp only [hg, dif_pos v.isLt] at hdp
      rw [hdp]; simp [gateDp, toGateV, dcToGateV, pIn, pOut, hm, k]; left; rfl
    · intro j
      set k : Fin arcs.length :=
        ⟨arcs.idxOf (I.d.n + (origArcs[j.val]'j.isLt).val),
          List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
      have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt =
          I.d.n + (origArcs[j.val]'j.isLt).val := List.getElem_idxOf _
      have hdp := hdp_active k
      have hnot : ¬ (I.d.n + (origArcs[j.val]'j.isLt).val) < I.d.n := by omega
      simp only [hg, dif_neg hnot] at hdp
      have hsub : I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n = (origArcs[j.val]'j.isLt).val := by
        omega
      rw [hdp]
      simp only [gateDp, Sum.elim_inr, toGateE, dcToGateE, pIn, pOut, k, Gin, dcIntraGraph]
      congr 1
      have hfin : (⟨I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n, by
          have := (origArcs[j.val]'j.isLt).isLt; omega⟩ : Fin I.d.m) = origArcs[j.val]'j.isLt :=
        Fin.ext hsub
      rw [hfin]
  -- Step 3: `IsGateCirc Gin cin zV zE` from `I_b.Feasible y.flow`.
  let zV : Fin I.d.n → ℝ := toGateV (y.flow (m := arcs.length))
  let zE : Fin origArcs.length → ℝ := toGateE (y.flow (m := arcs.length))
  have hz_gate : IsGateCirc Gin cin zV zE := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; dsimp only [zV, toGateV, dcToGateV]; split_ifs with hm
      · set k : Fin arcs.length := ⟨arcs.idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩
        have h1 := (hfeas.1 k).1
        change ((0 : ℤ) : ℝ) / (d.U : ℝ) ≤ _ at h1
        simp only [Int.cast_zero, zero_div] at h1; exact h1
      · exact le_rfl
    · intro v; dsimp only [zV, toGateV, dcToGateV]; split_ifs with hm
      · set k : Fin arcs.length := ⟨arcs.idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩
        have h1 := (hfeas.1 k).2
        rw [hupper_eq k, dcBuildActive_aCap_real I hI topo hcirc k] at h1
        have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt = v.val := List.getElem_idxOf _
        simp only [hg, dif_pos v.isLt] at h1
        exact h1
      · exact cGateV_nonneg Gin cin v
    · intro j
      set k : Fin arcs.length :=
        ⟨arcs.idxOf (I.d.n + (origArcs[j.val]'j.isLt).val),
          List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
      have h1 := (hfeas.1 k).1
      change ((0 : ℤ) : ℝ) / (d.U : ℝ) ≤ _ at h1
      simp only [Int.cast_zero, zero_div] at h1; exact h1
    · intro j
      set k : Fin arcs.length :=
        ⟨arcs.idxOf (I.d.n + (origArcs[j.val]'j.isLt).val),
          List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
      have h1 := (hfeas.1 k).2
      rw [hupper_eq k, dcBuildActive_aCap_real I hI topo hcirc k] at h1
      have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt =
          I.d.n + (origArcs[j.val]'j.isLt).val := List.getElem_idxOf _
      have hnot : ¬ (I.d.n + (origArcs[j.val]'j.isLt).val) < I.d.n := by omega
      simp only [hg, dif_neg hnot] at h1
      have hfin : (⟨I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n, by
          have := (origArcs[j.val]'j.isLt).isLt; omega⟩ : Fin I.d.m) = origArcs[j.val]'j.isLt :=
        Fin.ext (by dsimp only; omega)
      have hidx : (⟨(dcIntraOrigArcs I topo).idxOf ⟨I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n, by
          have := (origArcs[j.val]'j.isLt).isLt; omega⟩,
          List.idxOf_lt_length_iff.mpr (by rw [hfin]; exact List.getElem_mem j.isLt)⟩ :
          Fin (dcIntraOrigArcs I topo).length) = j := by
        apply Fin.ext; simp only [hfin]; exact List.Nodup.idxOf_getElem hndO j.val j.isLt
      rw [hidx] at h1
      exact h1
    · -- `Gin.inFlow zE v = zV v`: flow conservation at vertex `2 * v` in `I_b`.
      intro v
      have hbal := hfeas.2 ⟨2 * v.val, by change 2 * v.val < 2 * I.d.n; omega⟩
      have hdem0 : I_b.demand ⟨2 * v.val, by change 2 * v.val < 2 * I.d.n; omega⟩ = 0 := by
        change ((0 : ℤ) : ℝ) / (d.U : ℝ) = 0; simp
      rw [hdem0] at hbal
      unfold BlockFlow.Digraph.inflow at hbal
      have hsum := hsum_active
        (fun w => if w = v then -zV v else 0)
        (fun j => if Gin.head j = v then zE j else 0)
        (fun k => (if I_b.G.head k = ⟨2 * v.val, by omega⟩ then y.flow (m := arcs.length) k else 0) -
          (if I_b.G.tail k = ⟨2 * v.val, by omega⟩ then y.flow (m := arcs.length) k else 0))
        (fun w hnot => by
          split_ifs with hw
          · subst hw; simp [zV, toGateV, dcToGateV, hnot]
          · rfl)
        (fun w hm => by
          set k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length :=
            ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf w.val, List.idxOf_lt_length_iff.mpr hm⟩
          have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt = w.val := List.getElem_idxOf _
          have htl : (I_b.G.tail k).val = 2 * w.val := by
            change act.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_pos w.isLt]
          have hhd : (I_b.G.head k).val = 2 * w.val + 1 := by
            change act.2.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_pos w.isLt]
          have hne_h : I_b.G.head k ≠ ⟨2 * v.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hiff_t : I_b.G.tail k = ⟨2 * v.val, by omega⟩ ↔ w = v := by
            constructor
            · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
            · intro h; subst h; exact Fin.ext htl
          rw [if_neg hne_h]; by_cases hw : w = v
          · rw [if_pos (hiff_t.mpr hw), if_pos hw]; subst hw; simp [zV, toGateV, dcToGateV, hm, k]
          · rw [if_neg (mt hiff_t.mp hw), if_neg hw]; ring)
        (fun j => by
          set k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length :=
            ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf (I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val),
              List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
          have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt =
              I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val := List.getElem_idxOf _
          have htl : (I_b.G.tail k).val = 2 * (Gin.tail j).val + 1 := by
            change act.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat, Gin, dcIntraGraph]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_neg (by omega)]
            rw [show I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val - I.d.n = ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val by omega]
            rw [List.getD_eq_getElem _ _ (by simp [((dcIntraOrigArcs I topo)[j.val]'j.isLt).isLt]), List.getElem_ofFn]
          have hhd : (I_b.G.head k).val = 2 * (Gin.head j).val := by
            change act.2.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat, Gin, dcIntraGraph]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_neg (by omega)]
            rw [show I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val - I.d.n = ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val by omega]
            rw [List.getD_eq_getElem _ _ (by simp [((dcIntraOrigArcs I topo)[j.val]'j.isLt).isLt]), List.getElem_ofFn]
          have hne_t : I_b.G.tail k ≠ ⟨2 * v.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hiff_h : I_b.G.head k = ⟨2 * v.val, by omega⟩ ↔ Gin.head j = v := by
            constructor
            · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
            · intro h; rw [← h]; exact Fin.ext hhd
          rw [if_neg hne_t, sub_zero]
          by_cases hh : Gin.head j = v
          · rw [if_pos (hiff_h.mpr hh), if_pos hh]; rfl
          · rw [if_neg (mt hiff_h.mp hh), if_neg hh])
      have hbal'' : (∑ w : Fin I.d.n, if w = v then -zV v else 0) +
          (∑ j : Fin origArcs.length, if Gin.head j = v then zE j else 0) = 0 :=
        hsum.symm.trans hbal
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hbal''
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inArcs
      rw [Finset.sum_filter]; linarith only [hbal'']
    · -- `Gin.outFlow zE v = zV v`: flow conservation at vertex `2 * v + 1` in `I_b`.
      intro v
      have hbal := hfeas.2 ⟨2 * v.val + 1, by change 2 * v.val + 1 < 2 * I.d.n; omega⟩
      have hdem0 : I_b.demand ⟨2 * v.val + 1, by change 2 * v.val + 1 < 2 * I.d.n; omega⟩ = 0 := by
        change ((0 : ℤ) : ℝ) / (d.U : ℝ) = 0; simp
      rw [hdem0] at hbal
      unfold BlockFlow.Digraph.inflow at hbal
      have hsum := hsum_active
        (fun w => if w = v then zV v else 0)
        (fun j => if Gin.tail j = v then -zE j else 0)
        (fun k => (if I_b.G.head k = ⟨2 * v.val + 1, by omega⟩ then y.flow (m := arcs.length) k else 0) -
          (if I_b.G.tail k = ⟨2 * v.val + 1, by omega⟩ then y.flow (m := arcs.length) k else 0))
        (fun w hnot => by
          split_ifs with hw
          · subst hw; simp [zV, toGateV, dcToGateV, hnot]
          · rfl)
        (fun w hm => by
          set k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length :=
            ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf w.val, List.idxOf_lt_length_iff.mpr hm⟩
          have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt = w.val := List.getElem_idxOf _
          have htl : (I_b.G.tail k).val = 2 * w.val := by
            change act.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_pos w.isLt]
          have hhd : (I_b.G.head k).val = 2 * w.val + 1 := by
            change act.2.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_pos w.isLt]
          have hne_t : I_b.G.tail k ≠ ⟨2 * v.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hiff_h : I_b.G.head k = ⟨2 * v.val + 1, by omega⟩ ↔ w = v := by
            constructor
            · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
            · intro h; subst h; exact Fin.ext hhd
          rw [if_neg hne_t, sub_zero]
          by_cases hw : w = v
          · rw [if_pos (hiff_h.mpr hw), if_pos hw]; subst hw; simp [zV, toGateV, dcToGateV, hm, k]
          · rw [if_neg (mt hiff_h.mp hw), if_neg hw])
        (fun j => by
          set k : Fin (dcActArcs I.d.n I.d.m topo.2.2).length :=
            ⟨(dcActArcs I.d.n I.d.m topo.2.2).idxOf (I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val),
              List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
          have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt =
              I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val := List.getElem_idxOf _
          have htl : (I_b.G.tail k).val = 2 * (Gin.tail j).val + 1 := by
            change act.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat, Gin, dcIntraGraph]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_neg (by omega)]
            rw [show I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val - I.d.n = ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val by omega]
            rw [List.getD_eq_getElem _ _ (by simp [((dcIntraOrigArcs I topo)[j.val]'j.isLt).isLt]), List.getElem_ofFn]
          have hhd : (I_b.G.head k).val = 2 * (Gin.head j).val := by
            change act.2.2.1.getD k.val 0 = _
            dsimp only [act, dcBuildActive, DualCertData.toFlat, Gin, dcIntraGraph]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ _ k.isLt, hg, if_neg (by omega)]
            rw [show I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val - I.d.n = ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val by omega]
            rw [List.getD_eq_getElem _ _ (by simp [((dcIntraOrigArcs I topo)[j.val]'j.isLt).isLt]), List.getElem_ofFn]
          have hne_h : I_b.G.head k ≠ ⟨2 * v.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hiff_t : I_b.G.tail k = ⟨2 * v.val + 1, by omega⟩ ↔ Gin.tail j = v := by
            constructor
            · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
            · intro h; rw [← h]; exact Fin.ext htl
          rw [if_neg hne_h]
          by_cases ht' : Gin.tail j = v
          · rw [if_pos (hiff_t.mpr ht'), if_pos ht']; simp [zE, toGateE, dcToGateE, k]
          · rw [if_neg (mt hiff_t.mp ht'), if_neg ht']; ring)
      have hbal'' : (∑ w : Fin I.d.n, if w = v then zV v else 0) +
          (∑ j : Fin origArcs.length, if Gin.tail j = v then -zE j else 0) = 0 :=
        hsum.symm.trans hbal
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hbal''
      have hneg : ∑ j : Fin origArcs.length, (if Gin.tail j = v then -zE j else 0) =
          -(∑ j : Fin origArcs.length, if Gin.tail j = v then zE j else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hneg] at hbal''
      unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outFlow
        Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outArcs
      rw [Finset.sum_filter]; linarith only [hbal'']
  -- Step 4: `Certificate.dual I_b y.price = gateRecipDual Gin cin ellIn pIn pOut I.deltaReal`.
  have hdual_eq : Certificate.dual I_b (y.price (n := 2 * I.d.n)) =
      gateRecipDual Gin cin ellIn pIn pOut I.deltaReal := by
    unfold Certificate.dual gateRecipDual recipDual
    congr 1; ext val; constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨Sum.elim (toGateV g) (toGateE g), ?_, ?_⟩
      · rintro (v | j)
        · dsimp only [gateCap, Sum.elim_inl, toGateV, dcToGateV]; split_ifs with hm
          · set k : Fin arcs.length := ⟨arcs.idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩
            have h1 := hg k
            rw [hupper_eq k, dcBuildActive_aCap_real I hI topo hcirc k] at h1
            have hg_k : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt = v.val := List.getElem_idxOf _
            have hlow : I_b.lower k = 0 := by change ((0 : ℤ) : ℝ) / (d.U : ℝ) = 0; simp
            rw [hlow] at h1
            simp only [hg_k, dif_pos v.isLt] at h1
            exact h1
          · exact ⟨le_rfl, cGateV_nonneg Gin cin v⟩
        · dsimp only [gateCap, Sum.elim_inr, toGateE, dcToGateE]
          set k : Fin arcs.length :=
            ⟨arcs.idxOf (I.d.n + (origArcs[j.val]'j.isLt).val),
              List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
          have h1 := hg k
          rw [hupper_eq k, dcBuildActive_aCap_real I hI topo hcirc k] at h1
          have hg_k : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt =
              I.d.n + (origArcs[j.val]'j.isLt).val := List.getElem_idxOf _
          have hnot : ¬ (I.d.n + (origArcs[j.val]'j.isLt).val) < I.d.n := by omega
          have hlow : I_b.lower k = 0 := by change ((0 : ℤ) : ℝ) / (d.U : ℝ) = 0; simp
          rw [hlow] at h1; simp only [hg_k, dif_neg hnot] at h1
          have hfin : (⟨I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n, by
              have := (origArcs[j.val]'j.isLt).isLt; omega⟩ : Fin I.d.m) = origArcs[j.val]'j.isLt :=
            Fin.ext (by dsimp only; omega)
          have hidx : (⟨(dcIntraOrigArcs I topo).idxOf ⟨I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n, by
              have := (origArcs[j.val]'j.isLt).isLt; omega⟩,
              List.idxOf_lt_length_iff.mpr (by rw [hfin]; exact List.getElem_mem j.isLt)⟩ :
              Fin (dcIntraOrigArcs I topo).length) = j := by
            apply Fin.ext; simp only [hfin]; exact List.Nodup.idxOf_getElem hndO j.val j.isLt
          rw [hidx] at h1
          exact h1
      · dsimp only
        rw [hobj_eq g, hprice_eq g]
        unfold recipDualObj
        congr 2
        rw [Fintype.sum_sum_type]
        simp [gateLen]
        rfl
    · rintro ⟨h, hh_box, rfl⟩
      let g : Fin arcs.length → ℝ := fun k =>
        let a := arcs[k.val]'k.isLt
        if hlt : a < I.d.n then h (Sum.inl ⟨a, hlt⟩)
        else
          have ha_lt : a < I.d.n + I.d.m := ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt)).1
          have hi : topo.2.2.getD a 0 = 1 := ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt)).2
          have hmE : (⟨a - I.d.n, by omega⟩ : Fin I.d.m) ∈ origArcs := by
            simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            rwa [show I.d.n + (a - I.d.n) = a by omega]
          h (Sum.inr ⟨origArcs.idxOf ⟨a - I.d.n, by omega⟩, List.idxOf_lt_length_iff.mpr hmE⟩)
      have hg_V : ∀ v : Fin I.d.n, v.val ∈ arcs → toGateV g v = h (Sum.inl v) := by
        intro v hm
        have hg_k : (dcActArcs I.d.n I.d.m topo.2.2)[(dcActArcs I.d.n I.d.m topo.2.2).idxOf v.val]'(
            List.idxOf_lt_length_iff.mpr hm) = v.val := List.getElem_idxOf _
        simp only [toGateV, dcToGateV, dif_pos hm, g, arcs, hg_k, dif_pos v.isLt]
      have hg_E : ∀ j : Fin origArcs.length, toGateE g j = h (Sum.inr j) := by
        intro j
        have hg_k : (dcActArcs I.d.n I.d.m topo.2.2)[(dcActArcs I.d.n I.d.m topo.2.2).idxOf
            (I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val)]'(
            List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)) =
            I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val := List.getElem_idxOf _
        have hnot : ¬ (I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val) < I.d.n := by omega
        simp only [toGateE, dcToGateE, g, arcs, hg_k, dif_neg hnot]
        congr 2; apply Fin.ext
        have hfin : (⟨I.d.n + ((dcIntraOrigArcs I topo)[j.val]'j.isLt).val - I.d.n, by
            have := ((dcIntraOrigArcs I topo)[j.val]'j.isLt).isLt; omega⟩ : Fin I.d.m) =
            origArcs[j.val]'j.isLt := Fin.ext (by dsimp only [origArcs]; omega)
        simp only [hfin]; exact List.Nodup.idxOf_getElem hndO j.val j.isLt
      refine ⟨g, ?_, ?_⟩
      · intro k
        have hlow : I_b.lower k = 0 := by change ((0 : ℤ) : ℝ) / (d.U : ℝ) = 0; simp
        rw [hlow, hupper_eq k, dcBuildActive_aCap_real I hI topo hcirc k]
        dsimp only [g]; split_ifs with hlt
        · exact hh_box (Sum.inl ⟨arcs[k.val]'k.isLt, hlt⟩)
        · exact hh_box (Sum.inr _)
      · dsimp only
        rw [hobj_eq g, hprice_eq g]
        unfold recipDualObj
        congr 1
        · congr 2; rw [Fintype.sum_sum_type]; simp only [gateLen, Sum.elim_inl, zero_mul,
            Finset.sum_const_zero, zero_add, Sum.elim_inr]
          exact Finset.sum_congr rfl fun j _ => by rw [hg_E j]
        · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hm : v.val ∈ arcs
            · simp [hg_V v hm]
            · have h0 : topo.2.2.getD v.val 0 ≠ 1 := fun h1 =>
                hm ((dcActArcs_mem_iff _ _ _ _).mpr ⟨by omega, h1⟩)
              simp only [gateDp, Sum.elim_inl, pIn, pOut, dcPIn, dcPOut, if_neg h0, sub_self,
                zero_mul]
          · exact Finset.sum_congr rfl fun j _ => by simp [hg_E j]
  -- Step 5: Absorb `1 / Uc` into `(5 / 4) * gateRecipDual`.
  set u : ℝ := ∑ j : Fin origArcs.length, zE j * ellIn j
  have hu_nn : 0 ≤ u := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hz_gate.zE_nonneg j) (DualCertData.Valid.ellReal_nonneg I hI _)
  have hu_eq : ∑ j : Fin origArcs.length, ellIn j * zE j = u :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hu_le_circ : u ≤ circCost Gin cin ellIn :=
    le_csSup (circCost_set_bddAbove Gin cin ellIn) ⟨zE, hz_gate.toIsCirculation, rfl⟩
  have h10_le_Uc : 10 * (u + I.deltaReal) ≤ (d.U : ℝ) := by
    have hu_bound : u ≤ (I.d.m : ℝ) * (dcCBarInNum I.toFlat topo.2.2 : ℝ) *
        (dcEllMax (List.ofFn I.ellNum) I.d.m : ℝ) := by
      have hm_le : (origArcs.length : ℝ) ≤ (I.d.m : ℝ) := by
        exact_mod_cast (List.length_filter_le _ _).trans (by simp)
      have hcb_le : cBar Gin cin ≤ (dcCBarInNum I.toFlat topo.2.2 : ℝ) := by
        have h1 := dcCBarInNum_eq I hI topo
        have hU1 : (1 : ℝ) ≤ (I.d.U : ℝ) := by exact_mod_cast hI.d_valid.U_pos
        nlinarith [cBar_nonneg Gin cin]
      have hlm_eq : dcEllMax (List.ofFn I.ellNum) I.d.m = I.ellMax := dcEllMax_eq I
      calc u ≤ ∑ _j : Fin origArcs.length,
              (dcCBarInNum I.toFlat topo.2.2 : ℝ) * (I.ellMax : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hz1 : zE j ≤ (dcCBarInNum I.toFlat topo.2.2 : ℝ) :=
              (hz_gate.zE_le_cBar j).trans hcb_le
            have hl1 : ellIn j ≤ (I.ellMax : ℝ) := by
              dsimp only [ellIn, dcIntraEll, DualCertData.ellReal]
              have h1 : (I.ellNum (origArcs[j.val]'j.isLt) : ℝ) ≤ (I.ellMax : ℝ) := by
                exact_mod_cast I.ellNum_le_ellMax _
              exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hI.D_ell_pos)).trans h1
            exact mul_le_mul hz1 hl1 (DualCertData.Valid.ellReal_nonneg I hI _) (Nat.cast_nonneg _)
        _ = (origArcs.length : ℝ) * ((dcCBarInNum I.toFlat topo.2.2 : ℝ) * (I.ellMax : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (I.d.m : ℝ) * ((dcCBarInNum I.toFlat topo.2.2 : ℝ) * (I.ellMax : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = (I.d.m : ℝ) * (dcCBarInNum I.toFlat topo.2.2 : ℝ) *
              (dcEllMax (List.ofFn I.ellNum) I.d.m : ℝ) := by rw [hlm_eq]; ring
    have hd_bound : I.deltaReal ≤ (I.deltaNum : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hI.deltaDen_pos)
    have hmult_big : 10 * (I.d.m * dcCBarInNum I.toFlat topo.2.2 *
        dcEllMax (List.ofFn I.ellNum) I.d.m + I.deltaNum) + 1 ≤ act.1.2.2.2.1 := by
      dsimp only [act, dcBuildActive, dcMult]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hmult_le_dU : act.1.2.2.2.1 ≤ d.U := by
      have h1 : 1 ≤ 8 * I.d.U * I.D_ell * I.deltaDen := by
        have := Nat.mul_pos hI.d_valid.U_pos hI.D_ell_pos; nlinarith [hI.deltaDen_pos]
      change act.1.2.2.2.1 ≤ 8 * I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1
      calc act.1.2.2.2.1 = 1 * act.1.2.2.2.1 := (one_mul _).symm
        _ ≤ (8 * I.d.U * I.D_ell * I.deltaDen) * act.1.2.2.2.1 := Nat.mul_le_mul_right _ h1
    have hnat : ((10 * (I.d.m * dcCBarInNum I.toFlat topo.2.2 *
        dcEllMax (List.ofFn I.ellNum) I.d.m + I.deltaNum) + 1 : ℕ) : ℝ) ≤ (d.U : ℝ) := by
      exact_mod_cast hmult_big.trans hmult_le_dU
    push_cast at hnat; linarith
  have heps_eq : d.ε = (1 / 8 : ℝ) := by
    unfold NetData.ε
    change ((I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1 : ℕ) : ℝ) / (d.U : ℝ) = 1 / 8
    have hdU : (d.U : ℝ) = 8 * ((I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1 : ℕ) : ℝ) := by
      change (dcU I.d.U I.D_ell I.deltaDen act.1.2.2.2.1 : ℝ) = _
      unfold dcU; push_cast; ring
    have hne : ((I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1 : ℕ) : ℝ) ≠ 0 := by
      have := hI.d_valid.U_pos; have := hI.D_ell_pos; have := hI.deltaDen_pos; positivity
    rw [hdU]; field_simp [hne]
  have hdelta_le : d.δ ≤ (1 / 10 : ℝ) / (u + I.deltaReal) := by
    unfold NetData.δ
    change ((1 : ℕ) : ℝ) / (d.U : ℝ) ≤ (1 / 10 : ℝ) / (u + I.deltaReal)
    rw [Nat.cast_one]
    have hpos_ud : 0 < u + I.deltaReal := by linarith [hI.deltaReal_pos]
    rw [div_le_div_iff₀ hUc_rpos hpos_ud]; linarith
  have hrecip_approx : 1 / (u + I.deltaReal) ≤
      (1 + 2 * (1 / 8 : ℝ)) * gateRecipDual Gin cin ellIn pIn pOut I.deltaReal := by
    have hobj_y : I_b.objective (y.flow (m := arcs.length)) = 1 / (u + I.deltaReal) := by
      rw [hobj_eq (y.flow (m := arcs.length))]
      exact congrArg (fun t => 1 / (t + I.deltaReal)) hu_eq
    have hle' : I_b.objective (y.flow (m := arcs.length)) ≤
        (1 + d.ε) * Certificate.dual I_b (y.price (n := 2 * I.d.n)) + d.δ := hobj_le
    rw [hobj_y, hdual_eq, heps_eq] at hle'
    have h10 : (1 / 10 : ℝ) / (u + I.deltaReal) = (1 / 10 : ℝ) * (1 / (u + I.deltaReal)) := by
      ring
    linarith only [hle', hdelta_le, h10]
  exact ⟨hz_gate, hrecip_approx⟩

/-- End-to-end correctness of `dcPostprocess`: any `AcceptsDual` output of `circSolverRegion`
on `dcCircInput` decodes to a certified `DualCertData.Accepts` potential `φ`. -/
theorem dcPostprocess_accepts (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1)
    {y : Output} (hacc : AcceptsDual ((dcCircInput I hI ht hh hpos).1.problem
      (dcCircInput I hI ht hh hpos).2.toShape)
      (dcCircInput I hI ht hh hpos).1.ε (dcCircInput I hI ht hh hpos).1.δ y) :
    I.Accepts hI (dcPostprocess I.toFlat topo (dcBuildActive I.toFlat topo.2.2 hcirc) y) := by
  classical
  let act := dcBuildActive I.toFlat topo.2.2 hcirc
  let cIn := dcCircInput I hI ht hh hpos
  let d := cIn.1
  let I_b := d.problem cIn.2.toShape
  let arcs := dcActArcs I.d.n I.d.m topo.2.2
  let G := I.d.toDigraph
  let c := I.d.toCapacities hI.d_valid
  let Gin := dcIntraGraph I topo
  let cin := dcIntraCaps I hI topo
  let ellIn := dcIntraEll I topo
  let origArcs := dcIntraOrigArcs I topo
  have hIbn : I_b.n = 2 * I.d.n := rfl
  have hndO : origArcs.Nodup := (List.nodup_finRange I.d.m).filter _
  have hDy_pos : 0 < y.2.1 := hacc.1
  have hDy_rpos : (0 : ℝ) < (y.2.1 : ℝ) := by exact_mod_cast hDy_pos
  have hU_rpos : (0 : ℝ) < (I.d.U : ℝ) := hI.d_valid.U_pos_real
  have hDell_rpos : (0 : ℝ) < (I.D_ell : ℝ) := by exact_mod_cast hI.D_ell_pos
  have horig_mem_arcs := dcOrig_mem_arcs I topo
  have hsum_active := dcSum_active I hI topo hpos
  have hdp_active := dcDp_active I hI ht hh hpos y
  let pIn := dcPIn I topo y
  let pOut := dcPOut I topo y
  let zV := dcToGateV I topo (y.flow (m := arcs.length))
  let zE := dcToGateE I topo (y.flow (m := arcs.length))
  obtain ⟨hz_gate, hrecip_approx⟩ := dcPostprocess_recip_approx I hI ht hh hpos hacc
  set u : ℝ := ∑ j : Fin origArcs.length, zE j * ellIn j
  have hu_nn : 0 ≤ u := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hz_gate.zE_nonneg j) (DualCertData.Valid.ellReal_nonneg I hI _)
  have hu_le_circ : u ≤ circCost Gin cin ellIn :=
    le_csSup (circCost_set_bddAbove Gin cin ellIn) ⟨zE, hz_gate.toIsCirculation, rfl⟩
  -- Step 6: `breakpointMin_spec_scaled` minimizes `gateK Gin cin ellIn pIn pOut`.
  set dpPos := (List.range arcs.length).map fun k =>
    (y.2.2.2.getD (act.2.1.getD k 0) (0, 0)).1 + (y.2.2.2.getD (act.2.2.1.getD k 0) (0, 0)).2
  set dpNeg := (List.range arcs.length).map fun k =>
    (y.2.2.2.getD (act.2.1.getD k 0) (0, 0)).2 + (y.2.2.2.getD (act.2.2.1.getD k 0) (0, 0)).1
  set dMax := (List.range arcs.length).foldl (fun acc k => max acc (dpPos.getD k 0 - dpNeg.getD k 0)) 0
  set bpIn : BreakpointInput :=
    ((arcs.length, max 1 act.1.2.2.1, max 1 dMax), (act.2.2.2.1, act.2.2.2.2.1, dpPos, dpNeg))
  have hdMax_ge : ∀ k : Fin arcs.length, dpPos.getD k.val 0 - dpNeg.getD k.val 0 ≤ dMax := by
    have hfold : ∀ m0 : ℕ, m0 ≤ arcs.length →
        ∀ k < m0, dpPos.getD k 0 - dpNeg.getD k 0 ≤
          (List.range m0).foldl (fun acc i => max acc (dpPos.getD i 0 - dpNeg.getD i 0)) 0 := by
      intro m0 hm0
      induction m0 with
      | zero => intro k hk; omega
      | succ m0 ih =>
        intro k hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (ih (by omega) k hlt).trans (le_max_left _ _)
        · exact le_max_right _ _
    exact fun k => hfold arcs.length le_rfl k.val k.isLt
  have hbp := breakpointMin_spec_scaled bpIn (le_max_left 1 dMax)
    (fun k => by
      have hm := ((dcActArcs_mem_iff _ _ _ _).mp (List.getElem_mem k.isLt)).1
      dsimp only [bpIn, act, dcBuildActive, DualCertData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ k.isLt]
      split_ifs with hlt
      · exact Nat.zero_le _
      · have he : arcs[k.val]'k.isLt - I.d.n < I.d.m := by omega
        rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_ofFn, dcEllMax_eq I]
        exact (I.ellNum_le_ellMax ⟨_, he⟩).trans (le_max_right 1 _))
    (fun k _ => (hdMax_ge k).trans (le_max_right 1 dMax))
    hU_rpos hDell_rpos hDy_rpos
  obtain ⟨htauDen_pos, _, _, hτ_nn, hτ_min⟩ := hbp
  set tau := breakpointMin bpIn
  set τstar : ℝ := ((tau.1 : ℝ) / (tau.2 : ℝ)) * ((y.2.1 : ℝ) / (I.D_ell : ℝ))
  have hgateK_eq : ∀ t : ℝ,
      piecewiseK (fun k : Fin arcs.length => (bpIn.2.1.getD k.val 0 : ℝ) / (I.d.U : ℝ))
        (fun k : Fin arcs.length => (bpIn.2.2.1.getD k.val 0 : ℝ) / (I.D_ell : ℝ))
        (fun k : Fin arcs.length =>
          ((bpIn.2.2.2.1.getD k.val 0 : ℝ) - (bpIn.2.2.2.2.getD k.val 0 : ℝ)) / (y.2.1 : ℝ)) t =
      gateK Gin cin ellIn pIn pOut t := by
    intro t
    rw [← piecewiseK_gate_eq]
    unfold piecewiseK
    rw [Fintype.sum_sum_type]
    have hdp_k : ∀ k : Fin arcs.length,
        ((bpIn.2.2.2.1.getD k.val 0 : ℝ) - (bpIn.2.2.2.2.getD k.val 0 : ℝ)) / (y.2.1 : ℝ) =
          y.price (n := 2 * I.d.n) (I_b.G.tail k) - y.price (n := 2 * I.d.n) (I_b.G.head k) := by
      intro k
      dsimp only [bpIn]
      rw [List.getD_eq_getElem dpPos 0
            (by simp only [dpPos, List.length_map, List.length_range]; exact k.isLt),
        List.getD_eq_getElem dpNeg 0
            (by simp only [dpNeg, List.length_map, List.length_range]; exact k.isLt)]
      dsimp only [dpPos, dpNeg]
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
      unfold Output.price readNumber
      change ((((y.2.2.2.getD (I_b.G.tail k).val (0, 0)).1 +
          (y.2.2.2.getD (I_b.G.head k).val (0, 0)).2 : ℕ) : ℝ) -
          (((y.2.2.2.getD (I_b.G.tail k).val (0, 0)).2 +
            (y.2.2.2.getD (I_b.G.head k).val (0, 0)).1 : ℕ) : ℝ)) / (y.2.1 : ℝ) = _
      push_cast; ring
    refine hsum_active _ _ _ ?_ ?_ ?_
    · intro v hnot
      have h0 : topo.2.2.getD v.val 0 ≠ 1 := fun h1 =>
        hnot ((dcActArcs_mem_iff _ _ _ _).mpr ⟨by omega, h1⟩)
      simp only [gateLen, gateDp, Sum.elim_inl, pIn, pOut, dcPIn, dcPOut, if_neg h0, sub_self,
        mul_zero, sub_zero, max_self, mul_zero]
    · intro v hm
      set k : Fin arcs.length := ⟨arcs.idxOf v.val, List.idxOf_lt_length_iff.mpr hm⟩
      have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt = v.val := List.getElem_idxOf _
      have hcap := dcBuildActive_aCap_real I hI topo hcirc k
      simp only [hg, dif_pos v.isLt] at hcap
      have hlen : (bpIn.2.2.1.getD k.val 0 : ℝ) / (I.D_ell : ℝ) = 0 := by
        dsimp only [bpIn, act, dcBuildActive, DualCertData.toFlat]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ k.isLt, hg, if_pos v.isLt]; simp
      have hdp := hdp_active k
      simp only [arcs, hg, dif_pos v.isLt] at hdp
      dsimp only [bpIn]
      rw [hcap, hlen, hdp_k k, hdp]; simp [gateCap, gateLen, gateDp]; rfl
    · intro j
      set k : Fin arcs.length :=
        ⟨arcs.idxOf (I.d.n + (origArcs[j.val]'j.isLt).val),
          List.idxOf_lt_length_iff.mpr (horig_mem_arcs j)⟩
      have hg : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'k.isLt =
          I.d.n + (origArcs[j.val]'j.isLt).val := List.getElem_idxOf _
      have hnot : ¬ (I.d.n + (origArcs[j.val]'j.isLt).val) < I.d.n := by omega
      have hcap := dcBuildActive_aCap_real I hI topo hcirc k
      simp only [hg, dif_neg hnot] at hcap
      have hfin : (⟨I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n, by
          have := (origArcs[j.val]'j.isLt).isLt; omega⟩ : Fin I.d.m) = origArcs[j.val]'j.isLt :=
        Fin.ext (by dsimp only; omega)
      have hidx : (⟨origArcs.idxOf ⟨I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n, by
          have := (origArcs[j.val]'j.isLt).isLt; omega⟩,
          List.idxOf_lt_length_iff.mpr (by rw [hfin]; exact List.getElem_mem j.isLt)⟩ :
          Fin origArcs.length) = j := by
        apply Fin.ext; simp only [hfin]; exact List.Nodup.idxOf_getElem hndO j.val j.isLt
      rw [hidx] at hcap
      have hlen : (bpIn.2.2.1.getD k.val 0 : ℝ) / (I.D_ell : ℝ) = ellIn j := by
        dsimp only [bpIn, act, dcBuildActive, DualCertData.toFlat, ellIn, dcIntraEll,
          DualCertData.ellReal]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact k.isLt), List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ k.isLt, hg, if_neg hnot]
        rw [show I.d.n + (origArcs[j.val]'j.isLt).val - I.d.n = (origArcs[j.val]'j.isLt).val by omega]
        rw [List.getD_eq_getElem _ _ (by simp [(origArcs[j.val]'j.isLt).isLt]), List.getElem_ofFn]
      have hdp := hdp_active k
      simp only [arcs, hg, dif_neg hnot] at hdp
      dsimp only [bpIn]
      rw [hcap, hlen, hdp_k k, hdp]
      simp only [gateCap, gateLen, gateDp, Sum.elim_inr, Gin, dcIntraGraph, hfin]; rfl
  obtain ⟨τ0, hτ0, hgap0⟩ := piecewiseK_le_of_recipDual
    (cap := gateCap Gin cin) (len := gateLen ellIn) (dp := gateDp Gin pIn pOut)
    (fun a => by
      rcases a with v | j
      · exact cGateV_nonneg Gin cin v
      · exact cGateE_nonneg Gin cin j)
    (fun a => by
      rcases a with v | j
      · exact le_rfl
      · exact DualCertData.Valid.ellReal_nonneg I hI _)
    hI.deltaReal_pos hu_nn (by norm_num : (0 : ℝ) ≤ 1 / 8) hrecip_approx
  rw [piecewiseK_gate_eq] at hgap0
  have hgap_star : gateK Gin cin ellIn pIn pOut τstar - u ≤ (1 / 4 : ℝ) * (u + I.deltaReal) := by
    have hmin_gate : gateK Gin cin ellIn pIn pOut τstar ≤ gateK Gin cin ellIn pIn pOut τ0 := by
      rw [← hgateK_eq τstar, ← hgateK_eq τ0]; exact hτ_min τ0 hτ0
    linarith
  -- Step 7: Infinite-capacity zeroing on `Gin` with exact `φ₀ v = τstar * pOut v`.
  have hm_in_pos : 0 < origArcs.length := by
    obtain ⟨e0, he0, _⟩ := (dcHasPosIntra_eq_one_iff I topo).mp hpos
    have hm : e0 ∈ origArcs := by
      simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact he0
    exact List.length_pos_of_mem hm
  obtain ⟨yV, yE_in, hcert_in, hobj_in⟩ := zero_inf_dualCert_phi Gin cin hm_in_pos hz_gate pIn pOut
    (by linarith [hI.deltaReal_pos] : (0 : ℝ) ≤ (1 / 4 : ℝ) * (u + I.deltaReal)) hgap_star
  -- Step 8: Extend `yE_in` by `0` outside `origArcs` and apply `topological_shift_dualCert`.
  let yE : Fin I.d.m → ℝ := fun e =>
    if hm : e ∈ origArcs then yE_in ⟨origArcs.idxOf e, List.idxOf_lt_length_iff.mpr hm⟩ else 0
  let comp : Fin I.d.n → ℕ := fun v => topo.2.1.getD (2 * v.val) 0
  have hshift := topological_shift_dualCert G c (ℓ := I.ellReal) (yV := yV) (yE := yE)
    (φ₀ := fun v => τstar * pOut v) comp topo.1 (gateTopo_le G ht)
    hcert_in.yV_nonneg
    (fun e => by dsimp only [yE]; split_ifs <;> first | exact hcert_in.yE_nonneg _ | exact le_rfl)
    hcert_in.yV_zero_of_inf
    (fun e he => by
      dsimp only [yE]; split_ifs with hm
      · apply hcert_in.yE_zero_of_inf
        change c.cE (origArcs[origArcs.idxOf e]'(List.idxOf_lt_length_iff.mpr hm)) = none
        rwa [List.getElem_idxOf]
      · rfl)
    (fun e heq => by
      have hi : topo.2.2.getD (I.d.n + e.val) 0 = 1 := (gateTopo_intra_iff G ht e).mpr heq
      have hm : e ∈ origArcs := by
        simp only [origArcs, dcIntraOrigArcs, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact hi
      set j : Fin origArcs.length := ⟨origArcs.idxOf e, List.idxOf_lt_length_iff.mpr hm⟩
      have hcov := hcert_in.cover j
      have hj_get : (dcIntraOrigArcs I topo)[j.val]'j.isLt = e := List.getElem_idxOf _
      simp only [yE, dif_pos hm, ellIn, dcIntraEll, Gin, dcIntraGraph, hj_get] at hcov ⊢
      exact hcov)
  -- Step 9: Match `out.phi` with the exact shifted potential!
  set out := dcPostprocess I.toFlat topo act y
  have htauDen_rpos : (0 : ℝ) < (tau.2 : ℝ) := by exact_mod_cast htauDen_pos
  have hDphi_pos : 1 ≤ out.1.2 := by
    change 1 ≤ tau.2 * I.D_ell; exact Nat.mul_pos htauDen_pos hI.D_ell_pos
  have hphi0_eq : ∀ v : Fin I.d.n,
      let phi0Pos := (List.range I.d.n).map fun u =>
        if topo.2.2.getD u 0 = 1 then tau.1 * (y.2.2.2.getD (2 * u + 1) (0, 0)).1 else 0
      let phi0Neg := (List.range I.d.n).map fun u =>
        if topo.2.2.getD u 0 = 1 then tau.1 * (y.2.2.2.getD (2 * u + 1) (0, 0)).2 else 0
      ((phi0Pos.getD v.val 0 : ℝ) - (phi0Neg.getD v.val 0 : ℝ)) / ((tau.2 * I.D_ell : ℕ) : ℝ) =
        τstar * pOut v := by
    intro v phi0Pos phi0Neg
    rw [List.getD_eq_getElem phi0Pos 0 (by simp [phi0Pos, v.isLt]),
      List.getD_eq_getElem phi0Neg 0 (by simp [phi0Neg, v.isLt])]
    dsimp only [phi0Pos, phi0Neg]
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
    dsimp only [pOut, dcPOut, τstar, Output.price, readNumber]
    split_ifs with hv
    · push_cast; field_simp [ne_of_gt htauDen_rpos, ne_of_gt hDell_rpos, ne_of_gt hDy_rpos]
    · simp
  have hkTop_eq :
      let phi0Pos := (List.range I.d.n).map fun u =>
        if topo.2.2.getD u 0 = 1 then tau.1 * (y.2.2.2.getD (2 * u + 1) (0, 0)).1 else 0
      let phi0Neg := (List.range I.d.n).map fun u =>
        if topo.2.2.getD u 0 = 1 then tau.1 * (y.2.2.2.getD (2 * u + 1) (0, 0)).2 else 0
      let kTop := (List.range I.d.m).foldl (fun acc e =>
        let u := (List.ofFn fun e' => (I.d.tail e').val).getD e 0
        let v := (List.ofFn fun e' => (I.d.head e').val).getD e 0
        let lhs := (List.ofFn I.ellNum).getD e 0 * tau.2 + phi0Pos.getD v 0 + phi0Neg.getD u 0
        let rhs := phi0Neg.getD v 0 + phi0Pos.getD u 0
        acc + (lhs - rhs)) 0
      (kTop : ℝ) / ((tau.2 * I.D_ell : ℕ) : ℝ) =
        ∑ e : Fin I.d.m, max (I.ellReal e + τstar * pOut (G.head e) - τstar * pOut (G.tail e)) 0 := by
    intro phi0Pos phi0Neg kTop
    have hfold : ∀ k : ℕ, k ≤ I.d.m →
        ((List.range k).foldl (fun acc e =>
          let u := (List.ofFn fun e' => (I.d.tail e').val).getD e 0
          let v := (List.ofFn fun e' => (I.d.head e').val).getD e 0
          let lhs := (List.ofFn I.ellNum).getD e 0 * tau.2 + phi0Pos.getD v 0 + phi0Neg.getD u 0
          let rhs := phi0Neg.getD v 0 + phi0Pos.getD u 0
          acc + (lhs - rhs)) 0 : ℕ) =
        ∑ e ∈ (Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k),
          ((I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 + phi0Neg.getD (G.tail e).val 0) -
           (phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
        have hf : (Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k + 1) =
            insert ⟨k, by omega⟩ ((Finset.univ : Finset (Fin I.d.m)).filter (fun e => e.val < k)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hf, Finset.sum_insert (by simp), Nat.add_comm]; rfl
    have hsum_nat : kTop = ∑ e : Fin I.d.m,
        ((I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 + phi0Neg.getD (G.tail e).val 0) -
         (phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0)) := by
      simpa [kTop] using hfold I.d.m le_rfl
    rw [hsum_nat, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hD_pos : (0 : ℝ) < ((tau.2 * I.D_ell : ℕ) : ℝ) := by positivity
    have hnum_eq :
        (I.ellReal e + τstar * pOut (G.head e) - τstar * pOut (G.tail e)) =
          (((I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 + phi0Neg.getD (G.tail e).val 0 : ℕ) : ℝ) -
           ((phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0 : ℕ) : ℝ)) /
            ((tau.2 * I.D_ell : ℕ) : ℝ) := by
      rw [← hphi0_eq (G.head e), ← hphi0_eq (G.tail e)]
      unfold DualCertData.ellReal
      push_cast; field_simp [ne_of_gt htauDen_rpos, ne_of_gt hDell_rpos]; ring
    rw [hnum_eq]
    by_cases hge : phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0 ≤
        I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 + phi0Neg.getD (G.tail e).val 0
    · rw [Nat.cast_sub hge]
      have hnn : (0 : ℝ) ≤ (((I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 +
          phi0Neg.getD (G.tail e).val 0 : ℕ) : ℝ) -
          ((phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0 : ℕ) : ℝ)) /
          ((tau.2 * I.D_ell : ℕ) : ℝ) := by
        have hle_r : ((phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0 : ℕ) : ℝ) ≤
            ((I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 +
              phi0Neg.getD (G.tail e).val 0 : ℕ) : ℝ) := by exact_mod_cast hge
        exact div_nonneg (by linarith) (le_of_lt hD_pos)
      rw [max_eq_left hnn]
    · have h0 : (I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 + phi0Neg.getD (G.tail e).val 0) -
          (phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0) = 0 := by omega
      rw [h0, Nat.cast_zero, zero_div]
      have hnp : (((I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 +
          phi0Neg.getD (G.tail e).val 0 : ℕ) : ℝ) -
          ((phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0 : ℕ) : ℝ)) /
          ((tau.2 * I.D_ell : ℕ) : ℝ) ≤ 0 := by
        have hlt_r : ((I.ellNum e * tau.2 + phi0Pos.getD (G.head e).val 0 +
            phi0Neg.getD (G.tail e).val 0 : ℕ) : ℝ) <
            ((phi0Neg.getD (G.head e).val 0 + phi0Pos.getD (G.tail e).val 0 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : _ < _)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hD_pos)
      rw [max_eq_right hnp]
  have hphi_eq : out.phi = (fun v : Fin I.d.n =>
      τstar * pOut v +
        (∑ e : Fin I.d.m, max (I.ellReal e + τstar * pOut (G.head e) - τstar * pOut (G.tail e)) 0) *
          ((topo.1 : ℝ) - (comp v : ℝ))) := by
    funext v
    have hcomp_le : comp v ≤ topo.1 := le_of_lt (ht.comp_lt ⟨2 * v.val, by omega⟩)
    let phi0Pos := (List.range I.d.n).map fun u =>
      if topo.2.2.getD u 0 = 1 then tau.1 * (y.2.2.2.getD (2 * u + 1) (0, 0)).1 else 0
    let phi0Neg := (List.range I.d.n).map fun u =>
      if topo.2.2.getD u 0 = 1 then tau.1 * (y.2.2.2.getD (2 * u + 1) (0, 0)).2 else 0
    let kTop := (List.range I.d.m).foldl (fun acc e =>
      let u := (List.ofFn fun e' => (I.d.tail e').val).getD e 0
      let v' := (List.ofFn fun e' => (I.d.head e').val).getD e 0
      let lhs := (List.ofFn I.ellNum).getD e 0 * tau.2 + phi0Pos.getD v' 0 + phi0Neg.getD u 0
      let rhs := phi0Neg.getD v' 0 + phi0Pos.getD u 0
      acc + (lhs - rhs)) 0
    have hphi_lhs : out.phi v =
        ((((phi0Pos.getD v.val 0 + kTop * (topo.1 - comp v) : ℕ) : ℝ) -
          (phi0Neg.getD v.val 0 : ℝ)) / ((tau.2 * I.D_ell : ℕ) : ℝ)) := by
      unfold DualCertOut.phi
      have hpos_get : out.2.1.getD v.val 0 = phi0Pos.getD v.val 0 + kTop * (topo.1 - comp v) := by
        change ((List.range I.d.n).map fun u =>
          phi0Pos.getD u 0 + kTop * (topo.1 - topo.2.1.getD (2 * u) 0)).getD v.val 0 = _
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      have hneg_get : out.2.2.getD v.val 0 = phi0Neg.getD v.val 0 := rfl
      have hD_eq : out.1.2 = tau.2 * I.D_ell := rfl
      rw [hpos_get, hneg_get, hD_eq]
    rw [hphi_lhs, ← hphi0_eq v, ← hkTop_eq]
    push_cast
    rw [Nat.cast_sub hcomp_le]
    ring
  refine ⟨hDphi_pos, by simp [out, dcPostprocess, DualCertData.toFlat],
    by simp [out, dcPostprocess, DualCertData.toFlat], yV, yE, hphi_eq ▸ hshift, ?_⟩
  have hobj_eq_dual : dualObj G c yV yE = dualObj Gin cin yV yE_in := by
    unfold dualObj; congr 1
    have hsub : ∑ e : Fin I.d.m, (c.cE e).toReal * yE e =
        ∑ e ∈ Finset.univ.filter (fun e : Fin I.d.m => e ∈ origArcs), (c.cE e).toReal * yE e := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro e _ hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [yE, hnot]
    rw [hsub]
    symm
    refine Finset.sum_nbij (fun j : Fin origArcs.length => origArcs[j.val]'j.isLt) ?_ ?_ ?_ ?_
    · intro j _; simp [List.getElem_mem j.isLt]
    · intro j1 _ j2 _ hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hndO).mp hab)
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
    · intro j _
      have hm : origArcs[j.val]'j.isLt ∈ origArcs := List.getElem_mem j.isLt
      simp only [yE, dif_pos hm, cin, dcIntraCaps]
      congr 2; apply Fin.ext; exact (List.Nodup.idxOf_getElem hndO j.val j.isLt).symm
  rw [hobj_eq_dual, ← circCost_intra_eq I hI ht]
  linarith [hI.deltaReal_pos]

/-! ## 8. `inputMetric` & Bit-Tape Projection Bounds -/

theorem dcEmitCircStream_metric_le (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) {hcirc : List ℕ}
    (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    inputMetric (dcEmitCircStream (I.toFlat.1, dcBuildActive I.toFlat topo.2.2 hcirc)) ≤
      100000 * I.R ^ 16 := by
  set act := dcBuildActive I.toFlat topo.2.2 hcirc
  set d := dcCircData I hI topo hcirc
  have hv := dcCircData_valid I hI ht hh hpos
  have hUc_le : d.U ≤ 240 * I.R ^ 8 := dcU_le_poly I hI topo
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have hnR : I.d.n ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmR : I.d.m ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmAct : act.1.1 ≤ I.d.n + I.d.m := dcActArcs_length_le I.d.n I.d.m topo.2.2
  have hlen : (dcEmitCircStream (I.toFlat.1, act)).length ≤ 100 * I.R := by
    simp only [dcEmitCircStream, List.length_map, List.length_range, dcCircStreamLen,
      DualCertData.toFlat]
    omega
  have hval : ∀ w ∈ dcEmitCircStream (I.toFlat.1, act), w ≤ d.U ^ 2 + 10 * I.R + 10 := by
    intro w hw
    simp only [dcEmitCircStream, List.mem_map, List.mem_range] at hw
    obtain ⟨idx, hidx, rfl⟩ := hw
    have hU_ge1 : 1 ≤ d.U := le_trans hv.net.eps_pos hv.net.eps_le
    have hU_le_sq : d.U ≤ d.U ^ 2 := by nlinarith
    have heps_le : I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1 ≤ d.U := hv.net.eps_le
    have hgl : I.deltaNum * (8 * I.d.U * I.D_ell * act.1.2.2.2.1) ≤ d.U ^ 2 := by
      have hdn_le : I.deltaNum ≤ act.1.2.2.2.1 := by
        dsimp only [act, dcBuildActive, dcMult, DualCertData.toFlat]
        exact (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have hmult_le_dU : act.1.2.2.2.1 ≤ d.U := by
        have h1 : 1 ≤ 8 * I.d.U * I.D_ell * I.deltaDen := by
          have := Nat.mul_pos hI.d_valid.U_pos hI.D_ell_pos; nlinarith [hI.deltaDen_pos]
        change act.1.2.2.2.1 ≤ 8 * I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1
        calc act.1.2.2.2.1 = 1 * act.1.2.2.2.1 := (one_mul _).symm
          _ ≤ (8 * I.d.U * I.D_ell * I.deltaDen) * act.1.2.2.2.1 := Nat.mul_le_mul_right _ h1
      have hfac_le_dU : 8 * I.d.U * I.D_ell * act.1.2.2.2.1 ≤ d.U := by
        change 8 * I.d.U * I.D_ell * act.1.2.2.2.1 ≤
          8 * I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1
        calc 8 * I.d.U * I.D_ell * act.1.2.2.2.1
            = 1 * (8 * I.d.U * I.D_ell * act.1.2.2.2.1) := (one_mul _).symm
          _ ≤ I.deltaDen * (8 * I.d.U * I.D_ell * act.1.2.2.2.1) :=
              Nat.mul_le_mul_right _ hI.deltaDen_pos
          _ = 8 * I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1 := by ring
      calc I.deltaNum * (8 * I.d.U * I.D_ell * act.1.2.2.2.1)
          ≤ d.U * d.U := Nat.mul_le_mul (hdn_le.trans hmult_le_dU) hfac_le_dU
        _ = d.U ^ 2 := by ring
    have hdU_eq : act.1.2.2.2.2 = d.U := rfl
    dsimp only [dcEmitCircWord, DualCertData.toFlat]
    by_cases h0 : idx < 9
    · rw [if_pos h0]; interval_cases idx <;> (try norm_num) <;> omega
    · rw [if_neg h0]
      by_cases hE : idx < 9 + 9 * act.1.1
      · rw [if_pos hE]
        have hk : (idx - 9) / 9 < act.1.1 := by omega
        have hlt9 : (idx - 9) % 9 < 9 := Nat.mod_lt _ (by omega)
        set r := (idx - 9) % 9
        interval_cases r
        · change 8 ≤ _; omega
        · change act.2.1.getD ((idx - 9) / 9) 0 ≤ _
          have := (d.tail ⟨(idx - 9) / 9, hk⟩).isLt
          change act.2.1.getD ((idx - 9) / 9) 0 < 2 * I.d.n at this; omega
        · change act.2.2.1.getD ((idx - 9) / 9) 0 ≤ _
          have := (d.head ⟨(idx - 9) / 9, hk⟩).isLt
          change act.2.2.1.getD ((idx - 9) / 9) 0 < 2 * I.d.n at this; omega
        · change 0 ≤ _; omega
        · change 0 ≤ _; omega
        · change act.2.2.2.1.getD ((idx - 9) / 9) 0 *
            (8 * I.D_ell * I.deltaDen * act.1.2.2.2.1) ≤ _
          have hup := hv.net.upper_small ⟨(idx - 9) / 9, hk⟩
          change ((act.2.2.2.1.getD ((idx - 9) / 9) 0 *
            (8 * I.D_ell * I.deltaDen * act.1.2.2.2.1) : ℕ) : ℤ).natAbs ≤ d.U ^ 2 at hup
          simp only [Int.natAbs_natCast] at hup; omega
        · change 0 ≤ _; omega
        · change act.2.2.2.2.2.getD ((idx - 9) / 9) 0 ≤ _
          have hst := hv.net.start_small ⟨(idx - 9) / 9, hk⟩
          change ((act.2.2.2.2.2.getD ((idx - 9) / 9) 0 : ℕ) : ℤ).natAbs ≤ d.U ^ 2 at hst
          simp only [Int.natAbs_natCast] at hst; omega
        · change 0 ≤ _; omega
      · rw [if_neg hE]
        by_cases hV : idx < 9 + 9 * act.1.1 + 1 + 6 * I.d.n
        · rw [if_pos hV]; split_ifs <;> omega
        · rw [if_neg hV]
          by_cases hGS : idx < 9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5
          · rw [if_pos hGS]; split_ifs <;> omega
          · rw [if_neg hGS]
            by_cases hGE : idx < 9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5 + 3 * act.1.1
            · rw [if_pos hGE]
              have hk : (idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5)) / 3 < act.1.1 := by omega
              split_ifs with hr0 hr1 hl1 hl2
              · omega
              · omega
              · omega
              · have hco := hv.coeff_le ⟨(idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5)) / 3, hk⟩
                change (if 0 < act.2.2.2.2.1.getD _ 0 then
                  act.2.2.2.2.1.getD _ 0 * (8 * I.d.U * I.deltaDen * act.1.2.2.2.1) else 1) ≤
                  d.U ^ 2 at hco
                dsimp only at hco
                rw [if_pos hl2] at hco; omega
              · omega
            · rw [if_neg hGE]
              by_cases hCS : idx < 9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5 + 3 * act.1.1 + 5
              · rw [if_pos hCS]; split_ifs <;> omega
              · rw [if_neg hCS]
                have hlt23 : idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5 + 3 * act.1.1 + 5) < 23 := by
                  simp only [dcCircStreamLen, DualCertData.toFlat] at hidx; omega
                set r := idx - (9 + 9 * act.1.1 + 1 + 6 * I.d.n + 5 + 3 * act.1.1 + 5)
                interval_cases r <;> (try norm_num) <;> omega
  have hmet := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le
    (dcEmitCircStream (I.toFlat.1, act)) (d.U ^ 2 + 10 * I.R + 10) hval
  have hsq : d.U ^ 2 ≤ 57600 * I.R ^ 16 := by
    calc d.U ^ 2 ≤ (240 * I.R ^ 8) ^ 2 := Nat.pow_le_pow_left hUc_le 2
      _ = 57600 * I.R ^ 16 := by ring
  have hR_le16 : I.R ≤ I.R ^ 16 := by
    calc I.R = I.R ^ 1 := (pow_one _).symm
      _ ≤ I.R ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_le16 : 1 ≤ I.R ^ 16 := by nlinarith
  omega

theorem dcDegenerate_metric_le (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) :
    inputMetric (dcDegenerate I.toFlat topo.1 topo.2.1) ≤ 10 * I.R ^ 3 := by
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have hnR : I.d.n ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmR : I.d.m ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hDR : I.D_ell ≤ I.R := by unfold DualCertData.R; omega
  have hlmR : I.ellMax ≤ I.R := by unfold DualCertData.R; omega
  have hkTop_le : dcSumEll (List.ofFn I.ellNum) I.d.m ≤ I.R ^ 2 := by
    rw [dcSumEll_eq]
    calc ∑ e : Fin I.d.m, I.ellNum e
        ≤ ∑ _e : Fin I.d.m, I.ellMax := Finset.sum_le_sum fun e _ => I.ellNum_le_ellMax e
      _ = I.d.m * I.ellMax := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ I.R * I.R := Nat.mul_le_mul hmR hlmR
      _ = I.R ^ 2 := by ring
  have hnc_le : topo.1 ≤ 2 * I.R := by have := ht.numComps_le; omega
  set out := dcDegenerate I.toFlat topo.1 topo.2.1
  have h1 : inputMetric out ≤ inputMetric out.1 + inputMetric out.2 :=
    BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le out.1 out.2
  have h11 : inputMetric out.1 ≤ inputMetric out.1.1 + inputMetric out.1.2 :=
    BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le out.1.1 out.1.2
  have h12 : inputMetric out.2 ≤ inputMetric out.2.1 + inputMetric out.2.2 :=
    BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le out.2.1 out.2.2
  have hm11 : inputMetric out.1.1 = 1 := by
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]; rfl
  have hm12 : inputMetric out.1.2 ≤ I.R + 1 := by
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]; change max 1 I.D_ell ≤ _; omega
  have hm21 : inputMetric out.2.1 ≤ I.d.n + 2 * I.R ^ 3 + 1 := by
    have hle := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le
      out.2.1 (2 * I.R ^ 3) (fun a ha => by
        simp only [out, dcDegenerate, DualCertData.toFlat, List.mem_map, List.mem_range] at ha
        obtain ⟨v, _, rfl⟩ := ha
        calc dcSumEll (List.ofFn I.ellNum) I.d.m * (topo.1 - topo.2.1.getD (2 * v) 0)
            ≤ I.R ^ 2 * (2 * I.R) := Nat.mul_le_mul hkTop_le (by omega)
          _ = 2 * I.R ^ 3 := by ring)
    have hlen : out.2.1.length = I.d.n := by simp [out, dcDegenerate, DualCertData.toFlat]
    omega
  have hm22 : inputMetric out.2.2 ≤ I.d.n + 1 := by
    have hle := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le
      out.2.2 0 (fun a ha => by
        simp only [out, dcDegenerate, DualCertData.toFlat, List.mem_map, List.mem_range] at ha
        obtain ⟨_, _, rfl⟩ := ha; exact le_rfl)
    have hlen : out.2.2.length = I.d.n := by simp [out, dcDegenerate, DualCertData.toFlat]
    omega
  have hR_le3 : I.R ≤ I.R ^ 3 := by
    calc I.R = I.R ^ 1 := (pow_one _).symm
      _ ≤ I.R ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_le3 : 1 ≤ I.R ^ 3 := by nlinarith
  omega

theorem dcPostprocess_dMax_le (I : DualCertData) (topo : SccTopoOut) (hcirc : List ℕ) (y : Output) :
    let act := dcBuildActive I.toFlat topo.2.2 hcirc
    let mAct := act.1.1
    let dpPos := (List.range mAct).map fun k =>
      (y.2.2.2.getD (act.2.1.getD k 0) (0, 0)).1 + (y.2.2.2.getD (act.2.2.1.getD k 0) (0, 0)).2
    let dpNeg := (List.range mAct).map fun k =>
      (y.2.2.2.getD (act.2.1.getD k 0) (0, 0)).2 + (y.2.2.2.getD (act.2.2.1.getD k 0) (0, 0)).1
    (List.range mAct).foldl (fun acc k => max acc (dpPos.getD k 0 - dpNeg.getD k 0)) 0 ≤
      2 * inputMetric y := by
  intro act mAct dpPos dpNeg
  have hpy : inputMetric y.2.2.2 ≤ inputMetric y :=
    (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le _ _).trans
      ((BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le _ _).trans
        (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le _ _))
  have hget : ∀ idx : ℕ,
      (y.2.2.2.getD idx (0, 0)).1 ≤ inputMetric y ∧ (y.2.2.2.getD idx (0, 0)).2 ≤ inputMetric y := by
    intro idx
    by_cases hlt : idx < y.2.2.2.length
    · rw [List.getD_eq_getElem _ _ hlt]
      have hm := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_pair_le_inputMetric
        (List.getElem_mem hlt)
      exact ⟨hm.1.trans hpy, hm.2.trans hpy⟩
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hfold : ∀ k : ℕ, k ≤ mAct →
      (List.range k).foldl (fun acc i => max acc (dpPos.getD i 0 - dpNeg.getD i 0)) 0 ≤
        2 * inputMetric y := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine max_le (ih (by omega)) ?_
      dsimp only [dpPos]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      have h1 := (hget (act.2.1.getD k 0)).1
      have h2 := (hget (act.2.2.1.getD k 0)).2
      omega
  exact hfold mAct le_rfl

theorem dcPostprocess_metric_le (I : DualCertData) (hI : I.Valid) {topo : SccTopoOut}
    (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo) (hcirc : List ℕ) (y : Output) :
    inputMetric (dcPostprocess I.toFlat topo (dcBuildActive I.toFlat topo.2.2 hcirc) y) ≤
      100 * (I.R + inputMetric y + 2) ^ 4 := by
  set act := dcBuildActive I.toFlat topo.2.2 hcirc
  set out := dcPostprocess I.toFlat topo act y
  set M := I.R + inputMetric y + 2
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have hnR : I.d.n ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmR : I.d.m ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hDR : I.D_ell ≤ I.R := by unfold DualCertData.R; omega
  have hlmR : I.ellMax ≤ I.R := by unfold DualCertData.R; omega
  have hnc_le : topo.1 ≤ 2 * I.R := by have := ht.numComps_le; omega
  have hpy : inputMetric y.2.2.2 ≤ inputMetric y :=
    (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le _ _).trans
      ((BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le _ _).trans
        (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le _ _))
  have hget : ∀ idx : ℕ,
      (y.2.2.2.getD idx (0, 0)).1 ≤ inputMetric y ∧ (y.2.2.2.getD idx (0, 0)).2 ≤ inputMetric y := by
    intro idx
    by_cases hlt : idx < y.2.2.2.length
    · rw [List.getD_eq_getElem _ _ hlt]
      have hm := BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_pair_le_inputMetric
        (List.getElem_mem hlt)
      exact ⟨hm.1.trans hpy, hm.2.trans hpy⟩
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  set dpPos := (List.range act.1.1).map fun k =>
    (y.2.2.2.getD (act.2.1.getD k 0) (0, 0)).1 + (y.2.2.2.getD (act.2.2.1.getD k 0) (0, 0)).2
  set dpNeg := (List.range act.1.1).map fun k =>
    (y.2.2.2.getD (act.2.1.getD k 0) (0, 0)).2 + (y.2.2.2.getD (act.2.2.1.getD k 0) (0, 0)).1
  set dMax := (List.range act.1.1).foldl (fun acc k => max acc (dpPos.getD k 0 - dpNeg.getD k 0)) 0
  have hdMax_le : dMax ≤ 2 * inputMetric y := dcPostprocess_dMax_le I topo hcirc y
  set bpIn : BreakpointInput :=
    ((act.1.1, max 1 act.1.2.2.1, max 1 dMax), (act.2.2.2.1, act.2.2.2.2.1, dpPos, dpNeg))
  have hdMax_ge : ∀ k : Fin act.1.1, dpPos.getD k.val 0 - dpNeg.getD k.val 0 ≤ dMax := by
    have hfold : ∀ m0 : ℕ, m0 ≤ act.1.1 →
        ∀ k < m0, dpPos.getD k 0 - dpNeg.getD k 0 ≤
          (List.range m0).foldl (fun acc i => max acc (dpPos.getD i 0 - dpNeg.getD i 0)) 0 := by
      intro m0 hm0
      induction m0 with
      | zero => intro k hk; omega
      | succ m0 ih =>
        intro k hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (ih (by omega) k hlt).trans (le_max_left _ _)
        · exact le_max_right _ _
    exact fun k => hfold act.1.1 le_rfl k.val k.isLt
  have hbp := breakpointMin_spec bpIn (le_max_left 1 dMax)
    (fun k => by
      have hk : k.val < (dcActArcs I.d.n I.d.m topo.2.2).length := k.isLt
      have hm := ((dcActArcs_mem_iff I.d.n I.d.m topo.2.2 _).mp (List.getElem_mem hk)).1
      dsimp only [bpIn, act, dcBuildActive, DualCertData.toFlat]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
        List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hk]
      split_ifs with hlt
      · exact Nat.zero_le _
      · have he : (dcActArcs I.d.n I.d.m topo.2.2)[k.val]'hk - I.d.n < I.d.m := by omega
        rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_ofFn, dcEllMax_eq I]
        exact (I.ellNum_le_ellMax ⟨_, he⟩).trans (le_max_right 1 _))
    (fun k _ => (hdMax_ge k).trans (le_max_right 1 dMax))
  set tau := breakpointMin bpIn
  have htau1_le : tau.1 ≤ M := by
    have h1 : tau.1 ≤ max 1 act.1.2.2.1 := hbp.2.2.1
    have h2 : act.1.2.2.1 = I.ellMax := dcEllMax_eq I
    omega
  have htau2_le : tau.2 ≤ 2 * M := by
    have h1 : tau.2 ≤ max 1 dMax := hbp.2.1
    omega
  have hphi0_le : ∀ v : ℕ,
      (if topo.2.2.getD v 0 = 1 then tau.1 * (y.2.2.2.getD (2 * v + 1) (0, 0)).1 else 0) ≤ M ^ 2 ∧
      (if topo.2.2.getD v 0 = 1 then tau.1 * (y.2.2.2.getD (2 * v + 1) (0, 0)).2 else 0) ≤ M ^ 2 := by
    intro v
    have h1 := hget (2 * v + 1)
    constructor <;> split_ifs <;> try exact Nat.zero_le _
    · calc tau.1 * (y.2.2.2.getD (2 * v + 1) (0, 0)).1 ≤ M * M := Nat.mul_le_mul htau1_le (by omega)
        _ = M ^ 2 := by ring
    · calc tau.1 * (y.2.2.2.getD (2 * v + 1) (0, 0)).2 ≤ M * M := Nat.mul_le_mul htau1_le (by omega)
        _ = M ^ 2 := by ring
  have hphi0_getD : ∀ u : ℕ,
      ((List.range I.d.n).map fun v =>
        if topo.2.2.getD v 0 = 1 then tau.1 * (y.2.2.2.getD (2 * v + 1) (0, 0)).1 else 0).getD u 0 ≤ M ^ 2 ∧
      ((List.range I.d.n).map fun v =>
        if topo.2.2.getD v 0 = 1 then tau.1 * (y.2.2.2.getD (2 * v + 1) (0, 0)).2 else 0).getD u 0 ≤ M ^ 2 := by
    intro u
    by_cases hu : u < I.d.n
    · constructor
      · rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
        exact (hphi0_le u).1
      · rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
        exact (hphi0_le u).2
    · constructor
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
  set kTop := (List.range I.d.m).foldl (fun acc e =>
    let u := (List.ofFn fun e' => (I.d.tail e').val).getD e 0
    let v := (List.ofFn fun e' => (I.d.head e').val).getD e 0
    let lhs := (List.ofFn I.ellNum).getD e 0 * tau.2 +
      ((List.range I.d.n).map fun w =>
        if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).1 else 0).getD v 0 +
      ((List.range I.d.n).map fun w =>
        if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).2 else 0).getD u 0
    let rhs :=
      ((List.range I.d.n).map fun w =>
        if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).2 else 0).getD v 0 +
      ((List.range I.d.n).map fun w =>
        if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).1 else 0).getD u 0
    acc + (lhs - rhs)) 0
  have hkTop_le : kTop ≤ 4 * M ^ 3 := by
    have hfold : ∀ k : ℕ, k ≤ I.d.m →
        (List.range k).foldl (fun acc e =>
          let u := (List.ofFn fun e' => (I.d.tail e').val).getD e 0
          let v := (List.ofFn fun e' => (I.d.head e').val).getD e 0
          let lhs := (List.ofFn I.ellNum).getD e 0 * tau.2 +
            ((List.range I.d.n).map fun w =>
              if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).1 else 0).getD v 0 +
            ((List.range I.d.n).map fun w =>
              if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).2 else 0).getD u 0
          let rhs :=
            ((List.range I.d.n).map fun w =>
              if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).2 else 0).getD v 0 +
            ((List.range I.d.n).map fun w =>
              if topo.2.2.getD w 0 = 1 then tau.1 * (y.2.2.2.getD (2 * w + 1) (0, 0)).1 else 0).getD u 0
          acc + (lhs - rhs)) 0 ≤ k * (4 * M ^ 2) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have he_le : (List.ofFn I.ellNum).getD k 0 ≤ M := by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
          have := I.ellNum_le_ellMax ⟨k, by omega⟩; omega
        have h1 : (List.ofFn I.ellNum).getD k 0 * tau.2 ≤ 2 * M ^ 2 := by
          calc (List.ofFn I.ellNum).getD k 0 * tau.2 ≤ M * (2 * M) := Nat.mul_le_mul he_le htau2_le
            _ = 2 * M ^ 2 := by ring
        have h2 := (hphi0_getD ((List.ofFn fun e' => (I.d.head e').val).getD k 0)).1
        have h3 := (hphi0_getD ((List.ofFn fun e' => (I.d.tail e').val).getD k 0)).2
        have hih := ih (by omega)
        dsimp only at hih ⊢
        calc _ ≤ k * (4 * M ^ 2) + 4 * M ^ 2 := by omega
          _ = (k + 1) * (4 * M ^ 2) := by ring
    calc kTop ≤ I.d.m * (4 * M ^ 2) := hfold I.d.m le_rfl
      _ ≤ M * (4 * M ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * M ^ 3 := by ring
  have h1 : inputMetric out ≤ inputMetric out.1 + inputMetric out.2 :=
    BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le out.1 out.2
  have h11 : inputMetric out.1 ≤ inputMetric out.1.1 + inputMetric out.1.2 :=
    BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le out.1.1 out.1.2
  have h12 : inputMetric out.2 ≤ inputMetric out.2.1 + inputMetric out.2.2 :=
    BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le out.2.1 out.2.2
  have hy1_le : y.1 ≤ inputMetric y := by
    have : inputMetric y.1 ≤ inputMetric y :=
      BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_fst_le y.1 y.2
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat] at this; omega
  have hm11 : inputMetric out.1.1 ≤ M := by
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]; change max 1 y.1 ≤ _; omega
  have hm12 : inputMetric out.1.2 ≤ 2 * M ^ 2 + 1 := by
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]
    change max 1 (tau.2 * I.D_ell) ≤ _
    have : tau.2 * I.D_ell ≤ 2 * M ^ 2 := by
      calc tau.2 * I.D_ell ≤ (2 * M) * M := Nat.mul_le_mul htau2_le (by omega)
        _ = 2 * M ^ 2 := by ring
    omega
  have hm21 : inputMetric out.2.1 ≤ I.d.n + 9 * M ^ 4 + 1 := by
    have hle := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le
      out.2.1 (9 * M ^ 4) (fun a ha => by
        simp only [out, dcPostprocess, DualCertData.toFlat, List.mem_map, List.mem_range] at ha
        obtain ⟨v, _, rfl⟩ := ha
        have hp0 := (hphi0_getD v).1
        have hkm : kTop * (topo.1 - topo.2.1.getD (2 * v) 0) ≤ 8 * M ^ 4 := by
          calc kTop * (topo.1 - topo.2.1.getD (2 * v) 0)
              ≤ (4 * M ^ 3) * (2 * M) := Nat.mul_le_mul hkTop_le (by omega)
            _ = 8 * M ^ 4 := by ring
        have hM24 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans (Nat.add_le_add hp0 hkm) (by omega))
    have hlen : out.2.1.length = I.d.n := by simp [out, dcPostprocess, DualCertData.toFlat]
    omega
  have hm22 : inputMetric out.2.2 ≤ I.d.n + M ^ 2 + 1 := by
    have hle := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le
      out.2.2 (M ^ 2) (fun a ha => by
        simp only [out, dcPostprocess, DualCertData.toFlat, List.mem_map, List.mem_range] at ha
        obtain ⟨v, _, rfl⟩ := ha
        exact (hphi0_le v).2)
    have hlen : out.2.2.length = I.d.n := by simp [out, dcPostprocess, DualCertData.toFlat]
    omega
  have hM14 : M ≤ M ^ 4 := by
    calc M = M ^ 1 := (pow_one _).symm
      _ ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM24 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h14 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
  omega

/-- Taking a prefix of length `L ≤ N` preserves `tapeFraction` exactly. -/
theorem tapeFraction_take_le (L N : ℕ) (hL : L ≤ N) (bad : List Bool → Prop) :
    (tapeFraction N (fun bs => bad (bs.take L)) : ℝ) ≤ (tapeFraction L bad : ℝ) := by
  classical
  unfold tapeFraction
  have h2N : (2 : ℕ) ^ N = 2 ^ L * 2 ^ (N - L) := by
    rw [← pow_add, Nat.add_sub_of_le hL]
  have hcard :
      (Finset.univ.filter fun bs : Fin N → Fin 2 =>
        bad ((List.map finTwoEquiv (List.ofFn bs)).take L)).card =
      (Finset.univ.filter fun a : Fin L → Fin 2 =>
        bad (List.map finTwoEquiv (List.ofFn a))).card * 2 ^ (N - L) := by
    let split : (Fin N → Fin 2) ≃ (Fin L → Fin 2) × (Fin (N - L) → Fin 2) :=
      { toFun := fun f => (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨L + j.val, by omega⟩)
        invFun := fun p k => if h : k.val < L then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - L, by omega⟩
        left_inv := fun f => by
          funext k; dsimp only; split_ifs with h
          · rfl
          · exact congrArg f (Fin.ext (by dsimp only; omega))
        right_inv := fun p => by
          apply Prod.ext <;> funext i
          · dsimp only; rw [dif_pos i.isLt]
          · dsimp only; rw [dif_neg (by omega : ¬ L + i.val < L)]
            exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
    have htake : ∀ f : Fin N → Fin 2,
        (List.map finTwoEquiv (List.ofFn f)).take L = List.map finTwoEquiv (List.ofFn (split f).1) := by
      intro f
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; simp [split]
    have hcard_eq :
        (Finset.univ.filter fun bs : Fin N → Fin 2 =>
          bad ((List.map finTwoEquiv (List.ofFn bs)).take L)).card =
        ((Finset.univ.filter fun a : Fin L → Fin 2 =>
          bad (List.map finTwoEquiv (List.ofFn a))) ×ˢ
          (Finset.univ : Finset (Fin (N - L) → Fin 2))).card := by
      refine Finset.card_bij (fun f _ => split f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake f] at hf
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hf
      · intro f1 _ f2 _ h; exact split.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake, split.apply_symm_apply]
        exact hp
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  dsimp only
  rw [hcard]
  have h2N_q : (2 : ℚ) ^ N = (2 : ℚ) ^ L * (2 : ℚ) ^ (N - L) := by exact_mod_cast h2N
  rw [h2N_q]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - L) := by positivity
  push_cast
  rw [mul_div_mul_right _ _ (ne_of_gt hpos)]

end BlockFlow.Word.DirectedSpectral
