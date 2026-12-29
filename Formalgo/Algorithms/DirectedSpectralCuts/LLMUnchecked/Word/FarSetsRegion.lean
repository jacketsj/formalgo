import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.ArbitraryH
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.AvgDistortionGeneric
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.FlatCSR
import BlockFlow.Word.Exit.Passes
import BlockFlow.Word.Setup.Arith
import BlockFlow.Word.Applications.Multi.Pipeline
import Engine.Library.PublicPowerRegion

set_option linter.all false

/-!
# Compiled Genuine `Õ(n + m)` Deterministic Word-RAM `FarSets` Rounding (`FarSetsRegion.lean`)

Compiles the deterministic `FarSets(π, ℓ, 1/48, M')` + exact integer threshold-sweep rounding
algorithm into a **100% deterministic, genuine `Õ(n + m)` Word-RAM algorithm**
(`SolvesNearLinear FarSetsRoundInput FarSetsRoundInput.accepts a` for every `a : ℕ`, zero random
bits, zero failure probability) across all dyadic `M' ∈ {2, 4, 8, ...}` up to
`2 * max 4 ((Nat.clog 2 n)^2)`:

1. **Section 1 — Public Input, Flat Parser & Graph Environment (`FSGraphEnv`)**:
   - `FarSetsRoundData`, `FarSetsRoundInput`, `FarSetsRoundInput.accepts`.
   - `O(n + m)` stream parser `parseFarSetsRoundRegion` and CSR + `truncMask` builder
     `buildFSGraphEnvRegion` reusing `FlatCSR.buildFlatCSRRegion`.
2. **Section 2 — Compiled `O((n + m) log(n + m))` Multi-Source Dijkstra (`msDijkstraRegion`)**:
   - Single 4-mode state-machine `VerifiedRegion.countdown` with 1-indexed binary min-heap on
     edge weights `ellNum u + ellNum v` capped at `INF = ellDen + 1`.
   - Exact shortest-path equivalence for both the full graph `Γ` and the truncated graph
     `truncGraph Γ ℓ (1 / 48)`.
3. **Section 3 — Compiled `O(n + m)` Connected-Components BFS (`compBFSRegion`)**:
   - Single `O(n + m)` BFS pass over `Γ'[U]` computing component IDs, `(Y ∩ W)` masses, and
     a connected BFS prefix order for any heavy component.
4. **Section 4 — Compiled Persistent `FarSets(M')` (`farSetsRegion`)**:
   - `O(log n)`-step prefix binary search calling `msDijkstraRegion`, `O((n + m) log(n + m))`
     bucket-based annulus-doubling peel, and a single `6 * M' + 1`-step persistent `(Y, i, cov, j)`
     outer loop (`O(M' · (n + m) · (log(n + m))^2)` total time).
   - Proves exact soundness for heavy-ball (`status = 1`), far-pair (`status = 2`), and
     `FatModel` / `IsInducedMinorOf` contradiction (`status = 3`).
5. **Section 5 — Compiled `O(n log U)` Exact Integer Threshold Sweep (`fsSweepRegion`)**:
   - Two `Arith.radixSortRegion` calls + linear two-pointer sweep over elementary intervals
     selecting the smallest `(1 - 1 / (8 * κ))`-balanced vertex separator `(A, B, S)`.
6. **Section 6 — Dyadic `M'` Driver & End-to-End `SolvesNearLinear` Theorems**:
   - `tFarSetsRound (a : ℕ) : SolvesNearLinear FarSetsRoundInput FarSetsRoundInput.accepts a`
     in genuine `O((n + m + 1) · (logScale x)^4)` deterministic Word-RAM time.
   - Standalone corollaries `tFarSetsRound_inducedMinorFree`, `tFarSetsRound_L1AvgDistortion`,
     and `tFarSetsRound_lineAvgDistortion` with ZERO `√(log m)` factor.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Applications.Multi

/-! ## Section 1: Public Input, Stream Parser & `FSGraphEnv` -/

/-- Public rational input for deterministic `FarSets` + threshold-sweep rounding:
a bidirected digraph on `n` vertices and `m` arcs, positive integer vertex weights `piNum`,
nonnegative rational vertex lengths `ℓ(v) = ellNum v / ellDen`, and balance parameter
`κ = kappaNum / kappaDen ≥ 1`. -/
structure FarSetsRoundData where
  n : ℕ
  m : ℕ
  U : ℕ
  kappaNum : ℕ
  kappaDen : ℕ
  ellDen : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  piNum : Fin n → ℕ
  ellNum : Fin n → ℕ

namespace FarSetsRoundData

variable (d : FarSetsRoundData)

def toDigraph : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph d.n d.m := ⟨d.tail, d.head⟩

def piTotal : ℕ := ∑ v : Fin d.n, d.piNum v

noncomputable def ellReal (v : Fin d.n) : ℝ := (d.ellNum v : ℝ) / (d.ellDen : ℝ)

noncomputable def kappaReal : ℝ := (d.kappaNum : ℝ) / (d.kappaDen : ℝ)

def R : ℕ := 2 * (2 + d.n + d.m + d.U)

/-- Pure table encoding into `List (List (List ℕ))`:
1. `[[n, m, U, kappaNum, kappaDen, ellDen]]`
2. `List.ofFn fun e => [tail e, head e]`
3. `List.ofFn fun v => [piNum v, ellNum v]` -/
def sections : List (List (List ℕ)) :=
  [ [[d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen]],
    List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val],
    List.ofFn fun v : Fin d.n => [d.piNum v, d.ellNum v] ]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, U, kN, kD, eD, t, h, pN, eN⟩ ⟨n', m', U', kN', kD', eD', t', h', pN', eN'⟩ heq
  unfold sections at heq
  simp only [List.cons.injEq, and_true] at heq
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, hV⟩ := heq
  have ht : t = t' := funext fun e => Fin.ext <| by
    have h1 := congrFun (List.ofFn_injective hE) e
    simp only [List.cons.injEq, and_true] at h1
    exact h1.1
  have hh : h = h' := funext fun e => Fin.ext <| by
    have h1 := congrFun (List.ofFn_injective hE) e
    simp only [List.cons.injEq, and_true] at h1
    exact h1.2
  have hp : pN = pN' := funext fun v => by
    have h1 := congrFun (List.ofFn_injective hV) v
    simp only [List.cons.injEq, and_true] at h1
    exact h1.1
  have he : eN = eN' := funext fun v => by
    have h1 := congrFun (List.ofFn_injective hV) v
    simp only [List.cons.injEq, and_true] at h1
    exact h1.2
  subst ht; subst hh; subst hp; subst he; rfl

structure Valid : Prop where
  n_ge_two : 2 ≤ d.n
  U_pos : 1 ≤ d.U
  kappaDen_pos : 1 ≤ d.kappaDen
  kappa_ge_one : d.kappaDen ≤ d.kappaNum
  kappaNum_le : d.kappaNum ≤ d.U
  ellDen_pos : 1 ≤ d.ellDen
  ellDen_le : d.ellDen ≤ d.U
  piNum_pos : ∀ v : Fin d.n, 1 ≤ d.piNum v
  piNum_le : ∀ v : Fin d.n, d.piNum v ≤ d.U
  ellNum_le : ∀ v : Fin d.n, d.ellNum v ≤ d.U ^ 2

theorem Valid.piTotal_pos {d : FarSetsRoundData} (hd : d.Valid) : 0 < d.piTotal := by
  unfold piTotal
  have h0 : (⟨0, by have := hd.n_ge_two; omega⟩ : Fin d.n) ∈ (Finset.univ : Finset (Fin d.n)) :=
    Finset.mem_univ _
  have h1 := Finset.single_le_sum (f := d.piNum) (fun _ _ => Nat.zero_le _) h0
  have h2 := hd.piNum_pos ⟨0, by have := hd.n_ge_two; omega⟩
  omega

theorem Valid.piTotal_le {d : FarSetsRoundData} (hd : d.Valid) : d.piTotal ≤ d.n * d.U := by
  unfold piTotal
  calc ∑ v : Fin d.n, d.piNum v
      ≤ ∑ _v : Fin d.n, d.U := Finset.sum_le_sum fun v _ => hd.piNum_le v
    _ = d.n * d.U := by simp

theorem Valid.kappaReal_ge_one {d : FarSetsRoundData} (hd : d.Valid) : 1 ≤ d.kappaReal := by
  unfold kappaReal
  rw [one_le_div (by exact_mod_cast (by have := hd.kappaDen_pos; omega : 0 < d.kappaDen))]
  exact_mod_cast hd.kappa_ge_one

theorem Valid.ellReal_nonneg {d : FarSetsRoundData} (v : Fin d.n) : 0 ≤ d.ellReal v := by
  unfold ellReal; positivity

noncomputable def toMeasure (hd : d.Valid) : ProbMeasure d.n where
  weight v := (d.piNum v : ℝ) / (d.piTotal : ℝ)
  pos v := div_pos (by exact_mod_cast (by have := hd.piNum_pos v; omega : 0 < d.piNum v))
    (by exact_mod_cast (hd.piTotal_pos : 0 < d.piTotal))
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hsum : (∑ v : Fin d.n, (d.piNum v : ℝ)) = (d.piTotal : ℝ) := by
      unfold piTotal; push_cast; rfl
    rw [hsum, div_self (ne_of_gt (by exact_mod_cast hd.piTotal_pos : (0 : ℝ) < d.piTotal))]

/-- Minimal valid canonical witness (`n = 2, m = 0, U = 1`). -/
def emptyData : FarSetsRoundData where
  n := 2
  m := 0
  U := 1
  kappaNum := 1
  kappaDen := 1
  ellDen := 1
  tail e := Fin.elim0 e
  head e := Fin.elim0 e
  piNum _ := 1
  ellNum _ := 0

theorem emptyData_valid : emptyData.Valid where
  n_ge_two := le_rfl
  U_pos := le_rfl
  kappaDen_pos := le_rfl
  kappa_ge_one := le_rfl
  kappaNum_le := le_rfl
  ellDen_pos := le_rfl
  ellDen_le := le_rfl
  piNum_pos _ := le_rfl
  piNum_le _ := le_rfl
  ellNum_le _ := Nat.zero_le _

/-- 3-way vertex-separator partition extractors from `part : List (ℕ × ℕ)` (matching
`DegreeSignRoundRisk.lean`): `(1, 0)` = left side `A`, `(0, 0)` = right side `B`,
`(0, 1)` = vertex separator `S`. -/
def leftSet (n : ℕ) (part : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun v => part.getD v.val (0, 0) = (1, 0)

def rightSet (n : ℕ) (part : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun v => part.getD v.val (0, 0) = (0, 0)

def sepSet (n : ℕ) (part : List (ℕ × ℕ)) : Finset (Fin n) :=
  Finset.univ.filter fun v => part.getD v.val (0, 0) = (0, 1)

end FarSetsRoundData

/-- Validated public input type for deterministic compiled `FarSets` rounding. -/
abbrev FarSetsRoundInput := { d : FarSetsRoundData // d.Valid }

instance : Nonempty FarSetsRoundInput :=
  ⟨⟨FarSetsRoundData.emptyData, FarSetsRoundData.emptyData_valid⟩⟩

instance : PublicInput FarSetsRoundInput where
  encode x := x.1.sections
  injective := fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (FarSetsRoundData.sections_injective h)
  size x := x.1.n + x.1.m + 1
  R x := x.1.R
  witness := ⟨FarSetsRoundData.emptyData, FarSetsRoundData.emptyData_valid⟩

/-- Acceptance predicate for `tFarSetsRound`:
`y.2.2.1` always encodes a valid 3-way partition `(A, B, S)` of `Fin x.1.n` with zero `Γ`-edges
between `A` and `B`, AND whenever `Γ` is connected and admits a `κ`-balanced `ℓ`-Lipschitz
embedding `f`:
1. For EVERY finite simple graph `H : SimpleGraph (Fin h)` excluded as an induced minor with
   `h ≤ max 4 ((Nat.clog 2 n)^2)` and `H.edgeFinset.card ≤ max 4 ((Nat.clog 2 n)^2)`,
   `(A, B, S)` is `(1 - 1 / (8 * κ))`-balanced with
   `|S| ≤ 288 * Real.log (4 * max h (max H.edgeFinset.card 2)) * ∑ v, ℓ v` (ZERO `√(log m)`!).
2. For EVERY `D ≥ 1` with `HasHereditaryL1AvgDistortion Γ D` (hence also
   `HasHereditaryLineAvgDistortion Γ D`) and
   `2 * Real.exp (2065 * D) < ((max 4 ((Nat.clog 2 n)^2) : ℕ) : ℝ) / 32`,
   `(A, B, S)` is `(1 - 1 / (8 * κ))`-balanced with
   `|S| ≤ 596736 * D * ∑ v, ℓ v` (ZERO `√(log m)`!). -/
def FarSetsRoundInput.accepts (x : FarSetsRoundInput) (y : Output) : Prop :=
  let n := x.1.n
  let part := y.2.2.1
  part.length = n ∧
  (∀ v : Fin n,
    part.getD v.val (0, 0) = (0, 1) ∨
    part.getD v.val (0, 0) = (1, 0) ∨
    part.getD v.val (0, 0) = (0, 0)) ∧
  ∀ {Γ : SimpleGraph (Fin n)},
    IsBidirectedOf x.1.toDigraph Γ →
    Γ.Connected →
    let π := x.1.toMeasure x.2
    let ℓ := x.1.ellReal
    let κ := x.1.kappaReal
    let A := FarSetsRoundData.leftSet n part
    let B := FarSetsRoundData.rightSet n part
    let S := FarSetsRoundData.sepSet n part
    (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
    (∀ {k : ℕ} {f : Fin n → Fin k → ℝ},
      IsCentred π f →
      (3 / 4 : ℝ) ≤ normSq π f →
      (∀ v : Fin n, vecNormSq (f v) ≤ κ) →
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) →
      (∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
        IsInducedMinorFree H Γ →
        h ≤ max 4 ((Nat.clog 2 n) ^ 2) →
        H.edgeFinset.card ≤ max 4 ((Nat.clog 2 n) ^ 2) →
        π.measure A ≤ 1 - 1 / (8 * κ) ∧
        π.measure B ≤ 1 - 1 / (8 * κ) ∧
        (S.card : ℝ) ≤
          288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
            ∑ v : Fin n, ℓ v) ∧
      (∀ {D : ℝ}, 1 ≤ D →
        HasHereditaryL1AvgDistortion Γ D →
        2 * Real.exp (2065 * D) < ((max 4 ((Nat.clog 2 n) ^ 2) : ℕ) : ℝ) / 32 →
        π.measure A ≤ 1 - 1 / (8 * κ) ∧
        π.measure B ≤ 1 - 1 / (8 * κ) ∧
        (S.card : ℝ) ≤ 596736 * D * ∑ v : Fin n, ℓ v))

/-! ### 1.1 Generic `SizeOK`, `List`, and `Countdown` Helpers -/

private theorem fsSizeOK_list {B : ℕ} {xs : List ℕ}
    (hlen : xs.length < B) (hmem : ∀ x ∈ xs, x < B) : SizeOK B xs :=
  SizeOK.list_iff.mpr ⟨hlen, hmem⟩

private theorem fsSizeOK_replicate {B k v : ℕ} (hk : k < B) (hv : v < B) :
    SizeOK B (List.replicate k v) :=
  SizeOK.list_iff.mpr ⟨by simp [hk], fun x hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; exact hv⟩

private theorem fsSizeOK_pairList {B : ℕ} {xs : List (ℕ × ℕ)}
    (hlen : xs.length < B) (h2len : 2 * xs.length < B)
    (hmem : ∀ p ∈ xs, p.1 < B ∧ p.2 < B) : SizeOK B xs := by
  have hrows_len : (rows xs).2.length = 2 * xs.length := by
    have h := length_payload (A := ℕ × ℕ) xs
    simpa [Layout.width] using h
  refine ⟨?_, ?_⟩
  · intro v hv
    change v ∈ [xs.length, (rows xs).2.length] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hlen
    · rw [hrows_len]; exact h2len
  · intro a ha v hv
    change a ∈ [(rows xs).2.toArray] at ha
    have ha_eq := List.mem_singleton.mp ha
    subst a
    have hv' : v ∈ (rows xs).2 := by simpa using hv
    change v ∈ xs.flatMap words at hv'
    rw [List.mem_flatMap] at hv'
    obtain ⟨p, hp, hvp⟩ := hv'
    change v ∈ [p.1, p.2] at hvp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with rfl | rfl
    · exact (hmem p hp).1
    · exact (hmem p hp).2

private theorem fsFoldl_range_sum_eq (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc v => acc + f v) 0 = ∑ v : Fin n, f v.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private theorem fsCountdown_charge_le {A : Type} (flag : A → ℕ) (step : A → A)
    (cost : A → ℕ) (C : ℕ) (hC : ∀ s, cost s ≤ C) (k : ℕ) (s : A) :
    Countdown.charge flag step cost k s ≤ k * (C + 2) + 1 := by
  induction k generalizing s with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    simp only [Countdown.charge]
    split_ifs
    · have h1 := ih (step s)
      have h2 := hC s
      calc cost s + 2 + Countdown.charge flag step cost k (step s)
          ≤ C + 2 + (k * (C + 2) + 1) := by omega
        _ = (k + 1) * (C + 2) + 1 := by ring
    · omega

/-- Reusable `fillRows` helper for `List.replicate k c` when `c` is arbitrary. -/
private def fsConstWord (p : ℕ × ℕ) (_ : ℕ) : ℕ := p.2
private def fsConstWork (p : ℕ × ℕ) : ℕ := 3 * p.1 + 4
private instance : Growth fsConstWork := by unfold fsConstWork; infer_instance
private noncomputable def fsConstFillReg :
    VerifiedRegion (fun p : ℕ × ℕ => (p, (List.range p.1).map (fsConstWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : ℕ × ℕ => p.1) fsConstWord,
    fsConstWork, fill_cost (fun p : ℕ × ℕ => p.1) fsConstWord)

private noncomputable def fsReplicateReg :
    VerifiedRegion (fun p : ℕ × ℕ => List.replicate p.1 p.2) :=
  (fsConstFillReg.thenDo (verified_action (fun z : (ℕ × ℕ) × List ℕ => z.2))).congr (fun p => by
    change (List.range p.1).map (fun _ => p.2) = List.replicate p.1 p.2
    rw [List.map_const', List.length_range])

private theorem fsReplicateReg_cost (p : ℕ × ℕ) :
    fsReplicateReg.plan.cost p ≤ 3 * p.1 + 5 := by
  dsimp only [fsReplicateReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change fsConstWork p + 1 ≤ 3 * p.1 + 5
  unfold fsConstWork; omega

/-- Generic 0/1 mask sum `∑_{v < n, mask[v] = 1} piNum[v]` via a 1-action `Countdown`. -/
private abbrev FSMassState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def fsMassRem (s : FSMassState) : ℕ := s.1.1
private def fsMassFlag (_ : FSMassState) : ℕ := 0
private def fsMassStep (s : FSMassState) : FSMassState :=
  let rem := s.1.1; let v := s.1.2.1; let acc := s.1.2.2
  let mask := s.2.1; let piNum := s.2.2
  let add := if mask.getD v 0 = 1 then piNum.getD v 0 else 0
  ((rem - 1, v + 1, acc + add), (mask, piNum))
private noncomputable def fsMassStepReg : VerifiedRegion fsMassStep := verified_action(fsMassStep)
private noncomputable def fsMassProbe : CheckedProbe (Countdown.more fsMassRem fsMassFlag) :=
  compile_checked_probe(Countdown.more fsMassRem fsMassFlag)
private def fsMassBound : IterationBound (Kernel.call fsMassStep fsMassStepReg.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
    SizeOK (m * (k + 1) + m) s.1.2.2 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h122.widen (by nlinarith), h21, h22⟩
  step := by
    intro m k s y j ⟨hm, hrem, hv, hacc, hmask, hpi⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hrv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hav := SizeOK.nat_iff.mp hacc
    have hpv := sizeOK_getD_lt hpi hm s.1.2.1
    unfold fsMassStep; dsimp only
    have hacc' : s.1.2.2 + (if s.2.1.getD s.1.2.1 0 = 1 then s.2.2.getD s.1.2.1 0 else 0) <
        m * (k + 1 + 1) + m := by split_ifs <;> nlinarith
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr hacc', hmask, hpi⟩
  fits := by
    intro m k s _ ⟨_, hrem, hv, hacc, hmask, hpi⟩
    change SizeOK (m * (k + 1) + m + k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by nlinarith),
        SizeOK.pair_iff.mpr ⟨hv.widen (by nlinarith), hacc.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hmask.widen (by nlinarith), hpi.widen (by nlinarith)⟩⟩
private instance : Growth fsMassRem := by unfold fsMassRem; infer_instance
private noncomputable def fsMassLoopReg :
    VerifiedRegion (Countdown.output fsMassRem fsMassFlag fsMassStep) :=
  VerifiedRegion.countdown fsMassRem fsMassFlag fsMassStep fsMassStepReg fsMassProbe
    (fun _ _ => rfl) fsMassBound

private def fsMaskMassFn (p : ℕ × List ℕ × List ℕ) : ℕ :=
  (Countdown.output fsMassRem fsMassFlag fsMassStep ((p.1, 0, 0), (p.2.1, p.2.2))).1.2.2

private noncomputable def fsMaskMassReg : VerifiedRegion fsMaskMassFn :=
  ((verified_moving_action (fun p : ℕ × List ℕ × List ℕ =>
      (((p.1, 0, 0), (p.2.1, p.2.2)) : FSMassState)))
    |>.thenDo fsMassLoopReg
    |>.thenDo (verified_moving_action (fun s : FSMassState => s.1.2.2))).congr (fun _ => rfl)

private theorem fsMaskMassReg_cost (p : ℕ × List ℕ × List ℕ) :
    fsMaskMassReg.plan.cost p ≤ 3 * p.1 + 3 := by
  dsimp only [fsMaskMassReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  have h : fsMassLoopReg.plan.cost ((p.1, 0, 0), (p.2.1, p.2.2)) ≤ 3 * p.1 + 1 :=
    countdown_charge_le_const_one fsMassFlag fsMassStep p.1 _
  omega

private theorem fsMaskMassFn_eq (n : ℕ) (mask piNum : List ℕ) :
    fsMaskMassFn (n, mask, piNum) =
      ∑ v : Fin n, if mask.getD v.val 0 = 1 then piNum.getD v.val 0 else 0 := by
  have hinv : ∀ rem v acc, v + rem = n →
      (Countdown.run fsMassFlag fsMassStep rem ((rem, v, acc), (mask, piNum))).1.2.2 =
        acc + ∑ j : Fin rem,
          if mask.getD (v + j.val) 0 = 1 then piNum.getD (v + j.val) 0 else 0 := by
    intro rem
    induction rem with
    | zero => intro v acc _; simp [Countdown.run]
    | succ rem ih =>
      intro v acc hsum
      simp only [Countdown.run, fsMassFlag, if_true]
      have hstep : fsMassStep ((rem + 1, v, acc), (mask, piNum)) =
          ((rem, v + 1, acc + if mask.getD v 0 = 1 then piNum.getD v 0 else 0), (mask, piNum)) := by
        unfold fsMassStep; simp
      rw [hstep, ih (v + 1) _ (by omega), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      have hcongr : (∑ x : Fin rem,
          if mask.getD (v + 1 + x.val) 0 = 1 then piNum.getD (v + 1 + x.val) 0 else 0) =
          ∑ x : Fin rem,
          if mask.getD (v + (x.val + 1)) 0 = 1 then piNum.getD (v + (x.val + 1)) 0 else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [Nat.add_assoc, Nat.add_comm 1 x.val]
      rw [hcongr]; omega
  unfold fsMaskMassFn Countdown.output fsMassRem
  simpa using hinv n 0 0 (by omega)

/-! ### 1.2 Flat Stream Parser & `FSGraphEnv` Builder -/

/-- Parsed flat input `((n, m, U, kappaNum, kappaDen, ellDen), (tails, heads, piNum, ellNum))`. -/
abbrev FSFlatIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

/-- Compiled graph environment:
`((n, m, ellDen, piTotal, kappaNum, kappaDen), (off, adj, heads, piNum, ellNum, truncMask))`. -/
abbrev FSGraphEnv :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

/-- Specification linking `env : FSGraphEnv` to `d : FarSetsRoundData` and `Γ : SimpleGraph (Fin d.n)`. -/
structure FSGraphEnvSpec (d : FarSetsRoundData) (env : FSGraphEnv) : Prop where
  n_eq : env.1.1 = d.n
  m_eq : env.1.2.1 = d.m
  ellDen_eq : env.1.2.2.1 = d.ellDen
  piTotal_eq : env.1.2.2.2.1 = d.piTotal
  kappaNum_eq : env.1.2.2.2.2.1 = d.kappaNum
  kappaDen_eq : env.1.2.2.2.2.2 = d.kappaDen
  csr : CSRSpec d.tail env.2.1 env.2.2.1
  heads_len : env.2.2.2.1.length = d.m
  heads_eq : ∀ e : Fin d.m, env.2.2.2.1.getD e.val 0 = (d.head e).val
  piNum_len : env.2.2.2.2.1.length = d.n
  piNum_eq : ∀ v : Fin d.n, env.2.2.2.2.1.getD v.val 0 = d.piNum v
  ellNum_len : env.2.2.2.2.2.1.length = d.n
  ellNum_eq : ∀ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 = d.ellNum v
  truncMask_len : env.2.2.2.2.2.2.length = d.m
  truncMask_eq : ∀ e : Fin d.m,
    env.2.2.2.2.2.2.getD e.val 0 =
      if 48 * d.ellNum (d.tail e) ≤ d.ellDen ∧ 48 * d.ellNum (d.head e) ≤ d.ellDen
      then 1 else 0

private abbrev FSParseP := (ℕ × ℕ) × List ℕ -- `((n, m), raw)`
private def fsParseTailWord (p : FSParseP) (e : ℕ) : ℕ := p.2.getD (10 + 3 * e + 1) 0
private def fsParseHeadWord (p : FSParseP) (e : ℕ) : ℕ := p.2.getD (10 + 3 * e + 2) 0
private def fsParsePiWord (p : FSParseP) (v : ℕ) : ℕ := p.2.getD (10 + 3 * p.1.2 + 1 + 3 * v + 1) 0
private def fsParseEllWord (p : FSParseP) (v : ℕ) : ℕ := p.2.getD (10 + 3 * p.1.2 + 1 + 3 * v + 2) 0

private def fsParseMWork (p : FSParseP) : ℕ := 3 * p.1.2 + 4
private instance : Growth fsParseMWork := by unfold fsParseMWork; infer_instance
private def fsParseNWork (p : FSParseP) : ℕ := 3 * p.1.1 + 4
private instance : Growth fsParseNWork := by unfold fsParseNWork; infer_instance

private noncomputable def fsParseTailReg :
    VerifiedRegion (fun p : FSParseP => (p, (List.range p.1.2).map (fsParseTailWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : FSParseP => p.1.2) fsParseTailWord,
    fsParseMWork, fill_cost (fun p : FSParseP => p.1.2) fsParseTailWord)

private noncomputable def fsParseHeadReg :
    VerifiedRegion (fun p : FSParseP => (p, (List.range p.1.2).map (fsParseHeadWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : FSParseP => p.1.2) fsParseHeadWord,
    fsParseMWork, fill_cost (fun p : FSParseP => p.1.2) fsParseHeadWord)

private noncomputable def fsParsePiReg :
    VerifiedRegion (fun p : FSParseP => (p, (List.range p.1.1).map (fsParsePiWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : FSParseP => p.1.1) fsParsePiWord,
    fsParseNWork, fill_cost (fun p : FSParseP => p.1.1) fsParsePiWord)

private noncomputable def fsParseEllReg :
    VerifiedRegion (fun p : FSParseP => (p, (List.range p.1.1).map (fsParseEllWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : FSParseP => p.1.1) fsParseEllWord,
    fsParseNWork, fill_cost (fun p : FSParseP => p.1.1) fsParseEllWord)

def parseFarSetsRound (raw : List ℕ) : FSFlatIn :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let U := raw.getD 5 0
  let kN := raw.getD 6 0
  let kD := raw.getD 7 0
  let eD := raw.getD 8 0
  let p : FSParseP := ((n, m), raw)
  let tails := (List.range m).map (fsParseTailWord p)
  let heads := (List.range m).map (fsParseHeadWord p)
  let piNum := (List.range n).map (fsParsePiWord p)
  let ellNum := (List.range n).map (fsParseEllWord p)
  ((n, m, U, kN, kD, eD), (tails, heads, piNum, ellNum))

noncomputable def parseFarSetsRoundRegion : VerifiedRegion parseFarSetsRound :=
  ((verified_moving_action (fun raw : List ℕ => (((raw.getD 3 0, raw.getD 4 0), raw) : FSParseP)))
    |>.thenDo fsParseTailReg
    |>.thenDo (fsParseHeadReg.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : (FSParseP × List ℕ) × List ℕ =>
      (z.1.1, (z.2, z.1.2))))
    |>.thenDo (fsParsePiReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action (fun z : (FSParseP × List ℕ) × (List ℕ × List ℕ) =>
      (z.1.1, (z.2.1, z.2.2, z.1.2))))
    |>.thenDo (fsParseEllReg.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action (fun z : (FSParseP × List ℕ) × (List ℕ × List ℕ × List ℕ) =>
      let raw := z.1.1.2
      ((raw.getD 3 0, raw.getD 4 0, raw.getD 5 0, raw.getD 6 0, raw.getD 7 0, raw.getD 8 0),
       (z.2.1, z.2.2.1, z.2.2.2, z.1.2))))).congr (fun _ => rfl)

theorem parseFarSetsRoundRegion_cost (raw : List ℕ) :
    parseFarSetsRoundRegion.plan.cost raw ≤ 6 * raw.getD 3 0 + 6 * raw.getD 4 0 + 25 := by
  dsimp only [parseFarSetsRoundRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set p : FSParseP := ((raw.getD 3 0, raw.getD 4 0), raw)
  change ((((((1 + fsParseMWork p) + fsParseMWork p) + 1) + fsParseNWork p) + 1) +
    fsParseNWork p) + 1 ≤ _
  dsimp only [fsParseMWork, fsParseNWork, p]
  omega

theorem fs_code_encode_sections (secs : List (List (List ℕ))) :
    Formalgo.Code.encode (Value := ℕ) secs =
      secs.length :: secs.flatMap fun s =>
        s.length :: s.flatMap fun r => r.length :: r := by
  have hrow : ∀ r : List ℕ, Formalgo.Code.encode (Value := ℕ) r = r.length :: r := by
    intro r
    change r.length :: r.flatMap (Formalgo.Code.encode (Value := ℕ)) = r.length :: r
    congr 1
    induction r with
    | nil => rfl
    | cons a t ih =>
      change [a] ++ t.flatMap (Formalgo.Code.encode (Value := ℕ)) = a :: t
      simp [ih]
  change secs.length :: secs.flatMap (Formalgo.Code.encode (Value := ℕ)) = _
  congr 1
  refine List.flatMap_congr fun s _ => ?_
  change s.length :: s.flatMap (Formalgo.Code.encode (Value := ℕ)) = _
  congr 1
  exact List.flatMap_congr fun r _ => hrow r

theorem fs_flatMap_pair_len {k : ℕ} (f g : Fin k → ℕ) :
    ((List.ofFn fun i : Fin k => [f i, g i]).flatMap fun r => r.length :: r).length = 3 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append]
    simp only [List.length_cons, List.length_nil]
    have := ih (fun i => f i.succ) (fun i => g i.succ)
    omega

theorem fs_flatMap_pair_getD {k : ℕ} (f g : Fin k → ℕ) (i : Fin k) :
    ((List.ofFn fun j : Fin k => [f j, g j]).flatMap fun r => r.length :: r).getD (3 * i.val + 1) 0 = f i ∧
    ((List.ofFn fun j : Fin k => [f j, g j]).flatMap fun r => r.length :: r).getD (3 * i.val + 2) 0 = g i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      have h1 : 3 * j.succ.val + 1 = (3 * j.val + 1) + 3 := by simp; omega
      have h2 : 3 * j.succ.val + 2 = (3 * j.val + 2) + 3 := by simp; omega
      rw [h1, h2]
      exact ih (fun u => f u.succ) (fun u => g u.succ) j

theorem parseFarSetsRound_eq (d : FarSetsRoundData) :
    parseFarSetsRound (Formalgo.Code.encode (Value := ℕ) d.sections) =
      ((d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen),
       (List.ofFn fun e => (d.tail e).val,
        List.ofFn fun e => (d.head e).val,
        List.ofFn d.piNum,
        List.ofFn d.ellNum)) := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set sE := (List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val]).flatMap fun r => r.length :: r
  set sV := (List.ofFn fun v : Fin d.n => [d.piNum v, d.ellNum v]).flatMap fun r => r.length :: r
  have hlenE : sE.length = 3 * d.m := fs_flatMap_pair_len (fun e => (d.tail e).val) (fun e => (d.head e).val)
  have hlenV : sV.length = 3 * d.n := fs_flatMap_pair_len d.piNum d.ellNum
  have hraw : raw = [3, 1, 6, d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen, d.m] ++
      sE ++ [d.n] ++ sV := by
    dsimp only [raw, sE, sV]
    rw [fs_code_encode_sections]
    unfold FarSetsRoundData.sections
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  have hhdr : raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.U ∧
      raw.getD 6 0 = d.kappaNum ∧ raw.getD 7 0 = d.kappaDen ∧ raw.getD 8 0 = d.ellDen := by
    rw [hraw]; simp
  set p : FSParseP := ((d.n, d.m), raw)
  have hpre_len : ([3, 1, 6, d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen, d.m] : List ℕ).length = 10 := rfl
  have htail : (List.range d.m).map (fsParseTailWord p) = List.ofFn fun e => (d.tail e).val := by
    apply List.ext_getElem (by simp)
    intro e he _
    have hel : e < d.m := by simpa using he
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fsParseTailWord, p]
    rw [hraw, List.append_assoc, List.append_assoc,
        List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenV]; omega),
        List.getElem_append_right (by rw [hpre_len]; omega),
        List.getElem_append_left (by rw [hpre_len, hlenE]; omega)]
    have hidx : 10 + 3 * e + 1 - ([3, 1, 6, d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen, d.m] : List ℕ).length =
        3 * e + 1 := by rw [hpre_len]; omega
    simp only [hidx]
    rw [← List.getD_eq_getElem sE 0 (by rw [hlenE]; omega)]
    exact (fs_flatMap_pair_getD (fun i => (d.tail i).val) (fun i => (d.head i).val) ⟨e, hel⟩).1
  have hhead : (List.range d.m).map (fsParseHeadWord p) = List.ofFn fun e => (d.head e).val := by
    apply List.ext_getElem (by simp)
    intro e he _
    have hel : e < d.m := by simpa using he
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fsParseHeadWord, p]
    rw [hraw, List.append_assoc, List.append_assoc,
        List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenV]; omega),
        List.getElem_append_right (by rw [hpre_len]; omega),
        List.getElem_append_left (by rw [hpre_len, hlenE]; omega)]
    have hidx : 10 + 3 * e + 2 - ([3, 1, 6, d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen, d.m] : List ℕ).length =
        3 * e + 2 := by rw [hpre_len]; omega
    simp only [hidx]
    rw [← List.getD_eq_getElem sE 0 (by rw [hlenE]; omega)]
    exact (fs_flatMap_pair_getD (fun i => (d.tail i).val) (fun i => (d.head i).val) ⟨e, hel⟩).2
  have hpreV_len : (([3, 1, 6, d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen, d.m] ++ sE ++ [d.n]) : List ℕ).length =
      10 + 3 * d.m + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hlenE]
  have hpi : (List.range d.n).map (fsParsePiWord p) = List.ofFn d.piNum := by
    apply List.ext_getElem (by simp)
    intro v hv _
    have hvl : v < d.n := by simpa using hv
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fsParsePiWord, p]
    rw [hraw,
        List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenV]; omega),
        List.getElem_append_right (by rw [hpreV_len]; omega)]
    have hidx : 10 + 3 * d.m + 1 + 3 * v + 1 -
        ([3, 1, 6, d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen, d.m] ++ sE ++ [d.n]).length =
        3 * v + 1 := by rw [hpreV_len]; omega
    simp only [hidx]
    rw [← List.getD_eq_getElem sV 0 (by rw [hlenV]; omega)]
    exact (fs_flatMap_pair_getD d.piNum d.ellNum ⟨v, hvl⟩).1
  have hell : (List.range d.n).map (fsParseEllWord p) = List.ofFn d.ellNum := by
    apply List.ext_getElem (by simp)
    intro v hv _
    have hvl : v < d.n := by simpa using hv
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fsParseEllWord, p]
    rw [hraw,
        List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenV]; omega),
        List.getElem_append_right (by rw [hpreV_len]; omega)]
    have hidx : 10 + 3 * d.m + 1 + 3 * v + 2 -
        ([3, 1, 6, d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen, d.m] ++ sE ++ [d.n]).length =
        3 * v + 2 := by rw [hpreV_len]; omega
    simp only [hidx]
    rw [← List.getD_eq_getElem sV 0 (by rw [hlenV]; omega)]
    exact (fs_flatMap_pair_getD d.piNum d.ellNum ⟨v, hvl⟩).2
  unfold parseFarSetsRound
  dsimp only
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2]
  exact congrArg (fun q => ((d.n, d.m, d.U, d.kappaNum, d.kappaDen, d.ellDen), q))
    (Prod.ext htail (Prod.ext hhead (Prod.ext hpi hell)))

/-- Build `truncMask` (`1` iff `48 * ell[tail e] ≤ ellDen ∧ 48 * ell[head e] ≤ ellDen`) in `O(m)`. -/
private def fsTruncWord (p : (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) (e : ℕ) : ℕ :=
  let ellDen := p.1.2
  let tails := p.2.1; let heads := p.2.2.1; let ellNum := p.2.2.2
  let u := tails.getD e 0; let v := heads.getD e 0
  if 48 * ellNum.getD u 0 ≤ ellDen ∧ 48 * ellNum.getD v 0 ≤ ellDen then 1 else 0

private def fsTruncWork (p : (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) : ℕ := 3 * p.1.1 + 4
private instance : Growth fsTruncWork := by unfold fsTruncWork; infer_instance

private noncomputable def fsTruncFillReg :
    VerifiedRegion (fun p : (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) =>
      (p, (List.range p.1.1).map (fsTruncWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) => p.1.1) fsTruncWord,
    fsTruncWork, fill_cost (fun p : (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) => p.1.1) fsTruncWord)

/-- Sum of `piNum` over `Fin n` via `fsMassLoopReg` with an all-1 mask (or direct `Countdown`). -/
private abbrev FSPiSumState := (ℕ × ℕ × ℕ) × List ℕ
private def fsPiSumRem (s : FSPiSumState) : ℕ := s.1.1
private def fsPiSumFlag (_ : FSPiSumState) : ℕ := 0
private def fsPiSumStep (s : FSPiSumState) : FSPiSumState :=
  ((s.1.1 - 1, s.1.2.1 + 1, s.1.2.2 + s.2.getD s.1.2.1 0), s.2)
private noncomputable def fsPiSumStepReg : VerifiedRegion fsPiSumStep := verified_action(fsPiSumStep)
private noncomputable def fsPiSumProbe : CheckedProbe (Countdown.more fsPiSumRem fsPiSumFlag) :=
  compile_checked_probe(Countdown.more fsPiSumRem fsPiSumFlag)
private def fsPiSumBound : IterationBound (Kernel.call fsPiSumStep fsPiSumStepReg.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
    SizeOK (m * (k + 1) + m) s.1.2.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h122.widen (by nlinarith), h2⟩
  step := by
    intro m k s y j ⟨hm, hrem, hv, hacc, hpi⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hrv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hav := SizeOK.nat_iff.mp hacc
    have hpv := sizeOK_getD_lt hpi hm s.1.2.1
    unfold fsPiSumStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by nlinarith), hpi⟩
  fits := by
    intro m k s _ ⟨_, hrem, hv, hacc, hpi⟩
    change SizeOK (m * (k + 1) + m + k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by nlinarith),
        SizeOK.pair_iff.mpr ⟨hv.widen (by nlinarith), hacc.widen (by omega)⟩⟩,
       hpi.widen (by nlinarith)⟩
private instance : Growth fsPiSumRem := by unfold fsPiSumRem; infer_instance
private noncomputable def fsPiSumLoopReg :
    VerifiedRegion (Countdown.output fsPiSumRem fsPiSumFlag fsPiSumStep) :=
  VerifiedRegion.countdown fsPiSumRem fsPiSumFlag fsPiSumStep fsPiSumStepReg fsPiSumProbe
    (fun _ _ => rfl) fsPiSumBound

private theorem fsPiSum_eq (n : ℕ) (piNum : List ℕ) :
    (Countdown.output fsPiSumRem fsPiSumFlag fsPiSumStep ((n, 0, 0), piNum)).1.2.2 =
      ∑ v : Fin n, piNum.getD v.val 0 := by
  have hinv : ∀ rem v acc, v + rem = n →
      (Countdown.run fsPiSumFlag fsPiSumStep rem ((rem, v, acc), piNum)).1.2.2 =
        acc + ∑ j : Fin rem, piNum.getD (v + j.val) 0 := by
    intro rem
    induction rem with
    | zero => intro v acc _; simp [Countdown.run]
    | succ rem ih =>
      intro v acc hsum
      simp only [Countdown.run, fsPiSumFlag, if_true]
      have hstep : fsPiSumStep ((rem + 1, v, acc), piNum) =
          ((rem, v + 1, acc + piNum.getD v 0), piNum) := by
        unfold fsPiSumStep; simp
      rw [hstep, ih (v + 1) _ (by omega), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      have hcongr : (∑ x : Fin rem, piNum.getD (v + 1 + x.val) 0) =
          ∑ x : Fin rem, piNum.getD (v + (x.val + 1)) 0 :=
        Finset.sum_congr rfl fun x _ => by rw [Nat.add_assoc, Nat.add_comm 1 x.val]
      rw [hcongr]; omega
  unfold Countdown.output fsPiSumRem
  simpa using hinv n 0 0 (by omega)

private theorem fsPiSum_snd_eq (rem v acc : ℕ) (piNum : List ℕ) :
    (Countdown.run fsPiSumFlag fsPiSumStep rem ((rem, v, acc), piNum)).2 = piNum := by
  induction rem generalizing v acc with
  | zero => rfl
  | succ rem ih =>
    simp only [Countdown.run, fsPiSumFlag, if_true]
    exact ih (v + 1) (acc + piNum.getD v 0)

def buildFSGraphEnv (x : FSFlatIn) : FSGraphEnv :=
  let n := x.1.1; let m := x.1.2.1; let kN := x.1.2.2.2.1; let kD := x.1.2.2.2.2.1
  let eD := x.1.2.2.2.2.2
  let tails := x.2.1; let heads := x.2.2.1; let piNum := x.2.2.2.1; let ellNum := x.2.2.2.2
  let piTot := (Countdown.output fsPiSumRem fsPiSumFlag fsPiSumStep ((n, 0, 0), piNum)).1.2.2
  let truncMask := (List.range m).map (fsTruncWord ((m, eD), (tails, heads, ellNum)))
  let csr := buildFlatCSR ((n, m), tails)
  ((n, m, eD, piTot, kN, kD), (csr.1, csr.2, heads, piNum, ellNum, truncMask))

noncomputable def buildFSGraphEnvRegion : VerifiedRegion buildFSGraphEnv :=
  ((verified_moving_action (fun x : FSFlatIn =>
        ((((x.1.1, 0, 0), x.2.2.2.1) : FSPiSumState),
          ((x.1.1, x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2),
           (x.2.1, x.2.2.1, x.2.2.2.2)))))
      |>.thenDo (fsPiSumLoopReg.first
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun z : FSPiSumState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) =>
          (((z.2.1.2.1, z.2.1.2.2.2.2), (z.2.2.1, z.2.2.2.1, z.2.2.2.2)),
           ((z.2.1.1, z.1.1.2.2, z.2.1.2.2.1, z.2.1.2.2.2.1), z.1.2))))
      |>.thenDo (fsTruncFillReg.first ((ℕ × ℕ × ℕ × ℕ) × List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : (((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × List ℕ) × ((ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
          (((z.2.1.1, z.1.1.1.1), z.1.1.2.1),
           ((z.2.1.1, z.1.1.1.1, z.1.1.1.2, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2),
            (z.1.1.2.2.1, z.2.2, z.1.1.2.2.2, z.1.2)))))
      |>.thenDo (buildFlatCSRRegion.first
        ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun z : (List ℕ × List ℕ) ×
            ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) =>
          (z.2.1, (z.1.1, z.1.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2))))).congr
    (fun x => by
      dsimp only [buildFSGraphEnv, Countdown.output, fsPiSumRem]
      rw [fsPiSum_snd_eq])

theorem buildFSGraphEnvRegion_cost (x : FSFlatIn) :
    buildFSGraphEnvRegion.plan.cost x ≤ 29 * x.1.1 + 19 * x.1.2.1 + 55 := by
  dsimp only [buildFSGraphEnvRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 : fsPiSumLoopReg.plan.cost ((x.1.1, 0, 0), x.2.2.2.1) ≤ 3 * x.1.1 + 1 :=
    countdown_charge_le_const_one fsPiSumFlag fsPiSumStep x.1.1 _
  have h3 := buildFlatCSRRegion_cost ((x.1.1, x.1.2.1), x.2.1)
  dsimp only at h3
  change (((((1 + fsPiSumLoopReg.plan.cost ((x.1.1, 0, 0), x.2.2.2.1)) + 1) +
    fsTruncWork ((x.1.2.1, x.1.2.2.2.2.2), (x.2.1, x.2.2.1, x.2.2.2.2))) + 1) +
    buildFlatCSRRegion.plan.cost ((x.1.1, x.1.2.1), x.2.1)) + 1 ≤ _
  dsimp only [fsTruncWork]
  omega

theorem buildFSGraphEnv_spec (d : FarSetsRoundData) :
    FSGraphEnvSpec d (buildFSGraphEnv (parseFarSetsRound (Formalgo.Code.encode (Value := ℕ) d.sections))) := by
  rw [parseFarSetsRound_eq]
  unfold buildFSGraphEnv
  dsimp only
  have htail_eq : ∀ e : Fin d.m, (List.ofFn fun i => (d.tail i).val).getD e.val 0 = (d.tail e).val := by
    intro e
    simp [List.getD_eq_getElem?_getD, e.isLt]
  have hhead_eq : ∀ e : Fin d.m, (List.ofFn fun i => (d.head i).val).getD e.val 0 = (d.head e).val := by
    intro e
    simp [List.getD_eq_getElem?_getD, e.isLt]
  have hpi_eq : ∀ v : Fin d.n, (List.ofFn d.piNum).getD v.val 0 = d.piNum v := by
    intro v
    simp [List.getD_eq_getElem?_getD, v.isLt]
  have hell_eq : ∀ v : Fin d.n, (List.ofFn d.ellNum).getD v.val 0 = d.ellNum v := by
    intro v
    simp [List.getD_eq_getElem?_getD, v.isLt]
  have hpiTot : (Countdown.output fsPiSumRem fsPiSumFlag fsPiSumStep ((d.n, 0, 0), List.ofFn d.piNum)).1.2.2 =
      d.piTotal := by
    rw [fsPiSum_eq]
    exact Finset.sum_congr rfl fun v _ => hpi_eq v
  refine ⟨rfl, rfl, rfl, hpiTot, rfl, rfl,
    buildFlatCSR_spec _ d.tail htail_eq,
    by simp, hhead_eq, by simp, hpi_eq, by simp, hell_eq, by simp, fun e => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_map, List.getElem_range]
  unfold fsTruncWord; dsimp only
  rw [htail_eq e, hhead_eq e, hell_eq (d.tail e), hell_eq (d.head e)]

/-! ## Section 2: Compiled `O((n + m) log(n + m))` Multi-Source Dijkstra (`msDijkstraRegion`) -/

/-! ### 2.1 Seeding Pass & 4-Mode Binary Min-Heap State Machine -/

/-- State of Dijkstra seeding pass: `((rem, v, hSz, infVal), (srcMask, dist, hKey, hVal))`. -/
private abbrev DijkSeedState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private def dijkSeedRem (s : DijkSeedState) : ℕ := s.1.1
private def dijkSeedFlag (_ : DijkSeedState) : ℕ := 0

private def dijkSeedStep (s : DijkSeedState) : DijkSeedState :=
  let rem := s.1.1; let v := s.1.2.1; let hSz := s.1.2.2.1; let infVal := s.1.2.2.2
  let src := s.2.1; let dist := s.2.2.1; let hKey := s.2.2.2.1; let hVal := s.2.2.2.2
  if src.getD v 0 = 1 then
    let hSz' := hSz + 1
    ((rem - 1, v + 1, hSz', infVal),
     (src, dist.set v 0, hKey.set hSz' 0, hVal.set hSz' v))
  else
    ((rem - 1, v + 1, hSz, infVal), (src, dist, hKey, hVal))

private noncomputable def dijkSeedStepReg : VerifiedRegion dijkSeedStep :=
  verified_action(dijkSeedStep)

private noncomputable def dijkSeedProbe : CheckedProbe (Countdown.more dijkSeedRem dijkSeedFlag) :=
  compile_checked_probe(Countdown.more dijkSeedRem dijkSeedFlag)

private def dijkSeedBound : IterationBound (Kernel.call dijkSeedStep dijkSeedStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧
      SizeOK m s.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h1222, h21, h221, h2221, h2222.widen (by omega)⟩
  step := by
    intro m k s y j ⟨hm, hrem, hv, hhSz, hinf, hsrc, hdist, hhKey, hhVal⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hrv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hhsv := SizeOK.nat_iff.mp hhSz
    unfold dijkSeedStep; dsimp only
    by_cases hcond : s.2.1.getD s.1.2.1 0 = 1
    · rw [if_pos hcond]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hinf, hsrc,
        SizeOK.rowSet hdist (SizeOK.nat_iff.mpr hm),
        SizeOK.rowSet hhKey (SizeOK.nat_iff.mpr hm),
        SizeOK.rowSet (hhVal.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · rw [if_neg hcond]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hhSz.widen (by omega), hinf, hsrc, hdist, hhKey, hhVal.widen (by omega)⟩
  fits := by
    intro m k s _ ⟨_, hrem, hv, hhSz, hinf, hsrc, hdist, hhKey, hhVal⟩
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hhSz.widen (by omega), hinf.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hsrc.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hdist.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hhKey.widen (by omega), hhVal.widen (by omega)⟩⟩⟩⟩

private instance : Growth dijkSeedRem := by unfold dijkSeedRem; infer_instance

private noncomputable def dijkSeedLoopReg :
    VerifiedRegion (Countdown.output dijkSeedRem dijkSeedFlag dijkSeedStep) :=
  VerifiedRegion.countdown dijkSeedRem dijkSeedFlag dijkSeedStep dijkSeedStepReg dijkSeedProbe
    (fun s _ => by unfold dijkSeedRem dijkSeedStep; dsimp only; split_ifs <;> rfl) dijkSeedBound

/-- State of the 4-mode binary min-heap Dijkstra loop:
`(((rem, mode, hSz, idx), (u, du, curE, endE), (infVal, useTrunc)),`
` ((off, adj, heads, ellNum, truncMask), (dist, settled, hKey, hVal)))` -/
private abbrev DijkScalars :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)

private abbrev DijkArrays :=
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private abbrev DijkState := DijkScalars × DijkArrays

private def dijkRem (s : DijkState) : ℕ := s.1.1.1

private def dijkFlag (s : DijkState) : ℕ :=
  if s.1.1.2.1 = 0 ∧ s.1.1.2.2.1 = 0 then 1 else 0

private def dijkStep (s : DijkState) : DijkState :=
  let rem := s.1.1.1
  let mode := s.1.1.2.1
  let hSz := s.1.1.2.2.1
  let idx := s.1.1.2.2.2
  let u := s.1.2.1.1
  let du := s.1.2.1.2.1
  let curE := s.1.2.1.2.2.1
  let endE := s.1.2.1.2.2.2
  let infVal := s.1.2.2.1
  let useTrunc := s.1.2.2.2
  let off := s.2.1.1
  let adj := s.2.1.2.1
  let heads := s.2.1.2.2.1
  let ellNum := s.2.1.2.2.2.1
  let truncMask := s.2.1.2.2.2.2
  let dist := s.2.2.1
  let settled := s.2.2.2.1
  let hKey := s.2.2.2.2.1
  let hVal := s.2.2.2.2.2
  if mode = 0 then
    -- Pop root `(hKey[1], hVal[1])` and move last element `hSz` to index `1`.
    let du' := hKey.getD 1 0
    let u' := hVal.getD 1 0
    let lastK := hKey.getD hSz 0
    let lastV := hVal.getD hSz 0
    let hSz' := hSz - 1
    (((rem - 1, 1, hSz', 1), (u', du', curE, endE), (infVal, useTrunc)),
     ((off, adj, heads, ellNum, truncMask),
      (dist, settled, hKey.set 1 lastK, hVal.set 1 lastV)))
  else if mode = 1 then
    -- Sift down from `idx` inside `1..hSz`.
    let l := 2 * idx
    let r := l + 1
    let kIdx := hKey.getD idx 0
    let kL := hKey.getD l 0
    let kR := hKey.getD r 0
    let best1 := if l ≤ hSz ∧ kL < kIdx then l else idx
    let kBest1 := if l ≤ hSz ∧ kL < kIdx then kL else kIdx
    let best := if r ≤ hSz ∧ kR < kBest1 then r else best1
    if best ≠ idx then
      let kB := hKey.getD best 0
      let vIdx := hVal.getD idx 0
      let vB := hVal.getD best 0
      (((rem - 1, 1, hSz, best), (u, du, curE, endE), (infVal, useTrunc)),
       ((off, adj, heads, ellNum, truncMask),
        (dist, settled,
         (hKey.set idx kB).set best kIdx,
         (hVal.set idx vB).set best vIdx)))
    else if settled.getD u 0 = 0 ∧ du < infVal then
      let c0 := off.getD u 0
      let e0 := off.getD (u + 1) 0
      (((rem - 1, 2, hSz, 1), (u, du, c0, e0), (infVal, useTrunc)),
       ((off, adj, heads, ellNum, truncMask),
        (dist, settled.set u 1, hKey, hVal)))
    else
      (((rem - 1, 0, hSz, 1), (u, du, curE, endE), (infVal, useTrunc)),
       ((off, adj, heads, ellNum, truncMask),
        (dist, settled, hKey, hVal)))
  else if mode = 2 then
    -- Relax next edge of `u`.
    if curE < endE then
      let e := adj.getD curE 0
      let w := heads.getD e 0
      let active := if useTrunc = 0 then 1 else truncMask.getD e 0
      if active = 1 ∧ settled.getD w 0 = 0 then
        let nd := du + ellNum.getD u 0 + ellNum.getD w 0
        if nd < dist.getD w 0 then
          let hSz' := hSz + 1
          (((rem - 1, 3, hSz', hSz'), (u, du, curE + 1, endE), (infVal, useTrunc)),
           ((off, adj, heads, ellNum, truncMask),
            (dist.set w nd, settled, hKey.set hSz' nd, hVal.set hSz' w)))
        else
          (((rem - 1, 2, hSz, 1), (u, du, curE + 1, endE), (infVal, useTrunc)),
           ((off, adj, heads, ellNum, truncMask), (dist, settled, hKey, hVal)))
      else
        (((rem - 1, 2, hSz, 1), (u, du, curE + 1, endE), (infVal, useTrunc)),
         ((off, adj, heads, ellNum, truncMask), (dist, settled, hKey, hVal)))
    else
      (((rem - 1, 0, hSz, 1), (u, du, curE, endE), (infVal, useTrunc)),
       ((off, adj, heads, ellNum, truncMask), (dist, settled, hKey, hVal)))
  else
    -- `mode = 3`: sift up from `idx`.
    let par := idx / 2
    let kIdx := hKey.getD idx 0
    let kPar := hKey.getD par 0
    if 1 < idx ∧ kIdx < kPar then
      let vIdx := hVal.getD idx 0
      let vPar := hVal.getD par 0
      (((rem - 1, 3, hSz, par), (u, du, curE, endE), (infVal, useTrunc)),
       ((off, adj, heads, ellNum, truncMask),
        (dist, settled,
         (hKey.set idx kPar).set par kIdx,
         (hVal.set idx vPar).set par vIdx)))
    else
      (((rem - 1, 2, hSz, 1), (u, du, curE, endE), (infVal, useTrunc)),
       ((off, adj, heads, ellNum, truncMask), (dist, settled, hKey, hVal)))

private noncomputable def dijkStepReg : VerifiedRegion dijkStep :=
  verified_action(dijkStep)

private noncomputable def dijkProbe : CheckedProbe (Countdown.more dijkRem dijkFlag) :=
  compile_checked_probe(Countdown.more dijkRem dijkFlag)

/-- Linear-affine polynomial `Envelope` (`5 * m + 4 * i`) guaranteeing `≥ m + 4` even at `i = 0`
whenever `0 < m`. -/
private def fsLinEnv : Envelope where
  eval m i := 5 * m + 4 * i
  mono hm hi := by omega
  covers _ _ := by omega
  small := by
    intro A _ f g hf hg
    letI := hf; letI := hg
    have h1 : Growth (fun x => 5 * f x) := by
      have : (fun x => 5 * f x) = (fun x => f x + (f x + (f x + (f x + f x)))) := by
        funext x; omega
      rw [this]; infer_instance
    have h2 : Growth (fun x => 4 * g x) := by
      have : (fun x => 4 * g x) = (fun x => g x + (g x + (g x + g x))) := by
        funext x; omega
      rw [this]; infer_instance
    exact Growth.add

private def dijkBound : IterationBound (Kernel.call dijkStep dijkStepReg.plan.cost) where
  cap := fsLinEnv
  inv m k s :=
    0 < m ∧
    SizeOK (m + k) s.1.1.1 ∧
    SizeOK (m + 4) s.1.1.2.1 ∧
    SizeOK (m + k) s.1.1.2.2.1 ∧
    SizeOK (m + 2 * k + 2) s.1.1.2.2.2 ∧
    SizeOK m s.1.2.1.1 ∧
    SizeOK m s.1.2.1.2.1 ∧
    SizeOK (m + k) s.1.2.1.2.2.1 ∧
    SizeOK m s.1.2.1.2.2.2 ∧
    SizeOK m s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2 ∧
    SizeOK m s.2.1 ∧
    SizeOK m s.2.2.1 ∧
    SizeOK (m + 2) s.2.2.2.1 ∧
    SizeOK m s.2.2.2.2.1 ∧
    SizeOK m s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h111, h112⟩ := SizeOK.pair_iff.mp h11
    obtain ⟨h1121, h1122⟩ := SizeOK.pair_iff.mp h112
    obtain ⟨h11221, h11222⟩ := SizeOK.pair_iff.mp h1122
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1211, h1212⟩ := SizeOK.pair_iff.mp h121
    obtain ⟨h12121, h12122⟩ := SizeOK.pair_iff.mp h1212
    obtain ⟨h121221, h121222⟩ := SizeOK.pair_iff.mp h12122
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h111; omega
    exact ⟨hm, h111.widen (by omega), h1121.widen (by omega), h11221.widen (by omega),
      h11222.widen (by omega), h1211, h12121, h121221.widen (by omega), h121222,
      h1221, h1222, h21, h221, h2221.widen (by omega), h22221, h22222⟩
  step := by
    intro m k s y j hst hrun
    rcases hrun with ⟨rfl, _⟩
    obtain ⟨hm, hrem, hmode, hhSz, hidx, hu, hdu, hcurE, hendE, hinf, hut,
      harr, hdist, hset, hhKey, hhVal⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hhsv := SizeOK.nat_iff.mp hhSz
    have hidxv := SizeOK.nat_iff.mp hidx
    have hcev := SizeOK.nat_iff.mp hcurE
    have hoff := (SizeOK.pair_iff.mp harr).1
    have hheads := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp harr).2).2).1
    unfold dijkStep; dsimp only
    by_cases h0 : s.1.1.2.1 = 0
    · rw [if_pos h0]; dsimp only
      have hk1 := sizeOK_getD_lt hhKey hm 1
      have hv1 := sizeOK_getD_lt hhVal hm 1
      have hkl := sizeOK_getD_lt hhKey hm s.1.1.2.2.1
      have hvl := sizeOK_getD_lt hhVal hm s.1.1.2.2.1
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr hv1, SizeOK.nat_iff.mpr hk1,
        hcurE.widen (by omega), hendE, hinf, hut, harr, hdist, hset,
        SizeOK.rowSet hhKey (SizeOK.nat_iff.mpr hkl),
        SizeOK.rowSet hhVal (SizeOK.nat_iff.mpr hvl)⟩
    · rw [if_neg h0]
      by_cases h1 : s.1.1.2.1 = 1
      · rw [if_pos h1]
        set l := 2 * s.1.1.2.2.2
        set r := l + 1
        set kIdx := s.2.2.2.2.1.getD s.1.1.2.2.2 0
        set kL := s.2.2.2.2.1.getD l 0
        set kR := s.2.2.2.2.1.getD r 0
        set best1 := if l ≤ s.1.1.2.2.1 ∧ kL < kIdx then l else s.1.1.2.2.2
        set kBest1 := if l ≤ s.1.1.2.2.1 ∧ kL < kIdx then kL else kIdx
        set best := if r ≤ s.1.1.2.2.1 ∧ kR < kBest1 then r else best1
        by_cases hbest : best ≠ s.1.1.2.2.2
        · rw [if_pos hbest]; dsimp only
          have hbest_lt : best < m + 2 * (k + 1) + 2 := by
            dsimp only [best, best1, r, l]; split_ifs <;> omega
          have hkIdx := sizeOK_getD_lt hhKey hm s.1.1.2.2.2
          have hkB := sizeOK_getD_lt hhKey hm best
          have hvIdx := sizeOK_getD_lt hhVal hm s.1.1.2.2.2
          have hvB := sizeOK_getD_lt hhVal hm best
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
            hhSz.widen (by omega), SizeOK.nat_iff.mpr hbest_lt,
            hu, hdu, hcurE.widen (by omega), hendE, hinf, hut, harr, hdist, hset,
            SizeOK.rowSet (SizeOK.rowSet hhKey (SizeOK.nat_iff.mpr hkB)) (SizeOK.nat_iff.mpr hkIdx),
            SizeOK.rowSet (SizeOK.rowSet hhVal (SizeOK.nat_iff.mpr hvB)) (SizeOK.nat_iff.mpr hvIdx)⟩
        · rw [if_neg hbest]
          by_cases hset0 : s.2.2.2.1.getD s.1.2.1.1 0 = 0 ∧ s.1.2.1.2.1 < s.1.2.2.1
          · rw [if_pos hset0]; dsimp only
            have hc0 := sizeOK_getD_lt hoff hm s.1.2.1.1
            have he0 := sizeOK_getD_lt hoff hm (s.1.2.1.1 + 1)
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              hhSz.widen (by omega), SizeOK.nat_iff.mpr (by omega),
              hu, hdu, (SizeOK.nat_iff.mpr hc0).widen (by omega), SizeOK.nat_iff.mpr he0,
              hinf, hut, harr, hdist, SizeOK.rowSet hset (SizeOK.nat_iff.mpr (by omega)), hhKey, hhVal⟩
          · rw [if_neg hset0]; dsimp only
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              hhSz.widen (by omega), SizeOK.nat_iff.mpr (by omega),
              hu, hdu, hcurE.widen (by omega), hendE, hinf, hut, harr, hdist, hset, hhKey, hhVal⟩
      · rw [if_neg h1]
        by_cases h2 : s.1.1.2.1 = 2
        · rw [if_pos h2]
          by_cases hce : s.1.2.1.2.2.1 < s.1.2.1.2.2.2
          · rw [if_pos hce]
            set e := s.2.1.2.1.getD s.1.2.1.2.2.1 0
            set w := s.2.1.2.2.1.getD e 0
            set active := if s.1.2.2.2 = 0 then 1 else s.2.1.2.2.2.2.getD e 0
            by_cases hact : active = 1 ∧ s.2.2.2.1.getD w 0 = 0
            · rw [if_pos hact]
              set nd := s.1.2.1.2.1 + s.2.1.2.2.2.1.getD s.1.2.1.1 0 + s.2.1.2.2.2.1.getD w 0
              by_cases hnd : nd < s.2.2.1.getD w 0
              · rw [if_pos hnd]; dsimp only
                have hw := sizeOK_getD_lt hheads hm e
                have hdw := sizeOK_getD_lt hdist hm w
                have hnd_lt : nd < m := by omega
                exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                  SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                  hu, hdu, SizeOK.nat_iff.mpr (by omega), hendE, hinf, hut, harr,
                  SizeOK.rowSet hdist (SizeOK.nat_iff.mpr hnd_lt), hset,
                  SizeOK.rowSet hhKey (SizeOK.nat_iff.mpr hnd_lt),
                  SizeOK.rowSet hhVal (SizeOK.nat_iff.mpr hw)⟩
              · rw [if_neg hnd]; dsimp only
                exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                  hhSz.widen (by omega), SizeOK.nat_iff.mpr (by omega),
                  hu, hdu, SizeOK.nat_iff.mpr (by omega), hendE, hinf, hut, harr, hdist, hset, hhKey, hhVal⟩
            · rw [if_neg hact]; dsimp only
              exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                hhSz.widen (by omega), SizeOK.nat_iff.mpr (by omega),
                hu, hdu, SizeOK.nat_iff.mpr (by omega), hendE, hinf, hut, harr, hdist, hset, hhKey, hhVal⟩
          · rw [if_neg hce]; dsimp only
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              hhSz.widen (by omega), SizeOK.nat_iff.mpr (by omega),
              hu, hdu, hcurE.widen (by omega), hendE, hinf, hut, harr, hdist, hset, hhKey, hhVal⟩
        · rw [if_neg h2]
          by_cases hup : 1 < s.1.1.2.2.2 ∧
              s.2.2.2.2.1.getD s.1.1.2.2.2 0 < s.2.2.2.2.1.getD (s.1.1.2.2.2 / 2) 0
          · rw [if_pos hup]; dsimp only
            have hkIdx := sizeOK_getD_lt hhKey hm s.1.1.2.2.2
            have hkPar := sizeOK_getD_lt hhKey hm (s.1.1.2.2.2 / 2)
            have hvIdx := sizeOK_getD_lt hhVal hm s.1.1.2.2.2
            have hvPar := sizeOK_getD_lt hhVal hm (s.1.1.2.2.2 / 2)
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              hhSz.widen (by omega), SizeOK.nat_iff.mpr (by omega),
              hu, hdu, hcurE.widen (by omega), hendE, hinf, hut, harr, hdist, hset,
              SizeOK.rowSet (SizeOK.rowSet hhKey (SizeOK.nat_iff.mpr hkPar)) (SizeOK.nat_iff.mpr hkIdx),
              SizeOK.rowSet (SizeOK.rowSet hhVal (SizeOK.nat_iff.mpr hvPar)) (SizeOK.nat_iff.mpr hvIdx)⟩
          · rw [if_neg hup]; dsimp only
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              hhSz.widen (by omega), SizeOK.nat_iff.mpr (by omega),
              hu, hdu, hcurE.widen (by omega), hendE, hinf, hut, harr, hdist, hset, hhKey, hhVal⟩
  fits := by
    intro m k s _ ⟨hm, hrem, hmode, hhSz, hidx, hu, hdu, hcurE, hendE, hinf, hut,
      harr, hdist, hset, hhKey, hhVal⟩
    change SizeOK (5 * m + 4 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hmode.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hhSz.widen (by omega), hidx.widen (by omega)⟩⟩⟩,
         SizeOK.pair_iff.mpr
          ⟨SizeOK.pair_iff.mpr ⟨hu.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hdu.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hcurE.widen (by omega), hendE.widen (by omega)⟩⟩⟩,
           SizeOK.pair_iff.mpr ⟨hinf.widen (by omega), hut.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨harr.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hdist.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hset.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hhKey.widen (by omega), hhVal.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth dijkRem := by unfold dijkRem; infer_instance

private noncomputable def dijkLoopReg :
    VerifiedRegion (Countdown.output dijkRem dijkFlag dijkStep) :=
  VerifiedRegion.countdown dijkRem dijkFlag dijkStep dijkStepReg dijkProbe
    (fun s _ => by unfold dijkRem dijkStep; dsimp only; split_ifs <;> rfl) dijkBound

/-- Input to `msDijkstra`: `(env, useTrunc, srcMask)`. -/
abbrev MSDijkIn := FSGraphEnv × ℕ × List ℕ

/-- Compiled `O((n + m) log(n + m))` multi-source Dijkstra returning integer distances `dist`
(scaled by `2 * ellDen`, capped at `ellDen + 1`). -/
def msDijkstra (x : MSDijkIn) : List ℕ :=
  let env := x.1; let useTrunc := x.2.1; let src := x.2.2
  let n := env.1.1; let m := env.1.2.1; let ellDen := env.1.2.2.1
  let infVal := ellDen + 1
  let hCap := n + m + 2
  let seeded := Countdown.output dijkSeedRem dijkSeedFlag dijkSeedStep
    ((n, 0, 0, infVal),
     (src, List.replicate n infVal, List.replicate hCap 0, List.replicate hCap 0))
  let hSz0 := seeded.1.2.2.1
  let dist0 := seeded.2.2.1
  let hKey0 := seeded.2.2.2.1
  let hVal0 := seeded.2.2.2.2
  let lg := Nat.clog 2 (n + m + 2)
  let rem0 := 2 * (n + m + 1) * (lg + 5)
  let fin := Countdown.output dijkRem dijkFlag dijkStep
    (((rem0, 0, hSz0, 1), (0, 0, 0, 0), (infVal, useTrunc)),
     ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
      (dist0, List.replicate n 0, hKey0, hVal0)))
  fin.2.2.1

noncomputable def msDijkstraRegion : VerifiedRegion msDijkstra :=
  ((verified_moving_action (fun x : MSDijkIn => ((x.1.1.1, x.1.1.2.2.1 + 1), x)))
      |>.thenDo (fsReplicateReg.first MSDijkIn)
      |>.thenDo (verified_moving_action (fun z : List ℕ × MSDijkIn =>
        (z.2.1.1.1 + z.2.1.1.2.1 + 2, (z.1, z.2))))
      |>.thenDo (zerosRegion.first (List ℕ × MSDijkIn))
      |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × MSDijkIn) =>
        (z.2.2.1.1.1 + z.2.2.1.1.2.1 + 2, (z.1, z.2.1, z.2.2))))
      |>.thenDo (zerosRegion.first (List ℕ × List ℕ × MSDijkIn))
      |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × List ℕ × MSDijkIn) =>
        let x := z.2.2.2
        let n := x.1.1.1; let infVal := x.1.1.2.2.1 + 1
        ((((n, 0, 0, infVal), (x.2.2, z.2.2.1, z.2.1, z.1)) : DijkSeedState),
          (x.1, x.2.1))))
      |>.thenDo (dijkSeedLoopReg.first (FSGraphEnv × ℕ))
      |>.thenDo (verified_moving_action (fun z : DijkSeedState × (FSGraphEnv × ℕ) =>
        (z.2.1.1.1 + z.2.1.1.2.1 + 2, (z.1.1.2.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2, z.2))))
      |>.thenDo (ceilLogRegion.first (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ)))
      |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ)) =>
        (z.2.2.2.2.2.1.1.1, z)))
      |>.thenDo (zerosRegion.first (ℕ × (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ))))
      |>.thenDo (verified_moving_action
        (fun z : List ℕ × (ℕ × (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ))) =>
          let settled0 := z.1; let lg := z.2.1
          let hSz0 := z.2.2.1; let dist0 := z.2.2.2.1
          let hKey0 := z.2.2.2.2.1; let hVal0 := z.2.2.2.2.2.1
          let env := z.2.2.2.2.2.2.1; let useTrunc := z.2.2.2.2.2.2.2
          let n := env.1.1; let m := env.1.2.1; let infVal := env.1.2.2.1 + 1
          let rem0 := 2 * (n + m + 1) * (lg + 5)
          ((((rem0, 0, hSz0, 1), (0, 0, 0, 0), (infVal, useTrunc)),
            ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
             (dist0, settled0, hKey0, hVal0))) : DijkState)))
      |>.thenDo dijkLoopReg
      |>.thenDo (verified_moving_action (fun fin : DijkState => fin.2.2.1))).congr (fun _ => rfl)

private theorem msDijkstraRegion_cost (x : MSDijkIn) :
    let n := x.1.1.1; let m := x.1.1.2.1
    msDijkstraRegion.plan.cost x ≤ 7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 60 := by
  dsimp only [msDijkstraRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  set n := x.1.1.1; set m := x.1.1.2.1; set infVal := x.1.1.2.2.1 + 1
  have hrep := fsReplicateReg_cost (n, infVal)
  have hseed : dijkSeedLoopReg.plan.cost
      ((n, 0, 0, infVal), (x.2.2, List.replicate n infVal,
        List.replicate (n + m + 2) 0, List.replicate (n + m + 2) 0)) ≤ 3 * n + 1 :=
    countdown_charge_le_const_one dijkSeedFlag dijkSeedStep n _
  have hclog : ceilLogRegion.plan.cost (n + m + 2) = 2 * (n + m + 2).log2 + 6 := rfl
  have hlog_le : (n + m + 2).log2 ≤ Nat.clog 2 (n + m + 2) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_clog 2 _
  have hloop : ∀ s : DijkState, dijkLoopReg.plan.cost s ≤ 3 * s.1.1.1 + 1 := fun s =>
    countdown_charge_le_const_one dijkFlag dijkStep s.1.1.1 s
  set seeded := Countdown.output dijkSeedRem dijkSeedFlag dijkSeedStep
    ((n, 0, 0, infVal), (x.2.2, List.replicate n infVal,
      List.replicate (n + m + 2) 0, List.replicate (n + m + 2) 0))
  have hloop0 := hloop (((2 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 5), 0, seeded.1.2.2.1, 1),
    (0, 0, 0, 0), (infVal, x.2.1)),
    ((x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2),
     (seeded.2.2.1, List.replicate n 0, seeded.2.2.2.1, seeded.2.2.2.2)))
  dsimp only [seeded] at hloop0 ⊢
  have hlg_small : 2 * (n + m + 2).log2 ≤ (n + m + 1) * Nat.clog 2 (n + m + 2) + 2 := by
    by_cases h0 : n + m = 0
    · have hnm2 : n + m + 2 = 2 := by omega
      have hlog2 : (2 : ℕ).log2 = 1 := rfl
      rw [hnm2, hlog2]; omega
    · have : 2 ≤ n + m + 1 := by omega
      nlinarith
  nlinarith

/-! ### 2.2 Exact Shortest-Path Specification of `msDijkstra` -/

/-- Active simple graph for `msDijkstra`: `Γ` when `useTrunc = 0`, else `truncGraph Γ ℓ (1/48)`. -/
private noncomputable def dijkActiveGraph {n : ℕ} (Γ : SimpleGraph (Fin n))
    (ellNum : Fin n → ℕ) (ellDen useTrunc : ℕ) : SimpleGraph (Fin n) :=
  if useTrunc = 0 then Γ
  else truncGraph Γ (fun v => (ellNum v : ℝ) / (ellDen : ℝ)) (1 / 48)

private theorem dijkActive_iff_mask {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env) (useTrunc : ℕ) (e : Fin d.m) :
    (if useTrunc = 0 then 1 else env.2.2.2.2.2.2.getD e.val 0) = 1 ↔
      (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Adj (d.tail e) (d.head e) := by
  have heD_pos : (0 : ℝ) < (d.ellDen : ℝ) := by
    exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen)
  unfold dijkActiveGraph
  by_cases hu : useTrunc = 0
  · simp only [if_pos hu, true_iff]
    exact hbi.adj_of_arc e
  · simp only [if_neg hu, henv.truncMask_eq e]
    have h48 : ∀ v : Fin d.n, 48 * d.ellNum v ≤ d.ellDen ↔
        (d.ellNum v : ℝ) / (d.ellDen : ℝ) ≤ (1 / 48 : ℝ) := fun v => by
      rw [div_le_div_iff₀ heD_pos (by norm_num : (0 : ℝ) < 48)]
      constructor
      · intro h; have : ((48 * d.ellNum v : ℕ) : ℝ) ≤ (d.ellDen : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
      · intro h
        have hR : ((48 * d.ellNum v : ℕ) : ℝ) ≤ (d.ellDen : ℝ) := by push_cast; linarith
        exact_mod_cast hR
    constructor
    · intro h
      by_cases hcond : 48 * d.ellNum (d.tail e) ≤ d.ellDen ∧ 48 * d.ellNum (d.head e) ≤ d.ellDen
      · exact ⟨hbi.adj_of_arc e, (h48 _).mp hcond.1, (h48 _).mp hcond.2⟩
      · rw [if_neg hcond] at h; omega
    · intro hadj
      rw [if_pos ⟨(h48 _).mpr hadj.2.1, (h48 _).mpr hadj.2.2⟩]

/-- Scaled integer walk length `∑_{(a,b) ∈ p} (ellNum a + ellNum b)`. -/
private def rawWalkLen {n : ℕ} {G : SimpleGraph (Fin n)} (ellNum : Fin n → ℕ) :
    ∀ {u v : Fin n}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ p => ellNum a + ellNum b + rawWalkLen ellNum p

private theorem rawWalkLen_eq_vertexPathLen {n : ℕ} {G : SimpleGraph (Fin n)}
    (ellNum : Fin n → ℕ) {ellDen : ℕ} (heD : 0 < ellDen) :
    ∀ {u v : Fin n} (p : G.Walk u v),
      (rawWalkLen ellNum p : ℝ) =
        (2 * (ellDen : ℝ)) * vertexPathLen (fun w => (ellNum w : ℝ) / (ellDen : ℝ)) p
  | _, _, .nil => by simp [rawWalkLen, vertexPathLen]
  | a, _, .cons (v := b) _ p => by
    have ih := rawWalkLen_eq_vertexPathLen ellNum heD p
    have heD_ne : (ellDen : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast heD)
    simp only [rawWalkLen, vertexPathLen, Nat.cast_add]
    rw [ih]
    field_simp [heD_ne]

private theorem rawWalkLen_snoc {n : ℕ} {G : SimpleGraph (Fin n)} (ellNum : Fin n → ℕ)
    {u v w : Fin n} (p : G.Walk u v) (hvw : G.Adj v w) :
    rawWalkLen ellNum (p.append (SimpleGraph.Walk.cons hvw SimpleGraph.Walk.nil)) =
      rawWalkLen ellNum p + ellNum v + ellNum w := by
  induction p with
  | nil => simp [rawWalkLen]
  | @cons a b _ hab p' ih =>
    simp only [SimpleGraph.Walk.cons_append, rawWalkLen]
    rw [ih]; omega

/-- In any 1-indexed min-heap on `1..hSz`, the root `hKey[1]` is `≤ hKey[i]` for all `1 ≤ i ≤ hSz`. -/
private theorem heap_root_le {hKey : List ℕ} {hSz : ℕ}
    (hmin : ∀ i, 2 ≤ i → i ≤ hSz → hKey.getD (i / 2) 0 ≤ hKey.getD i 0) :
    ∀ i, 1 ≤ i → i ≤ hSz → hKey.getD 1 0 ≤ hKey.getD i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi1 hiSz
    by_cases h1 : i = 1
    · subst h1; exact le_rfl
    · have hi2 : 2 ≤ i := by omega
      have hpar_lt : i / 2 < i := Nat.div_lt_self (by omega) (by decide)
      have hpar1 : 1 ≤ i / 2 := by omega
      have hparSz : i / 2 ≤ hSz := le_trans (le_of_lt hpar_lt) hiSz
      exact (ih (i / 2) hpar_lt hpar1 hparSz).trans (hmin i hi2 hiSz)

private theorem nat_log2_double (k : ℕ) (hk : 1 ≤ k) :
    Nat.log 2 (2 * k) = Nat.log 2 k + 1 ∧ Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
  constructor
  · rw [Nat.log_eq_iff (by norm_num)]
    have hlo : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hhi : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
    rw [pow_succ', pow_succ']; omega
  · rw [Nat.log_eq_iff (by norm_num)]
    have hlo : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hhi : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
    rw [pow_succ', pow_succ']; omega

private theorem nat_log2_div2 (k : ℕ) (hk : 2 ≤ k) :
    Nat.log 2 (k / 2) + 1 = Nat.log 2 k := by
  have hk2 : 1 ≤ k / 2 := by omega
  have hlo : 2 ^ Nat.log 2 (k / 2) ≤ k / 2 := Nat.pow_log_le_self 2 (by omega)
  have hhi : k / 2 < 2 ^ (Nat.log 2 (k / 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (k / 2)
  symm
  rw [Nat.log_eq_iff (by norm_num)]
  rw [pow_succ', pow_succ']; omega

private theorem nat_log2_lt_clog_add_two {k N : ℕ} (hk : k ≤ N + 1) :
    Nat.log 2 k < Nat.clog 2 (N + 2) + 2 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have h1 : Nat.log 2 k ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (N + 2) ≤ Nat.clog 2 (N + 2) := Nat.log_le_clog 2 _
    omega

private theorem swap_list_getD (L : List ℕ) (a b i : ℕ) (hab : a ≠ b)
    (ha : a < L.length) (hb : b < L.length) :
    ((L.set a (L.getD b 0)).set b (L.getD a 0)).getD i 0 =
      if i = b then L.getD a 0 else if i = a then L.getD b 0 else L.getD i 0 := by
  by_cases hib : i = b
  · subst hib; rw [if_pos rfl, getD_set_self _ _ _ _ (by simp [hb])]
  · rw [if_neg hib, getD_set_ne _ _ _ _ _ (Ne.symm hib)]
    by_cases hia : i = a
    · subst hia; rw [if_pos rfl, getD_set_self _ _ _ _ ha]
    · rw [if_neg hia, getD_set_ne _ _ _ _ _ (Ne.symm hia)]

/-- Loop invariant structure for the 4-mode binary min-heap Dijkstra countdown. -/
private structure DijkInv (d : FarSetsRoundData) (Γ : SimpleGraph (Fin d.n))
    (env : FSGraphEnv) (useTrunc : ℕ) (S : Finset (Fin d.n))
    (rem mode hSz idx u du curE endE : ℕ) (dist settled hKey hVal : List ℕ) : Prop where
  mode_le : mode ≤ 3
  dist_len : dist.length = d.n
  settled_len : settled.length = d.n
  hKey_len : hKey.length = d.n + d.m + 2
  hVal_len : hVal.length = d.n + d.m + 2
  dist_le : ∀ v : Fin d.n, dist.getD v.val 0 ≤ d.ellDen + 1
  settled_01 : ∀ v : Fin d.n, settled.getD v.val 0 = 0 ∨ settled.getD v.val 0 = 1
  src_zero : ∀ v : Fin d.n, v ∈ S → dist.getD v.val 0 = 0
  walk_sound : ∀ v : Fin d.n, dist.getD v.val 0 < d.ellDen + 1 →
    ∃ s ∈ S, ∃ p : (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Walk s v,
      rawWalkLen d.ellNum p = dist.getD v.val 0
  heap_sound : ∀ i, 1 ≤ i → i ≤ hSz →
    hVal.getD i 0 < d.n ∧ dist.getD (hVal.getD i 0) 0 ≤ hKey.getD i 0
  heap_comp : ∀ v : Fin d.n, settled.getD v.val 0 = 0 → dist.getD v.val 0 < d.ellDen + 1 →
    (∃ i, 1 ≤ i ∧ i ≤ hSz ∧ hVal.getD i 0 = v.val ∧ hKey.getD i 0 = dist.getD v.val 0) ∨
    (mode = 1 ∧ u = v.val ∧ du = dist.getD v.val 0)
  settled_mono : ∀ a b : Fin d.n, settled.getD a.val 0 = 1 → settled.getD b.val 0 = 0 →
    dist.getD a.val 0 ≤ dist.getD b.val 0
  heap_02 : (mode = 0 ∨ mode = 2) → ∀ i, 2 ≤ i → i ≤ hSz →
    hKey.getD (i / 2) 0 ≤ hKey.getD i 0
  mode1 : mode = 1 →
    u < d.n ∧ dist.getD u 0 ≤ du ∧
    (∀ i, 1 ≤ i → i ≤ hSz → du ≤ hKey.getD i 0) ∧
    (1 ≤ idx ∧ (hSz = 0 → idx = 1) ∧ (0 < hSz → idx ≤ hSz)) ∧
    (∀ i, 2 ≤ i → i ≤ hSz → i / 2 ≠ idx → hKey.getD (i / 2) 0 ≤ hKey.getD i 0) ∧
    (2 ≤ idx → ∀ c, c ≤ hSz → c / 2 = idx → hKey.getD (idx / 2) 0 ≤ hKey.getD c 0)
  mode3 : mode = 3 →
    1 ≤ idx ∧ idx ≤ hSz ∧
    (∀ i, 2 ≤ i → i ≤ hSz → i ≠ idx → hKey.getD (i / 2) 0 ≤ hKey.getD i 0) ∧
    (2 ≤ idx → ∀ c, c ≤ hSz → c / 2 = idx → hKey.getD (idx / 2) 0 ≤ hKey.getD c 0)
  cur_u : (mode = 2 ∨ mode = 3) →
    ∃ hu : u < d.n,
      settled.getD u 0 = 1 ∧ du = dist.getD u 0 ∧
      (∀ a : Fin d.n, settled.getD a.val 0 = 1 → dist.getD a.val 0 ≤ dist.getD u 0) ∧
      env.2.1.getD u 0 ≤ curE ∧ curE ≤ endE ∧ endE = env.2.1.getD (u + 1) 0 ∧
      ∀ p, env.2.1.getD u 0 ≤ p → p < curE →
        (if useTrunc = 0 then 1 else env.2.2.2.2.2.2.getD (env.2.2.1.getD p 0) 0) = 1 →
        dist.getD (env.2.2.2.1.getD (env.2.2.1.getD p 0) 0) 0 ≤
          dist.getD u 0 + env.2.2.2.2.2.1.getD u 0 +
            env.2.2.2.2.2.1.getD (env.2.2.2.1.getD (env.2.2.1.getD p 0) 0) 0
  relaxed : ∀ a : Fin d.n, settled.getD a.val 0 = 1 → ¬ ((mode = 2 ∨ mode = 3) ∧ u = a.val) →
    ∀ b : Fin d.n, (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Adj a b →
      dist.getD b.val 0 ≤ dist.getD a.val 0 + d.ellNum a + d.ellNum b
  cap_le : hSz +
    ((∑ v ∈ Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0),
        (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)) +
      (if mode = 2 ∨ mode = 3 then endE - curE else 0)) ≤ d.n + d.m
  pot_le :
    (hSz + 2 * ((∑ v ∈ Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0),
        (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)) +
      (if mode = 2 ∨ mode = 3 then endE - curE else 0))) *
      (Nat.clog 2 (d.n + d.m + 2) + 4) +
    (Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0)).card +
    (if mode = 1 then (Nat.clog 2 (d.n + d.m + 2) + 2 - Nat.log 2 idx) + 1
     else if mode = 2 then 1
     else if mode = 3 then Nat.log 2 idx + 2
     else 0) ≤ rem

/-- Terminal extraction from `DijkInv` when `mode = 0 ∧ hSz = 0`. -/
private theorem dijkInv_done {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} {env : FSGraphEnv} {useTrunc : ℕ} {S : Finset (Fin d.n)}
    {rem idx u du curE endE : ℕ} {dist settled hKey hVal : List ℕ}
    (hinv : DijkInv d Γ env useTrunc S rem 0 0 idx u du curE endE dist settled hKey hVal) :
    dist.length = d.n ∧
    (∀ v : Fin d.n, dist.getD v.val 0 ≤ d.ellDen + 1) ∧
    (∀ v : Fin d.n, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      ((dist.getD v.val 0 : ℝ) / (2 * (d.ellDen : ℝ)) ≤ t ↔
        ∃ s ∈ S, (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Reachable s v ∧
          vertexDist (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc) d.ellReal s v ≤ t)) := by
  have heD_pos : 0 < d.ellDen := by have := hd.ellDen_pos; omega
  have h2eD_pos : (0 : ℝ) < 2 * (d.ellDen : ℝ) := by
    have : (0 : ℝ) < (d.ellDen : ℝ) := by exact_mod_cast heD_pos
    positivity
  refine ⟨hinv.dist_len, hinv.dist_le, fun v t _ ht12 => ?_⟩
  have hedge_tri : ∀ a b : Fin d.n,
      (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Adj a b →
      dist.getD b.val 0 ≤ dist.getD a.val 0 + d.ellNum a + d.ellNum b := by
    intro a b hab
    by_cases ha_lt : dist.getD a.val 0 < d.ellDen + 1
    · have ha_set : settled.getD a.val 0 = 1 := by
        rcases hinv.settled_01 a with h0 | h1
        · exfalso
          rcases hinv.heap_comp a h0 ha_lt with ⟨i, hi1, hi0, _, _⟩ | ⟨hm1, _, _⟩ <;> omega
        · exact h1
      exact hinv.relaxed a ha_set (by omega) b hab
    · have hbi_le := hinv.dist_le b; omega
  have hwalk_tri : ∀ {a w : Fin d.n}
      (p : (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Walk a w),
      dist.getD w.val 0 ≤ dist.getD a.val 0 + rawWalkLen d.ellNum p := by
    intro a w p
    induction p with
    | nil => simp [rawWalkLen]
    | @cons x y z hxy p' ih =>
      have h1 := hedge_tri x y hxy
      simp only [rawWalkLen]; omega
  constructor
  · intro hle
    have hdv_lt : dist.getD v.val 0 < d.ellDen + 1 := by
      have h1 : (dist.getD v.val 0 : ℝ) ≤ (d.ellDen : ℝ) := by
        have := (div_le_iff₀ h2eD_pos).mp hle; nlinarith
      have hnat : dist.getD v.val 0 ≤ d.ellDen := by exact_mod_cast h1
      omega
    obtain ⟨s, hs, p, hp⟩ := hinv.walk_sound v hdv_lt
    refine ⟨s, hs, ⟨p⟩, ?_⟩
    have hvd := vertexDist_le_walkLen (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc)
      (fun w => FarSetsRoundData.Valid.ellReal_nonneg w) p
    have hlen_eq : (dist.getD v.val 0 : ℝ) =
        (2 * (d.ellDen : ℝ)) * vertexPathLen d.ellReal p := by
      rw [← hp]; exact rawWalkLen_eq_vertexPathLen d.ellNum heD_pos p
    have hpath_le : vertexPathLen d.ellReal p ≤ t := by
      rw [hlen_eq, mul_div_cancel_left₀ _ (ne_of_gt h2eD_pos)] at hle; exact hle
    exact hvd.trans hpath_le
  · rintro ⟨s, hs, hreach, hdist_le⟩
    obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable
      (fun w => FarSetsRoundData.Valid.ellReal_nonneg w) hreach
    have h1 : dist.getD v.val 0 ≤ rawWalkLen d.ellNum p.1 := by
      have htri := hwalk_tri p.1
      rw [hinv.src_zero s hs] at htri; omega
    have hrw := rawWalkLen_eq_vertexPathLen d.ellNum heD_pos p.1
    change (rawWalkLen d.ellNum p.1 : ℝ) = (2 * (d.ellDen : ℝ)) * vertexPathLen d.ellReal p.1 at hrw
    have h2 : (dist.getD v.val 0 : ℝ) ≤ (2 * (d.ellDen : ℝ)) * vertexPathLen d.ellReal p.1 := by
      rw [← hrw]; exact_mod_cast h1
    rw [hp] at h2
    rw [div_le_iff₀ h2eD_pos]; nlinarith

/-- Mode 0 step preservation for `DijkInv`. -/
private theorem dijkInv_step_mode0 {d : FarSetsRoundData} {Γ : SimpleGraph (Fin d.n)}
    {env : FSGraphEnv} {useTrunc : ℕ} {S : Finset (Fin d.n)}
    {rem hSz idx u du curE endE : ℕ} {dist settled hKey hVal : List ℕ}
    (hhSz_pos : 0 < hSz)
    (hinv : DijkInv d Γ env useTrunc S (rem + 1) 0 hSz idx u du curE endE dist settled hKey hVal) :
    DijkInv d Γ env useTrunc S rem 1 (hSz - 1) 1 (hVal.getD 1 0) (hKey.getD 1 0) curE endE
      dist settled (hKey.set 1 (hKey.getD hSz 0)) (hVal.set 1 (hVal.getD hSz 0)) := by
  have hmin := hinv.heap_02 (Or.inl rfl)
  have hroot := heap_root_le hmin
  have hkl := hinv.hKey_len
  have hvl := hinv.hVal_len
  have hcap := hinv.cap_le
  have hhSz_lt : hSz < d.n + d.m + 2 := by simp at hcap; omega
  set hKey' := hKey.set 1 (hKey.getD hSz 0)
  set hVal' := hVal.set 1 (hVal.getD hSz 0)
  have hget' : ∀ i, 1 ≤ i → i ≤ hSz - 1 →
      (hKey'.getD i 0 = if i = 1 then hKey.getD hSz 0 else hKey.getD i 0) ∧
      (hVal'.getD i 0 = if i = 1 then hVal.getD hSz 0 else hVal.getD i 0) := by
    intro i _ _
    by_cases h1 : i = 1
    · subst h1
      exact ⟨getD_set_self _ _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)⟩
    · exact ⟨by rw [if_neg h1]; exact getD_set_ne _ _ _ _ _ (Ne.symm h1),
             by rw [if_neg h1]; exact getD_set_ne _ _ _ _ _ (Ne.symm h1)⟩
  refine ⟨by omega, hinv.dist_len, hinv.settled_len, by simp [hKey', hkl], by simp [hVal', hvl],
    hinv.dist_le, hinv.settled_01, hinv.src_zero, hinv.walk_sound, ?_, ?_, hinv.settled_mono,
    fun h => by omega, ?_, fun h => by omega, fun h => by omega,
    fun a ha _ b hab => hinv.relaxed a ha (by omega) b hab, ?_, ?_⟩
  · intro i hi1 hiSz
    rw [(hget' i hi1 hiSz).1, (hget' i hi1 hiSz).2]
    split_ifs
    · exact hinv.heap_sound hSz hhSz_pos le_rfl
    · exact hinv.heap_sound i hi1 (by omega)
  · intro v hv0 hdv_lt
    rcases hinv.heap_comp v hv0 hdv_lt with ⟨i, hi1, hiSz, hvi, hki⟩ | ⟨h1, _, _⟩
    · by_cases hi_eq1 : i = 1
      · right; subst hi_eq1; exact ⟨rfl, hvi, hki⟩
      · left
        by_cases hi_last : i = hSz
        · subst hi_last
          exact ⟨1, le_rfl, by omega,
            by rw [(hget' 1 le_rfl (by omega)).2, if_pos rfl]; exact hvi,
            by rw [(hget' 1 le_rfl (by omega)).1, if_pos rfl]; exact hki⟩
        · exact ⟨i, hi1, by omega,
            by rw [(hget' i hi1 (by omega)).2, if_neg hi_eq1]; exact hvi,
            by rw [(hget' i hi1 (by omega)).1, if_neg hi_eq1]; exact hki⟩
    · omega
  · intro _
    have hu1 := hinv.heap_sound 1 le_rfl hhSz_pos
    refine ⟨hu1.1, hu1.2, ?_, ⟨le_rfl, fun _ => rfl, fun h => by omega⟩, ?_, fun h => by omega⟩
    · intro i hi1 hiSz
      rw [(hget' i hi1 hiSz).1]
      split_ifs
      · exact hroot hSz hhSz_pos le_rfl
      · exact hroot i hi1 (by omega)
    · intro i hi2 hiSz hpar_ne
      rw [(hget' (i / 2) (by omega) (by omega)).1, (hget' i (by omega) hiSz).1,
          if_neg (by omega), if_neg (by omega)]
      exact hmin i hi2 (by omega)
  · simp at hcap ⊢; omega
  · have hpot := hinv.pot_le
    rw [if_neg (by decide : ¬ (0 = 2 ∨ 0 = 3)), Nat.add_zero,
        if_neg (by decide : ¬ (0 = 1)), if_neg (by decide : ¬ (0 = 2)),
        if_neg (by decide : ¬ (0 = 3)), Nat.add_zero] at hpot
    rw [if_neg (by decide : ¬ (1 = 2 ∨ 1 = 3)), Nat.add_zero,
        if_pos rfl, Nat.log_one_right, Nat.sub_zero]
    set Sdeg := ∑ v ∈ Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0),
      (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)
    set M := Nat.clog 2 (d.n + d.m + 2) + 4
    have hmul : (hSz - 1 + 2 * Sdeg) * M + M = (hSz + 2 * Sdeg) * M := by
      have h1 : hSz - 1 + 1 = hSz := by omega
      calc _ = (hSz - 1 + 1 + 2 * Sdeg) * M := by ring
        _ = (hSz + 2 * Sdeg) * M := by rw [h1]
    have hM_eq : M = Nat.clog 2 (d.n + d.m + 2) + 4 := rfl
    omega

/-- Mode 1 step preservation for `DijkInv`. -/
private theorem dijkInv_step_mode1 {d : FarSetsRoundData} {Γ : SimpleGraph (Fin d.n)}
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env) {useTrunc : ℕ} {S : Finset (Fin d.n)}
    {rem hSz idx u du curE endE : ℕ} {dist settled hKey hVal : List ℕ}
    (hinv : DijkInv d Γ env useTrunc S (rem + 1) 1 hSz idx u du curE endE dist settled hKey hVal) :
    let st := dijkStep
      (((rem + 1, 1, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
       ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
        (dist, settled, hKey, hVal)))
    DijkInv d Γ env useTrunc S st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
      st.1.2.1.1 st.1.2.1.2.1 st.1.2.1.2.2.1 st.1.2.1.2.2.2
      st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 := by
  obtain ⟨hu_lt, hdu_ge, hdu_min, ⟨hidx1, hidx0, hidx_le⟩, hheap1, hgp1⟩ := hinv.mode1 rfl
  have hkl := hinv.hKey_len
  have hvl := hinv.hVal_len
  have hcap := hinv.cap_le
  simp only [OfNat.one_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero] at hcap
  set l := 2 * idx; set r := l + 1
  set kIdx := hKey.getD idx 0; set kL := hKey.getD l 0; set kR := hKey.getD r 0
  set best1 := if l ≤ hSz ∧ kL < kIdx then l else idx
  set kBest1 := if l ≤ hSz ∧ kL < kIdx then kL else kIdx
  set best := if r ≤ hSz ∧ kR < kBest1 then r else best1
  have hbest_props :
      (best = idx ∨ best = l ∨ best = r) ∧
      (best ≠ idx → best ≤ hSz ∧ hKey.getD best 0 < kIdx ∧
        (l ≤ hSz → hKey.getD best 0 ≤ kL) ∧ (r ≤ hSz → hKey.getD best 0 ≤ kR)) ∧
      (best = idx → (l ≤ hSz → kIdx ≤ kL) ∧ (r ≤ hSz → kIdx ≤ kR)) := by
    dsimp only [best, best1, kBest1, r, l, kIdx, kL, kR]
    split_ifs <;> refine ⟨by omega,
      fun _ => ⟨by omega, by omega, fun _ => by omega, fun _ => by omega⟩,
      fun _ => ⟨fun _ => by omega, fun _ => by omega⟩⟩
  unfold dijkStep; dsimp only
  rw [if_neg (by decide), if_pos rfl]
  by_cases hbest : best ≠ idx
  · rw [if_pos hbest]; dsimp only
    rw [Nat.add_sub_cancel]
    obtain ⟨hbest_le, hkb_lt, hkb_l, hkb_r⟩ := hbest_props.2.1 hbest
    have hidx_best_both : idx < best ∧ best / 2 = idx := by
      rcases hbest_props.1 with h | h | h
      · exact absurd h hbest
      · rw [h]; dsimp only [l]; omega
      · rw [h]; dsimp only [r, l]; omega
    obtain ⟨hidx_lt_best, hbest_div⟩ := hidx_best_both
    have hidx_le_sz : idx ≤ hSz := hidx_le (by omega)
    have hidx_lt_kl : idx < hKey.length := by omega
    have hbest_lt_kl : best < hKey.length := by omega
    have hidx_lt_vl : idx < hVal.length := by omega
    have hbest_lt_vl : best < hVal.length := by omega
    set hKey' := (hKey.set idx (hKey.getD best 0)).set best kIdx
    set hVal' := (hVal.set idx (hVal.getD best 0)).set best (hVal.getD idx 0)
    have hk' : ∀ i, hKey'.getD i 0 =
        if i = best then hKey.getD idx 0
        else if i = idx then hKey.getD best 0 else hKey.getD i 0 := fun i =>
      swap_list_getD hKey idx best i (Ne.symm hbest) hidx_lt_kl hbest_lt_kl
    have hv' : ∀ i, hVal'.getD i 0 =
        if i = best then hVal.getD idx 0
        else if i = idx then hVal.getD best 0 else hVal.getD i 0 := fun i =>
      swap_list_getD hVal idx best i (Ne.symm hbest) hidx_lt_vl hbest_lt_vl
    refine ⟨by omega, hinv.dist_len, hinv.settled_len, by simp [hKey', hkl], by simp [hVal', hvl],
      hinv.dist_le, hinv.settled_01, hinv.src_zero, hinv.walk_sound, ?_, ?_, hinv.settled_mono,
      fun h => by omega, ?_, fun h => by omega, fun h => by omega,
      fun a ha _ b hab => hinv.relaxed a ha (by omega) b hab, ?_, ?_⟩
    · intro i hi1 hiSz
      rw [hk' i, hv' i]
      split_ifs
      · exact hinv.heap_sound idx hidx1 (by omega)
      · exact hinv.heap_sound best (by omega) hbest_le
      · exact hinv.heap_sound i hi1 hiSz
    · intro v hv0 hdv_lt
      rcases hinv.heap_comp v hv0 hdv_lt with ⟨i, hi1, hiSz, hvi, hki⟩ | ⟨_, hu_eq, hdu_eq⟩
      · left
        by_cases hib : i = best
        · subst hib
          exact ⟨idx, hidx1, by omega,
            by rw [hv' idx, if_neg (Ne.symm hbest), if_pos rfl]; exact hvi,
            by rw [hk' idx, if_neg (Ne.symm hbest), if_pos rfl]; exact hki⟩
        · by_cases hia : i = idx
          · subst hia
            exact ⟨best, by omega, hbest_le,
              by rw [hv' best, if_pos rfl]; exact hvi,
              by rw [hk' best, if_pos rfl]; exact hki⟩
          · exact ⟨i, hi1, hiSz,
              by rw [hv' i, if_neg hib, if_neg hia]; exact hvi,
              by rw [hk' i, if_neg hib, if_neg hia]; exact hki⟩
      · right; exact ⟨rfl, hu_eq, hdu_eq⟩
    · intro _
      refine ⟨hu_lt, hdu_ge, ?_, ⟨show 1 ≤ best by omega, fun h0' => by omega, fun _ => hbest_le⟩, ?_, ?_⟩
      · intro i hi1 hiSz
        rw [hk' i]
        split_ifs
        · exact hdu_min idx hidx1 hidx_le_sz
        · exact hdu_min best (by omega) hbest_le
        · exact hdu_min i hi1 hiSz
      · intro i hi2 hiSz hpar_ne
        change i / 2 ≠ best at hpar_ne
        rw [hk' (i / 2), hk' i]
        by_cases hib : i = best
        · subst hib; rw [if_pos rfl, hbest_div, if_neg (Ne.symm hbest), if_pos rfl]; omega
        · rw [if_neg hib]
          by_cases hpi : i / 2 = idx
          · rw [if_neg (by omega), if_pos hpi, if_neg (by omega)]
            have hi_lr : i = l ∨ i = r := by dsimp only [l, r]; omega
            rcases hi_lr with rfl | rfl
            · exact hkb_l hiSz
            · exact hkb_r hiSz
          · by_cases hia : i = idx
            · subst hia
              rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
              exact hgp1 hi2 best hbest_le hbest_div
            · rw [if_neg hia, if_neg hpar_ne, if_neg hpi]
              exact hheap1 i hi2 hiSz hpi
      · intro _ c hcSz hc_div
        change c / 2 = best at hc_div
        change hKey'.getD (best / 2) 0 ≤ hKey'.getD c 0
        have hc2 : 2 ≤ c := by omega
        have hc_ne : c / 2 ≠ idx := by omega
        have hc_ne_best : c ≠ best := by omega
        have hc_ne_idx : c ≠ idx := by omega
        rw [hbest_div, hk' idx, hk' c, if_neg (Ne.symm hbest), if_pos rfl,
            if_neg hc_ne_best, if_neg hc_ne_idx]
        have h1 := hheap1 c hc2 hcSz hc_ne
        rwa [hc_div] at h1
    · simp only [OfNat.one_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero]; exact hcap
    · have hpot := hinv.pot_le
      simp only [OfNat.one_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero] at hpot ⊢
      have hlog_step : Nat.log 2 best = Nat.log 2 idx + 1 := by
        rcases hbest_props.1 with h | h | h
        · exact absurd h hbest
        · rw [h]; exact (nat_log2_double idx hidx1).1
        · rw [h]; exact (nat_log2_double idx hidx1).2
      have hlog_lt : Nat.log 2 best < Nat.clog 2 (d.n + d.m + 2) + 2 :=
        nat_log2_lt_clog_add_two (by omega : best ≤ (d.n + d.m) + 1)
      rw [hlog_step] at hlog_lt ⊢
      omega
  · rw [if_neg hbest]
    have hbest_eq : best = idx := Classical.not_not.mp hbest
    have hfull_heap : ∀ i, 2 ≤ i → i ≤ hSz → hKey.getD (i / 2) 0 ≤ hKey.getD i 0 := by
      intro i hi2 hiSz
      by_cases hpi : i / 2 = idx
      · rw [hpi]
        have hi_lr : i = l ∨ i = r := by dsimp only [l, r]; omega
        rcases hi_lr with rfl | rfl
        · exact (hbest_props.2.2 hbest_eq).1 hiSz
        · exact (hbest_props.2.2 hbest_eq).2 hiSz
      · exact hheap1 i hi2 hiSz hpi
    by_cases hset0 : settled.getD u 0 = 0 ∧ du < d.ellDen + 1
    · rw [if_pos hset0]; dsimp only
      rw [Nat.add_sub_cancel]
      set uFin : Fin d.n := ⟨u, hu_lt⟩
      have hdu_eq : du = dist.getD u 0 := by
        rcases hinv.heap_comp uFin hset0.1 (lt_of_le_of_lt hdu_ge hset0.2) with
            ⟨i, hi1, hiSz, _, hki⟩ | ⟨_, _, hEq⟩
        · have hle := hdu_min i hi1 hiSz
          change hKey.getD i 0 = dist.getD u 0 at hki
          omega
        · exact hEq
      set settled' := settled.set u 1
      have hsl := hinv.settled_len
      have hset'_eq : ∀ v : Fin d.n, settled'.getD v.val 0 =
          if v = uFin then 1 else settled.getD v.val 0 := by
        intro v
        by_cases hvu : v = uFin
        · subst hvu; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by omega)
        · rw [if_neg hvu]; exact getD_set_ne _ _ _ _ _ (fun h => hvu (Fin.ext h.symm))
      set unset := Finset.univ.filter fun v : Fin d.n => settled.getD v.val 0 = 0
      have hu_in_unset : uFin ∈ unset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hset0.1⟩
      have hunset' : (Finset.univ.filter fun v : Fin d.n => settled'.getD v.val 0 = 0) =
          unset.erase uFin := by
        ext v
        simp only [unset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          hset'_eq v]
        by_cases hvu : v = uFin
        · subst hvu; simp
        · simp [hvu]
      have hdeg_split :
          (∑ v ∈ unset.erase uFin, (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)) +
            (env.2.1.getD (u + 1) 0 - env.2.1.getD u 0) =
          ∑ v ∈ unset, (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0) :=
        Finset.sum_erase_add unset
          (fun v : Fin d.n => env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0) hu_in_unset
      refine ⟨by omega, hinv.dist_len, by simp [settled', hsl], hkl, hvl, hinv.dist_le, ?_,
        hinv.src_zero, hinv.walk_sound, hinv.heap_sound, ?_, ?_, fun _ => hfull_heap,
        fun h => by omega, fun h => by omega, ?_, ?_, ?_, ?_⟩
      · intro v; rw [hset'_eq v]; split_ifs
        · exact Or.inr rfl
        · exact hinv.settled_01 v
      · intro v hv0 hdv_lt
        have hvu : v ≠ uFin := by intro hEq; subst hEq; rw [hset'_eq, if_pos rfl] at hv0; omega
        rw [hset'_eq v, if_neg hvu] at hv0
        rcases hinv.heap_comp v hv0 hdv_lt with ⟨i, hi1, hiSz, hvi, hki⟩ | ⟨_, hu_eq, _⟩
        · exact Or.inl ⟨i, hi1, hiSz, hvi, hki⟩
        · exact absurd (Fin.ext hu_eq.symm) hvu
      · intro a b ha1 hb0
        have hbu : b ≠ uFin := by intro hEq; subst hEq; rw [hset'_eq, if_pos rfl] at hb0; omega
        rw [hset'_eq b, if_neg hbu] at hb0
        by_cases hau : a = uFin
        · subst hau
          by_cases hdb_lt : dist.getD b.val 0 < d.ellDen + 1
          · rcases hinv.heap_comp b hb0 hdb_lt with ⟨i, hi1, hiSz, _, hki⟩ | ⟨_, hu_eq, _⟩
            · have hle := hdu_min i hi1 hiSz
              change dist.getD u 0 ≤ dist.getD b.val 0
              omega
            · exact absurd (Fin.ext hu_eq.symm) hbu
          · have hb_le := hinv.dist_le b
            have ha_le := hinv.dist_le uFin
            change dist.getD u 0 ≤ d.ellDen + 1 at ha_le
            change dist.getD u 0 ≤ dist.getD b.val 0
            omega
        · rw [hset'_eq a, if_neg hau] at ha1
          exact hinv.settled_mono a b ha1 hb0
      · intro _
        refine ⟨hu_lt, by rw [hset'_eq uFin, if_pos rfl], hdu_eq, ?_, le_rfl,
          henv.csr.off_mono uFin, rfl, fun p hp1 hp2 _ => by omega⟩
        intro a ha1
        by_cases hau : a = uFin
        · subst hau; exact le_rfl
        · rw [hset'_eq a, if_neg hau] at ha1
          exact hinv.settled_mono a uFin ha1 hset0.1
      · intro a ha1 hne b hab
        have hau : a ≠ uFin := fun hEq => hne ⟨Or.inl rfl, congrArg Fin.val hEq.symm⟩
        rw [hset'_eq a, if_neg hau] at ha1
        exact hinv.relaxed a ha1 (by omega) b hab
      · rw [hunset', if_pos (Or.inl rfl), hdeg_split]; exact hcap
      · have hpot := hinv.pot_le
        simp only [OfNat.one_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero] at hpot
        rw [hunset', if_pos (Or.inl rfl), hdeg_split,
            if_neg (by decide), if_pos rfl, Finset.card_erase_of_mem hu_in_unset]
        have hcard_pos : 0 < unset.card := Finset.card_pos.mpr ⟨uFin, hu_in_unset⟩
        dsimp only [unset] at hcard_pos ⊢
        omega
    · rw [if_neg hset0]; dsimp only
      rw [Nat.add_sub_cancel]
      refine ⟨by omega, hinv.dist_len, hinv.settled_len, hkl, hvl, hinv.dist_le, hinv.settled_01,
        hinv.src_zero, hinv.walk_sound, hinv.heap_sound, ?_, hinv.settled_mono,
        fun _ => hfull_heap, fun h => by omega, fun h => by omega, fun h => by omega,
        fun a ha _ b hab => hinv.relaxed a ha (by omega) b hab, ?_, ?_⟩
      · intro v hv0 hdv_lt
        rcases hinv.heap_comp v hv0 hdv_lt with ⟨i, hi1, hiSz, hvi, hki⟩ | ⟨_, hu_eq, hdu_eq⟩
        · exact Or.inl ⟨i, hi1, hiSz, hvi, hki⟩
        · exfalso; exact hset0 ⟨by rw [hu_eq]; exact hv0, by rw [hdu_eq]; exact hdv_lt⟩
      · simp only [OfNat.zero_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero]; exact hcap
      · have hpot := hinv.pot_le
        rw [if_neg (by decide : ¬ (1 = 2 ∨ 1 = 3)), Nat.add_zero, if_pos rfl] at hpot
        rw [if_neg (by decide : ¬ (0 = 2 ∨ 0 = 3)), Nat.add_zero,
            if_neg (by decide : ¬ (0 = 1)), if_neg (by decide : ¬ (0 = 2)),
            if_neg (by decide : ¬ (0 = 3)), Nat.add_zero]
        omega

/-- Mode 2 subcase 2a (relax & push) preservation for `DijkInv`. -/
private theorem dijkInv_step_mode2_push {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env) {useTrunc : ℕ} {S : Finset (Fin d.n)}
    {rem hSz idx u du curE endE : ℕ} {dist settled hKey hVal : List ℕ}
    (hinv : DijkInv d Γ env useTrunc S (rem + 1) 2 hSz idx u du curE endE dist settled hKey hVal)
    (hce : curE < endE)
    (hact_raw : (if useTrunc = 0 then 1 else env.2.2.2.2.2.2.getD (env.2.2.1.getD curE 0) 0) = 1 ∧
      settled.getD (env.2.2.2.1.getD (env.2.2.1.getD curE 0) 0) 0 = 0)
    (hnd : du + env.2.2.2.2.2.1.getD u 0 +
        env.2.2.2.2.2.1.getD (env.2.2.2.1.getD (env.2.2.1.getD curE 0) 0) 0 <
      dist.getD (env.2.2.2.1.getD (env.2.2.1.getD curE 0) 0) 0) :
    let e := env.2.2.1.getD curE 0
    let w := env.2.2.2.1.getD e 0
    let nd := du + env.2.2.2.2.2.1.getD u 0 + env.2.2.2.2.2.1.getD w 0
    DijkInv d Γ env useTrunc S rem 3 (hSz + 1) (hSz + 1) u du (curE + 1) endE
      (dist.set w nd) settled (hKey.set (hSz + 1) nd) (hVal.set (hSz + 1) w) := by
  obtain ⟨hu_lt, hu_set, hdu_eq, hmono_u, hce_lo, hce_hi, hend_eq, hrel_u⟩ :=
    hinv.cur_u (Or.inl rfl)
  set uFin : Fin d.n := ⟨u, hu_lt⟩
  have hdl := hinv.dist_len; have hkl := hinv.hKey_len; have hvl := hinv.hVal_len
  have hcap := hinv.cap_le
  simp only [true_or, ↓reduceIte] at hcap
  have hpot := hinv.pot_le
  rw [if_pos (Or.inl rfl), if_neg (by decide : ¬ (2 = 1)), if_pos rfl] at hpot
  have hadj_src := henv.csr.adj_src uFin curE hce_lo (by rw [← hend_eq]; exact hce)
  obtain ⟨he_lt, he_tail⟩ := hadj_src
  set eFin : Fin d.m := ⟨env.2.2.1.getD curE 0, he_lt⟩
  set wFin : Fin d.n := d.head eFin
  have hw_eq : env.2.2.2.1.getD eFin.val 0 = wFin.val := henv.heads_eq eFin
  have hact_adj : (if useTrunc = 0 then 1 else env.2.2.2.2.2.2.getD eFin.val 0) = 1 ↔
      (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Adj uFin wFin := by
    have h1 := dijkActive_iff_mask hd hbi henv useTrunc eFin
    rw [he_tail] at h1; exact h1
  have hact_w0 : settled.getD wFin.val 0 = 0 := by rw [← hw_eq]; exact hact_raw.2
  set nd := du + env.2.2.2.2.2.1.getD u 0 + env.2.2.2.2.2.1.getD wFin.val 0
  have hnd_eq : nd = dist.getD u 0 + d.ellNum uFin + d.ellNum wFin := by
    dsimp only [nd]; rw [hdu_eq, henv.ellNum_eq uFin, henv.ellNum_eq wFin]
  have hnd_lt_w : nd < dist.getD wFin.val 0 := by
    dsimp only [nd]; rw [← hw_eq]; exact hnd
  have hdu_lt_inf : dist.getD u 0 < d.ellDen + 1 := by
    have := hinv.dist_le wFin; omega
  have hhSz1_le : hSz + 1 ≤ d.n + d.m := by omega
  have hhSz1_lt : hSz + 1 < d.n + d.m + 2 := by omega
  dsimp only; rw [hw_eq]
  set dist' := dist.set wFin.val nd
  set hKey' := hKey.set (hSz + 1) nd
  set hVal' := hVal.set (hSz + 1) wFin.val
  have hdist'_eq : ∀ v : Fin d.n, dist'.getD v.val 0 =
      if v = wFin then nd else dist.getD v.val 0 := by
    intro v
    by_cases hvw : v = wFin
    · subst hvw; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by omega)
    · rw [if_neg hvw]; exact getD_set_ne _ _ _ _ _ (fun h => hvw (Fin.ext h.symm))
  have hdist'_le : ∀ v : Fin d.n, dist'.getD v.val 0 ≤ dist.getD v.val 0 := by
    intro v; rw [hdist'_eq v]
    by_cases hvw : v = wFin
    · subst hvw; rw [if_pos rfl]; omega
    · rw [if_neg hvw]
  have hwu_ne : wFin ≠ uFin := by
    intro hEq
    have hset_eq : settled.getD wFin.val 0 = settled.getD u 0 :=
      congrArg (fun x : Fin d.n => settled.getD x.val 0) hEq
    omega
  have hgetK' : ∀ i, 1 ≤ i → i ≤ hSz + 1 →
      hKey'.getD i 0 = if i = hSz + 1 then nd else hKey.getD i 0 := by
    intro i _ _
    by_cases hi : i = hSz + 1
    · subst hi; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by omega)
    · rw [if_neg hi]; exact getD_set_ne _ _ _ _ _ (Ne.symm hi)
  have hgetV' : ∀ i, 1 ≤ i → i ≤ hSz + 1 →
      hVal'.getD i 0 = if i = hSz + 1 then wFin.val else hVal.getD i 0 := by
    intro i _ _
    by_cases hi : i = hSz + 1
    · subst hi; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by omega)
    · rw [if_neg hi]; exact getD_set_ne _ _ _ _ _ (Ne.symm hi)
  refine ⟨by omega, by simp [dist', hdl], hinv.settled_len, by simp [hKey', hkl], by simp [hVal', hvl],
    fun v => (hdist'_le v).trans (hinv.dist_le v), hinv.settled_01, ?_, ?_, ?_, ?_, ?_,
    fun h => by omega, fun h => by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hvS; have := hdist'_le v; have := hinv.src_zero v hvS; omega
  · intro v hdv_lt
    by_cases hvw : v = wFin
    · subst hvw
      rw [hdist'_eq wFin, if_pos rfl]
      obtain ⟨s, hs, p, hp⟩ := hinv.walk_sound uFin hdu_lt_inf
      have hadj_uw := hact_adj.mp hact_raw.1
      refine ⟨s, hs, p.append (SimpleGraph.Walk.cons hadj_uw SimpleGraph.Walk.nil), ?_⟩
      rw [rawWalkLen_snoc, hp, hnd_eq]
    · rw [hdist'_eq v, if_neg hvw] at hdv_lt ⊢
      exact hinv.walk_sound v hdv_lt
  · intro i hi1 hiSz
    rw [hgetK' i hi1 hiSz, hgetV' i hi1 hiSz]
    split_ifs
    · exact ⟨wFin.isLt, by rw [hdist'_eq wFin, if_pos rfl]⟩
    · obtain ⟨hlt, hle⟩ := hinv.heap_sound i hi1 (by omega)
      exact ⟨hlt, (hdist'_le ⟨hVal.getD i 0, hlt⟩).trans hle⟩
  · intro v hv0 hdv_lt
    left
    by_cases hvw : v = wFin
    · subst hvw
      exact ⟨hSz + 1, by omega, le_rfl,
        by rw [hgetV' (hSz + 1) (by omega) le_rfl, if_pos rfl],
        by rw [hgetK' (hSz + 1) (by omega) le_rfl, if_pos rfl, hdist'_eq wFin, if_pos rfl]⟩
    · rw [hdist'_eq v, if_neg hvw] at hdv_lt ⊢
      rcases hinv.heap_comp v hv0 hdv_lt with ⟨i, hi1, hiSz, hvi, hki⟩ | ⟨h1', _, _⟩
      · exact ⟨i, hi1, by omega,
          by rw [hgetV' i hi1 (by omega), if_neg (by omega)]; exact hvi,
          by rw [hgetK' i hi1 (by omega), if_neg (by omega)]; exact hki⟩
      · omega
  · intro a b ha1 hb0
    have haw : a ≠ wFin := by
      intro hEq
      have : settled.getD a.val 0 = settled.getD wFin.val 0 :=
        congrArg (fun x : Fin d.n => settled.getD x.val 0) hEq
      omega
    rw [hdist'_eq a, if_neg haw]
    by_cases hbw : b = wFin
    · subst hbw
      rw [hdist'_eq wFin, if_pos rfl, hnd_eq]
      have := hmono_u a ha1; omega
    · rw [hdist'_eq b, if_neg hbw]; exact hinv.settled_mono a b ha1 hb0
  · intro _
    refine ⟨by omega, le_rfl, ?_, fun _ c hcSz hc_div => by omega⟩
    intro i hi2 hiSz hine
    rw [hgetK' (i / 2) (by omega) (by omega), hgetK' i (by omega) hiSz,
        if_neg (by omega), if_neg hine]
    exact hinv.heap_02 (Or.inr rfl) i hi2 (by omega)
  · intro _
    have hdu' : dist'.getD u 0 = dist.getD u 0 := by
      have := hdist'_eq uFin; rw [if_neg hwu_ne.symm] at this; exact this
    refine ⟨hu_lt, hu_set, by rw [hdu']; exact hdu_eq, ?_, by omega, by omega, hend_eq, ?_⟩
    · intro a ha1
      have haw : a ≠ wFin := by
        intro hEq
        have : settled.getD a.val 0 = settled.getD wFin.val 0 :=
          congrArg (fun x : Fin d.n => settled.getD x.val 0) hEq
        omega
      rw [hdu', hdist'_eq a, if_neg haw]; exact hmono_u a ha1
    · intro p hp1 hp2 hpact
      rw [hdu']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
      · have h := hrel_u p hp1 hp2' hpact
        have he'_lt := (henv.csr.adj_src uFin p hp1 (by rw [← hend_eq]; omega)).1
        have hw'_eq := henv.heads_eq ⟨env.2.2.1.getD p 0, he'_lt⟩
        have hle' := hdist'_le (d.head ⟨env.2.2.1.getD p 0, he'_lt⟩)
        dsimp only at hw'_eq
        rw [← hw'_eq] at hle'; omega
      · rw [hw_eq, hdist'_eq wFin, if_pos rfl, hnd_eq,
            henv.ellNum_eq uFin, henv.ellNum_eq wFin]
  · intro a ha1 hne b hab
    have haw : a ≠ wFin := by
      intro hEq
      have : settled.getD a.val 0 = settled.getD wFin.val 0 :=
        congrArg (fun x : Fin d.n => settled.getD x.val 0) hEq
      omega
    rw [hdist'_eq a, if_neg haw]
    exact (hdist'_le b).trans (hinv.relaxed a ha1 (fun ⟨_, hEq⟩ => hne ⟨Or.inr rfl, hEq⟩) b hab)
  · simp only [or_true, ↓reduceIte]; omega
  · rw [if_pos (Or.inr rfl), if_neg (by decide : ¬ (3 = 1)),
        if_neg (by decide : ¬ (3 = 2)), if_pos rfl]
    have hlog_lt : Nat.log 2 (hSz + 1) < Nat.clog 2 (d.n + d.m + 2) + 2 :=
      nat_log2_lt_clog_add_two (by omega : hSz + 1 ≤ (d.n + d.m) + 1)
    set Sdeg := ∑ v ∈ Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0),
      (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)
    set M := Nat.clog 2 (d.n + d.m + 2) + 4
    have hsum_eq : hSz + 1 + 2 * (Sdeg + (endE - (curE + 1))) + 1 =
        hSz + 2 * (Sdeg + (endE - curE)) := by omega
    have hmul : (hSz + 1 + 2 * (Sdeg + (endE - (curE + 1)))) * M + M =
        (hSz + 2 * (Sdeg + (endE - curE))) * M := by
      calc _ = (hSz + 1 + 2 * (Sdeg + (endE - (curE + 1))) + 1) * M := by ring
        _ = (hSz + 2 * (Sdeg + (endE - curE))) * M := by rw [hsum_eq]
    have hM_eq : M = Nat.clog 2 (d.n + d.m + 2) + 4 := rfl
    omega

/-- Mode 2 step preservation for `DijkInv`. -/
private theorem dijkInv_step_mode2 {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env) {useTrunc : ℕ} {S : Finset (Fin d.n)}
    {rem hSz idx u du curE endE : ℕ} {dist settled hKey hVal : List ℕ}
    (hinv : DijkInv d Γ env useTrunc S (rem + 1) 2 hSz idx u du curE endE dist settled hKey hVal) :
    let st := dijkStep
      (((rem + 1, 2, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
       ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
        (dist, settled, hKey, hVal)))
    DijkInv d Γ env useTrunc S st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
      st.1.2.1.1 st.1.2.1.2.1 st.1.2.1.2.2.1 st.1.2.1.2.2.2
      st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 := by
  obtain ⟨hu_lt, hu_set, hdu_eq, hmono_u, hce_lo, hce_hi, hend_eq, hrel_u⟩ :=
    hinv.cur_u (Or.inl rfl)
  set uFin : Fin d.n := ⟨u, hu_lt⟩
  have hdl := hinv.dist_len; have hkl := hinv.hKey_len; have hvl := hinv.hVal_len
  have hcap := hinv.cap_le
  simp only [true_or, ↓reduceIte] at hcap
  have hpot := hinv.pot_le
  rw [if_pos (Or.inl rfl), if_neg (by decide : ¬ (2 = 1)), if_pos rfl] at hpot
  unfold dijkStep; dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  by_cases hce : curE < endE
  · rw [if_pos hce]
    have hadj_src := henv.csr.adj_src uFin curE hce_lo (by rw [← hend_eq]; exact hce)
    obtain ⟨he_lt, _⟩ := hadj_src
    set eFin : Fin d.m := ⟨env.2.2.1.getD curE 0, he_lt⟩
    set wFin : Fin d.n := d.head eFin
    have hw_eq : env.2.2.2.1.getD eFin.val 0 = wFin.val := henv.heads_eq eFin
    set active := if useTrunc = 0 then 1 else env.2.2.2.2.2.2.getD eFin.val 0
    by_cases hact : active = 1 ∧ settled.getD (env.2.2.2.1.getD eFin.val 0) 0 = 0
    · rw [if_pos hact]
      set nd := du + env.2.2.2.2.2.1.getD u 0 + env.2.2.2.2.2.1.getD (env.2.2.2.1.getD eFin.val 0) 0
      by_cases hnd : nd < dist.getD (env.2.2.2.1.getD eFin.val 0) 0
      · rw [if_pos hnd]; dsimp only; rw [Nat.add_sub_cancel]
        exact dijkInv_step_mode2_push hd hbi henv hinv hce hact hnd
      · rw [if_neg hnd]; dsimp only; rw [Nat.add_sub_cancel]
        refine ⟨by omega, hdl, hinv.settled_len, hkl, hvl, hinv.dist_le, hinv.settled_01,
          hinv.src_zero, hinv.walk_sound, hinv.heap_sound, ?_, hinv.settled_mono,
          fun _ => hinv.heap_02 (Or.inr rfl), fun h => by omega, fun h => by omega, ?_,
          fun a ha hne b hab => hinv.relaxed a ha (fun ⟨_, hEq⟩ => hne ⟨Or.inl rfl, hEq⟩) b hab,
          ?_, ?_⟩
        · intro v hv0 hdv_lt
          rcases hinv.heap_comp v hv0 hdv_lt with h1 | ⟨h1, _, _⟩
          · exact Or.inl h1
          · omega
        · intro _
          refine ⟨hu_lt, hu_set, hdu_eq, hmono_u, by omega, by omega, hend_eq, ?_⟩
          intro p hp1 hp2 hpact
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
          · exact hrel_u p hp1 hp2' hpact
          · dsimp only [nd, eFin] at hnd; rw [← hdu_eq]; omega
        · simp only [true_or, ↓reduceIte]; omega
        · rw [if_pos (Or.inl rfl), if_neg (by decide : ¬ (2 = 1)), if_pos rfl]
          have hlt_e : endE - (curE + 1) + 1 = endE - curE := by omega
          nlinarith
    · rw [if_neg hact]; dsimp only; rw [Nat.add_sub_cancel]
      refine ⟨by omega, hdl, hinv.settled_len, hkl, hvl, hinv.dist_le, hinv.settled_01,
        hinv.src_zero, hinv.walk_sound, hinv.heap_sound, ?_, hinv.settled_mono,
        fun _ => hinv.heap_02 (Or.inr rfl), fun h => by omega, fun h => by omega, ?_,
        fun a ha hne b hab => hinv.relaxed a ha (fun ⟨_, hEq⟩ => hne ⟨Or.inl rfl, hEq⟩) b hab,
        ?_, ?_⟩
      · intro v hv0 hdv_lt
        rcases hinv.heap_comp v hv0 hdv_lt with h1 | ⟨h1, _, _⟩
        · exact Or.inl h1
        · omega
      · intro _
        refine ⟨hu_lt, hu_set, hdu_eq, hmono_u, by omega, by omega, hend_eq, ?_⟩
        intro p hp1 hp2 hpact
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
        · exact hrel_u p hp1 hp2' hpact
        · have hw_set : settled.getD wFin.val 0 = 1 := by
            rcases hinv.settled_01 wFin with h0' | h1'
            · exfalso; exact hact ⟨hpact, by rw [hw_eq]; exact h0'⟩
            · exact h1'
          have hle := hmono_u wFin hw_set
          rw [hw_eq]; omega
      · simp only [true_or, ↓reduceIte]; omega
      · rw [if_pos (Or.inl rfl), if_neg (by decide : ¬ (2 = 1)), if_pos rfl]
        have hlt_e : endE - (curE + 1) + 1 = endE - curE := by omega
        nlinarith
  · rw [if_neg hce]; dsimp only; rw [Nat.add_sub_cancel]
    have hce_eq : curE = endE := by omega
    refine ⟨by omega, hdl, hinv.settled_len, hkl, hvl, hinv.dist_le, hinv.settled_01,
      hinv.src_zero, hinv.walk_sound, hinv.heap_sound, ?_, hinv.settled_mono,
      fun _ => hinv.heap_02 (Or.inr rfl), fun h => by omega, fun h => by omega, fun h => by omega,
      ?_, ?_, ?_⟩
    · intro v hv0 hdv_lt
      rcases hinv.heap_comp v hv0 hdv_lt with h1 | ⟨h1, _, _⟩
      · exact Or.inl h1
      · omega
    · intro a ha1 _ b hab
      by_cases hau : a = uFin
      · subst hau
        have hbi_adj : Γ.Adj uFin b := by
          unfold dijkActiveGraph at hab
          split_ifs at hab
          · exact hab
          · exact hab.1
        obtain ⟨e, he_t, he_h⟩ := hbi.exists_arc uFin b hbi_adj
        have he_t' : d.tail e = uFin := he_t
        have he_h' : d.head e = b := he_h
        obtain ⟨p, hp1, hp2, hpe⟩ := henv.csr.adj_surj e
        rw [he_t'] at hp1 hp2
        have hp_act : (if useTrunc = 0 then 1 else env.2.2.2.2.2.2.getD (env.2.2.1.getD p 0) 0) = 1 := by
          rw [hpe]
          exact (dijkActive_iff_mask hd hbi henv useTrunc e).mpr (by rw [he_t', he_h']; exact hab)
        have hrel_e := hrel_u p hp1 (by rw [hce_eq, hend_eq]; exact hp2) hp_act
        rw [hpe, henv.heads_eq e, he_h', henv.ellNum_eq uFin, henv.ellNum_eq b] at hrel_e
        exact hrel_e
      · exact hinv.relaxed a ha1 (fun ⟨_, hEq⟩ => hau (Fin.ext hEq.symm)) b hab
    · simp only [OfNat.zero_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero]
      rw [hce_eq, Nat.sub_self, Nat.add_zero] at hcap; exact hcap
    · rw [if_neg (by decide : ¬ (0 = 2 ∨ 0 = 3)), Nat.add_zero,
          if_neg (by decide : ¬ (0 = 1)), if_neg (by decide : ¬ (0 = 2)),
          if_neg (by decide : ¬ (0 = 3)), Nat.add_zero]
      rw [hce_eq, Nat.sub_self] at hpot
      simp only [Nat.add_zero] at hpot
      omega

/-- Mode 3 step preservation for `DijkInv`. -/
private theorem dijkInv_step_mode3 {d : FarSetsRoundData} {Γ : SimpleGraph (Fin d.n)}
    {env : FSGraphEnv} {useTrunc : ℕ} {S : Finset (Fin d.n)}
    {rem hSz idx u du curE endE : ℕ} {dist settled hKey hVal : List ℕ}
    (hinv : DijkInv d Γ env useTrunc S (rem + 1) 3 hSz idx u du curE endE dist settled hKey hVal) :
    let st := dijkStep
      (((rem + 1, 3, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
       ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
        (dist, settled, hKey, hVal)))
    DijkInv d Γ env useTrunc S st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
      st.1.2.1.1 st.1.2.1.2.1 st.1.2.1.2.2.1 st.1.2.1.2.2.2
      st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 := by
  obtain ⟨hidx1, hidx_le, hheap3, hgp3⟩ := hinv.mode3 rfl
  have hkl := hinv.hKey_len; have hvl := hinv.hVal_len
  have hcap := hinv.cap_le
  simp only [or_true, ↓reduceIte] at hcap
  have hpot := hinv.pot_le
  simp only [or_true, ↓reduceIte] at hpot
  change (hSz + 2 * ((∑ v ∈ Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0),
      (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)) + (endE - curE))) *
      (Nat.clog 2 (d.n + d.m + 2) + 4) +
    (Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0)).card +
    (Nat.log 2 idx + 2) ≤ rem + 1 at hpot
  set par := idx / 2
  unfold dijkStep; dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  by_cases hup : 1 < idx ∧ hKey.getD idx 0 < hKey.getD par 0
  · rw [if_pos hup]; dsimp only
    rw [Nat.add_sub_cancel]
    have hpar1 : 1 ≤ par := by dsimp only [par]; omega
    have hpar_lt_idx : par < idx := by dsimp only [par]; omega
    have hidx_lt_kl : idx < hKey.length := by omega
    have hpar_lt_kl : par < hKey.length := by omega
    have hidx_lt_vl : idx < hVal.length := by omega
    have hpar_lt_vl : par < hVal.length := by omega
    set hKey' := (hKey.set idx (hKey.getD par 0)).set par (hKey.getD idx 0)
    set hVal' := (hVal.set idx (hVal.getD par 0)).set par (hVal.getD idx 0)
    have hk' : ∀ i, hKey'.getD i 0 =
        if i = par then hKey.getD idx 0
        else if i = idx then hKey.getD par 0 else hKey.getD i 0 := fun i =>
      swap_list_getD hKey idx par i (by omega) hidx_lt_kl hpar_lt_kl
    have hv' : ∀ i, hVal'.getD i 0 =
        if i = par then hVal.getD idx 0
        else if i = idx then hVal.getD par 0 else hVal.getD i 0 := fun i =>
      swap_list_getD hVal idx par i (by omega) hidx_lt_vl hpar_lt_vl
    refine ⟨by omega, hinv.dist_len, hinv.settled_len, by simp [hKey', hkl], by simp [hVal', hvl],
      hinv.dist_le, hinv.settled_01, hinv.src_zero, hinv.walk_sound, ?_, ?_, hinv.settled_mono,
      fun h => by omega, fun h => by omega, ?_, fun _ => hinv.cur_u (Or.inr rfl),
      fun a ha hne b hab => hinv.relaxed a ha (fun ⟨_, hEq⟩ => hne ⟨Or.inr rfl, hEq⟩) b hab,
      ?_, ?_⟩
    · intro i hi1 hiSz
      rw [hk' i, hv' i]
      split_ifs
      · exact hinv.heap_sound idx hidx1 hidx_le
      · exact hinv.heap_sound par hpar1 (by omega)
      · exact hinv.heap_sound i hi1 hiSz
    · intro v hv0 hdv_lt
      left
      rcases hinv.heap_comp v hv0 hdv_lt with ⟨i, hi1, hiSz, hvi, hki⟩ | ⟨h1', _, _⟩
      · by_cases hip : i = par
        · subst hip
          exact ⟨idx, hidx1, hidx_le,
            by rw [hv' idx, if_neg (by omega), if_pos rfl]; exact hvi,
            by rw [hk' idx, if_neg (by omega), if_pos rfl]; exact hki⟩
        · by_cases hia : i = idx
          · subst hia
            exact ⟨par, hpar1, by omega,
              by rw [hv' par, if_pos rfl]; exact hvi,
              by rw [hk' par, if_pos rfl]; exact hki⟩
          · exact ⟨i, hi1, hiSz,
              by rw [hv' i, if_neg hip, if_neg hia]; exact hvi,
              by rw [hk' i, if_neg hip, if_neg hia]; exact hki⟩
      · omega
    · intro _
      refine ⟨hpar1, by omega, ?_, ?_⟩
      · intro i hi2 hiSz hip
        rw [hk' (i / 2), hk' i]
        by_cases hia : i = idx
        · subst hia
          have hdiv : i / 2 = par := rfl
          rw [hdiv, if_pos rfl, if_neg (by omega), if_pos rfl]; omega
        · rw [if_neg hip, if_neg hia]
          by_cases hpi_p : i / 2 = par
          · rw [if_pos hpi_p]
            have hle := hheap3 i hi2 hiSz hia
            rw [hpi_p] at hle; omega
          · by_cases hpi_i : i / 2 = idx
            · rw [if_neg hpi_p, if_pos hpi_i]
              exact hgp3 hup.1 i hiSz hpi_i
            · rw [if_neg hpi_p, if_neg hpi_i]
              exact hheap3 i hi2 hiSz hia
      · intro hpar2 c hcSz hc_div
        have hpp_ne1 : par / 2 ≠ par := by omega
        have hpp_ne2 : par / 2 ≠ idx := by omega
        rw [hk' (par / 2), hk' c, if_neg hpp_ne1, if_neg hpp_ne2]
        have hpp : hKey.getD (par / 2) 0 ≤ hKey.getD par 0 :=
          hheap3 par hpar2 (by omega) (by omega)
        by_cases hcp : c = par
        · omega
        · rw [if_neg hcp]
          by_cases hci : c = idx
          · rw [if_pos hci]; exact hpp
          · rw [if_neg hci]
            have hc2 : 2 ≤ c := by omega
            have hpc := hheap3 c hc2 hcSz hci
            change c / 2 = par at hc_div
            rw [hc_div] at hpc; omega
    · simp only [or_true, ↓reduceIte]; exact hcap
    · rw [if_pos (Or.inr rfl), if_neg (by decide : ¬ (3 = 1)),
          if_neg (by decide : ¬ (3 = 2)), if_pos rfl]
      have hlog_div : Nat.log 2 (idx / 2) + 1 = Nat.log 2 idx := nat_log2_div2 idx hup.1
      omega
  · rw [if_neg hup]; dsimp only
    rw [Nat.add_sub_cancel]
    refine ⟨by omega, hinv.dist_len, hinv.settled_len, hkl, hvl, hinv.dist_le, hinv.settled_01,
      hinv.src_zero, hinv.walk_sound, hinv.heap_sound, ?_, hinv.settled_mono, ?_,
      fun h => by omega, fun h => by omega, fun _ => hinv.cur_u (Or.inr rfl),
      fun a ha hne b hab => hinv.relaxed a ha (fun ⟨_, hEq⟩ => hne ⟨Or.inl rfl, hEq⟩) b hab,
      ?_, ?_⟩
    · intro v hv0 hdv_lt
      rcases hinv.heap_comp v hv0 hdv_lt with h1 | ⟨h1, _, _⟩
      · exact Or.inl h1
      · omega
    · intro _ i hi2 hiSz
      by_cases hia : i = idx
      · subst hia
        have hle : ¬ hKey.getD i 0 < hKey.getD (i / 2) 0 := fun hlt => hup ⟨hi2, hlt⟩
        omega
      · exact hheap3 i hi2 hiSz hia
    · simp only [true_or, ↓reduceIte]; exact hcap
    · rw [if_pos (Or.inl rfl), if_neg (by decide : ¬ (2 = 1)), if_pos rfl]
      omega

/-- Exact specification of `msDijkstra` on `FSGraphEnv`:
1. `dist.length = d.n` and every entry is `≤ d.ellDen + 1`.
2. For every vertex `v : Fin d.n` and every threshold `t ∈ [0, 1/2]`:
   `(dist[v] : ℝ) / (2 * d.ellDen) ≤ t` iff `∃ s ∈ S, G_act.Reachable s v ∧ vertexDist G_act ℓ s v ≤ t`,
   where `S = {s | srcMask[s] = 1}` and `G_act = dijkActiveGraph Γ d.ellNum d.ellDen useTrunc`. -/
theorem msDijkstra_spec {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    (useTrunc : ℕ) (srcMask : List ℕ) :
    let dist := msDijkstra (env, useTrunc, srcMask)
    let G_act := dijkActiveGraph Γ d.ellNum d.ellDen useTrunc
    let S : Finset (Fin d.n) := Finset.univ.filter fun s => srcMask.getD s.val 0 = 1
    dist.length = d.n ∧
    (∀ v : Fin d.n, dist.getD v.val 0 ≤ d.ellDen + 1) ∧
    (∀ v : Fin d.n, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      ((dist.getD v.val 0 : ℝ) / (2 * (d.ellDen : ℝ)) ≤ t ↔
        ∃ s ∈ S, G_act.Reachable s v ∧ vertexDist G_act d.ellReal s v ≤ t)) := by
  classical
  set S : Finset (Fin d.n) := Finset.univ.filter fun s => srcMask.getD s.val 0 = 1
  -- Helper: total degree of any subset of vertices is `≤ d.m`
  have hdeg_sum_le : ∀ T : Finset (Fin d.n),
      (∑ v ∈ T, (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)) ≤ d.m := by
    intro T
    have h1 : ∑ v ∈ T, (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0) ≤
        ∑ v : Fin d.n, (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    refine h1.trans ?_
    have h2 : ∑ v : Fin d.n, (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0) =
        ∑ v : Fin d.n, (Finset.univ.filter fun e : Fin d.m => d.tail e = v).card :=
      Finset.sum_congr rfl fun v _ => henv.csr.off_deg v
    rw [h2, ← Finset.card_biUnion]
    · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  -- Step 1: Seeding invariant
  have hseed_inv : ∀ (rem v hSz : ℕ) (dist hKey hVal : List ℕ),
      v + rem = d.n → hSz ≤ v →
      dist.length = d.n → hKey.length = d.n + d.m + 2 → hVal.length = d.n + d.m + 2 →
      (∀ w : Fin d.n, dist.getD w.val 0 =
        if w.val < v ∧ srcMask.getD w.val 0 = 1 then 0 else d.ellDen + 1) →
      (∀ i, 1 ≤ i → i ≤ hSz →
        hKey.getD i 0 = 0 ∧ hVal.getD i 0 < v ∧ srcMask.getD (hVal.getD i 0) 0 = 1) →
      (∀ w : Fin d.n, w.val < v → srcMask.getD w.val 0 = 1 →
        ∃ i, 1 ≤ i ∧ i ≤ hSz ∧ hVal.getD i 0 = w.val) →
      let fin := Countdown.run dijkSeedFlag dijkSeedStep rem
        ((rem, v, hSz, d.ellDen + 1), (srcMask, dist, hKey, hVal))
      fin.1.2.2.1 ≤ d.n ∧
      fin.2.2.1.length = d.n ∧ fin.2.2.2.1.length = d.n + d.m + 2 ∧ fin.2.2.2.2.length = d.n + d.m + 2 ∧
      (∀ w : Fin d.n, fin.2.2.1.getD w.val 0 = if w ∈ S then 0 else d.ellDen + 1) ∧
      (∀ i, 1 ≤ i → i ≤ fin.1.2.2.1 →
        fin.2.2.2.1.getD i 0 = 0 ∧ fin.2.2.2.2.getD i 0 < d.n ∧
        srcMask.getD (fin.2.2.2.2.getD i 0) 0 = 1) ∧
      (∀ w : Fin d.n, w ∈ S →
        ∃ i, 1 ≤ i ∧ i ≤ fin.1.2.2.1 ∧ fin.2.2.2.2.getD i 0 = w.val) := by
    intro rem
    induction rem with
    | zero =>
      intro v hSz dist hKey hVal hvr hhSz hdl hkl hvl hd_eq hhk hcomp
      simp only [Countdown.run]
      have hv : v = d.n := by omega
      subst hv
      refine ⟨hhSz, hdl, hkl, hvl, fun w => ?_, hhk, fun w hw => ?_⟩
      · rw [hd_eq w]; simp [S, w.isLt]
      · exact hcomp w w.isLt (Finset.mem_filter.mp hw).2
    | succ rem ih =>
      intro v hSz dist hKey hVal hvr hhSz hdl hkl hvl hd_eq hhk hcomp
      simp only [Countdown.run, dijkSeedFlag, if_true]
      by_cases hsrc : srcMask.getD v 0 = 1
      · have hstep : dijkSeedStep ((rem + 1, v, hSz, d.ellDen + 1), (srcMask, dist, hKey, hVal)) =
            ((rem, v + 1, hSz + 1, d.ellDen + 1),
             (srcMask, dist.set v 0, hKey.set (hSz + 1) 0, hVal.set (hSz + 1) v)) := by
          unfold dijkSeedStep; dsimp only; rw [if_pos hsrc, Nat.add_sub_cancel]
        rw [hstep]
        have hvlt : v < d.n := by omega
        have hhSz1_lt : hSz + 1 < d.n + d.m + 2 := by omega
        refine ih (v + 1) (hSz + 1) (dist.set v 0) (hKey.set (hSz + 1) 0) (hVal.set (hSz + 1) v)
          (by omega) (by omega) (by simp [hdl]) (by simp [hkl]) (by simp [hvl]) ?_ ?_ ?_
        · intro w
          by_cases hwv : w.val = v
          · rw [hwv, getD_set_self _ _ _ _ (by omega), if_pos ⟨Nat.lt_succ_self v, hsrc⟩]
          · rw [getD_set_ne _ _ _ _ _ (Ne.symm hwv), hd_eq w]
            have hiff : (w.val < v + 1 ∧ srcMask.getD w.val 0 = 1) ↔
                (w.val < v ∧ srcMask.getD w.val 0 = 1) := by omega
            simp only [hiff]
        · intro i hi1 hiSz
          rcases Nat.lt_or_eq_of_le hiSz with hilt | rfl
          · have hne : hSz + 1 ≠ i := by omega
            rw [getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]
            have h := hhk i hi1 (by omega)
            exact ⟨h.1, by omega, h.2.2⟩
          · rw [getD_set_self _ _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)]
            exact ⟨rfl, by omega, hsrc⟩
        · intro w hwlt hws
          rcases Nat.lt_succ_iff_lt_or_eq.mp hwlt with hlt | heq
          · obtain ⟨i, hi1, hiSz, hvi⟩ := hcomp w hlt hws
            exact ⟨i, hi1, by omega, by rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hvi⟩
          · exact ⟨hSz + 1, by omega, le_rfl, by
              rw [getD_set_self _ _ _ _ (by omega)]; exact heq.symm⟩
      · have hstep : dijkSeedStep ((rem + 1, v, hSz, d.ellDen + 1), (srcMask, dist, hKey, hVal)) =
            ((rem, v + 1, hSz, d.ellDen + 1), (srcMask, dist, hKey, hVal)) := by
          unfold dijkSeedStep; dsimp only; rw [if_neg hsrc, Nat.add_sub_cancel]
        rw [hstep]
        refine ih (v + 1) hSz dist hKey hVal (by omega) (by omega) hdl hkl hvl ?_ ?_ ?_
        · intro w
          rw [hd_eq w]
          by_cases hwv : w.val = v
          · rw [hwv, if_neg (by omega), if_neg (fun h => hsrc h.2)]
          · have hiff : (w.val < v + 1 ∧ srcMask.getD w.val 0 = 1) ↔
                (w.val < v ∧ srcMask.getD w.val 0 = 1) := by omega
            simp only [hiff]
        · intro i hi1 hiSz
          have h := hhk i hi1 hiSz
          exact ⟨h.1, by omega, h.2.2⟩
        · intro w hwlt hws
          rcases Nat.lt_succ_iff_lt_or_eq.mp hwlt with hlt | heq
          · exact hcomp w hlt hws
          · rw [heq] at hws; exact absurd hws hsrc
  -- Step 2: Clean induction on `rem` using the 4 factored mode-step lemmas
  have hrun_inv : ∀ (rem mode hSz idx u du curE endE : ℕ) (dist settled hKey hVal : List ℕ),
      DijkInv d Γ env useTrunc S rem mode hSz idx u du curE endE dist settled hKey hVal →
      let fin := Countdown.run dijkFlag dijkStep rem
        (((rem, mode, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
         ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
          (dist, settled, hKey, hVal)))
      fin.2.2.1.length = d.n ∧
      (∀ v : Fin d.n, fin.2.2.1.getD v.val 0 ≤ d.ellDen + 1) ∧
      (∀ v : Fin d.n, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        ((fin.2.2.1.getD v.val 0 : ℝ) / (2 * (d.ellDen : ℝ)) ≤ t ↔
          ∃ s ∈ S, (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc).Reachable s v ∧
            vertexDist (dijkActiveGraph Γ d.ellNum d.ellDen useTrunc) d.ellReal s v ≤ t)) := by
    intro rem
    induction rem with
    | zero =>
      intro mode hSz idx u du curE endE dist settled hKey hVal hinv
      simp only [Countdown.run]
      have hpot := hinv.pot_le
      have hmode0 : mode = 0 := by
        have hm3 := hinv.mode_le
        split_ifs at hpot with h1 h2 h3 <;> omega
      have hhSz0 : hSz = 0 := by
        rw [hmode0] at hpot
        simp only [OfNat.zero_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero] at hpot
        have hM_pos : 0 < Nat.clog 2 (d.n + d.m + 2) + 4 := by omega
        have hle_mul : hSz * (Nat.clog 2 (d.n + d.m + 2) + 4) ≤ 0 := by
          have h1 := Nat.mul_le_mul_right (Nat.clog 2 (d.n + d.m + 2) + 4)
            (Nat.le_add_right hSz (2 * ∑ v ∈ Finset.univ.filter (fun v : Fin d.n => settled.getD v.val 0 = 0),
              (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0)))
          omega
        rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp hle_mul) with h | h
        · exact h
        · omega
      subst hmode0; subst hhSz0
      exact dijkInv_done hd hinv
    | succ rem ih =>
      intro mode hSz idx u du curE endE dist settled hKey hVal hinv
      simp only [Countdown.run]
      by_cases hstop : mode = 0 ∧ hSz = 0
      · have hfl : dijkFlag
            (((rem + 1, mode, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
             ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
              (dist, settled, hKey, hVal))) = 1 := by
          unfold dijkFlag; exact if_pos hstop
        rw [hfl, if_neg (by decide : ¬ (1 = 0))]
        obtain ⟨rfl, rfl⟩ := hstop
        exact dijkInv_done hd hinv
      · have hfl : dijkFlag
            (((rem + 1, mode, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
             ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
              (dist, settled, hKey, hVal))) = 0 := by
          unfold dijkFlag; exact if_neg hstop
        rw [hfl, if_pos rfl]
        have hm3 := hinv.mode_le
        by_cases h0 : mode = 0
        · subst h0
          have hstep : dijkStep
              (((rem + 1, 0, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
               ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                (dist, settled, hKey, hVal))) =
              (((rem, 1, hSz - 1, 1), (hVal.getD 1 0, hKey.getD 1 0, curE, endE),
                (d.ellDen + 1, useTrunc)),
               ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                (dist, settled, hKey.set 1 (hKey.getD hSz 0), hVal.set 1 (hVal.getD hSz 0)))) := by
            unfold dijkStep; dsimp only; rw [if_pos rfl, Nat.add_sub_cancel]
          rw [hstep]
          exact ih 1 (hSz - 1) 1 (hVal.getD 1 0) (hKey.getD 1 0) curE endE dist settled _ _
            (dijkInv_step_mode0 (by omega) hinv)
        · by_cases h1 : mode = 1
          · subst h1
            have hnext := dijkInv_step_mode1 henv hinv
            dsimp only at hnext
            set st := dijkStep
              (((rem + 1, 1, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
               ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                (dist, settled, hKey, hVal)))
            have hrem_eq : st.1.1.1 = rem := by
              dsimp only [st]; unfold dijkStep; dsimp only
              rw [if_neg (by decide), if_pos rfl]; split_ifs <;> simp
            have hconst_eq : st.1.2.2 = (d.ellDen + 1, useTrunc) ∧
                st.2.1 = (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2) := by
              dsimp only [st]; unfold dijkStep; dsimp only
              rw [if_neg (by decide), if_pos rfl]; split_ifs <;> exact ⟨rfl, rfl⟩
            change DijkInv d Γ env useTrunc S st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
              st.1.2.1.1 st.1.2.1.2.1 st.1.2.1.2.2.1 st.1.2.1.2.2.2
              st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 at hnext
            rw [hrem_eq] at hnext
            have hst_eq : st = (((rem, st.1.1.2.1, st.1.1.2.2.1, st.1.1.2.2.2),
                (st.1.2.1.1, st.1.2.1.2.1, st.1.2.1.2.2.1, st.1.2.1.2.2.2),
                (d.ellDen + 1, useTrunc)),
               ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                (st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2))) := by
              rw [← hrem_eq, ← hconst_eq.1, ← hconst_eq.2]
            rw [hst_eq]
            exact ih _ _ _ _ _ _ _ _ _ _ _ hnext
          · by_cases h2 : mode = 2
            · subst h2
              have hnext := dijkInv_step_mode2 hd hbi henv hinv
              dsimp only at hnext
              set st := dijkStep
                (((rem + 1, 2, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
                 ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                  (dist, settled, hKey, hVal)))
              have hrem_eq : st.1.1.1 = rem := by
                dsimp only [st]; unfold dijkStep; dsimp only
                rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; split_ifs <;> simp
              have hconst_eq : st.1.2.2 = (d.ellDen + 1, useTrunc) ∧
                  st.2.1 = (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2) := by
                dsimp only [st]; unfold dijkStep; dsimp only
                rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; split_ifs <;> exact ⟨rfl, rfl⟩
              change DijkInv d Γ env useTrunc S st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
                st.1.2.1.1 st.1.2.1.2.1 st.1.2.1.2.2.1 st.1.2.1.2.2.2
                st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 at hnext
              rw [hrem_eq] at hnext
              have hst_eq : st = (((rem, st.1.1.2.1, st.1.1.2.2.1, st.1.1.2.2.2),
                  (st.1.2.1.1, st.1.2.1.2.1, st.1.2.1.2.2.1, st.1.2.1.2.2.2),
                  (d.ellDen + 1, useTrunc)),
                 ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                  (st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2))) := by
                rw [← hrem_eq, ← hconst_eq.1, ← hconst_eq.2]
              rw [hst_eq]
              exact ih _ _ _ _ _ _ _ _ _ _ _ hnext
            · have h3 : mode = 3 := by omega
              subst h3
              have hnext := dijkInv_step_mode3 hinv
              dsimp only at hnext
              set st := dijkStep
                (((rem + 1, 3, hSz, idx), (u, du, curE, endE), (d.ellDen + 1, useTrunc)),
                 ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                  (dist, settled, hKey, hVal)))
              have hrem_eq : st.1.1.1 = rem := by
                dsimp only [st]; unfold dijkStep; dsimp only
                rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; split_ifs <;> simp
              have hconst_eq : st.1.2.2 = (d.ellDen + 1, useTrunc) ∧
                  st.2.1 = (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2) := by
                dsimp only [st]; unfold dijkStep; dsimp only
                rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; split_ifs <;> exact ⟨rfl, rfl⟩
              change DijkInv d Γ env useTrunc S st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
                st.1.2.1.1 st.1.2.1.2.1 st.1.2.1.2.2.1 st.1.2.1.2.2.2
                st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 at hnext
              rw [hrem_eq] at hnext
              have hst_eq : st = (((rem, st.1.1.2.1, st.1.1.2.2.1, st.1.1.2.2.2),
                  (st.1.2.1.1, st.1.2.1.2.1, st.1.2.1.2.2.1, st.1.2.1.2.2.2),
                  (d.ellDen + 1, useTrunc)),
                 ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
                  (st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2))) := by
                rw [← hrem_eq, ← hconst_eq.1, ← hconst_eq.2]
              rw [hst_eq]
              exact ih _ _ _ _ _ _ _ _ _ _ _ hnext
  -- Step 3: Connect seeding output to `hrun_inv`
  unfold msDijkstra
  dsimp only [Countdown.output, dijkRem, dijkSeedRem]
  rw [henv.n_eq, henv.m_eq, henv.ellDen_eq]
  have hseed := hseed_inv d.n 0 0 (List.replicate d.n (d.ellDen + 1))
    (List.replicate (d.n + d.m + 2) 0) (List.replicate (d.n + d.m + 2) 0)
    (by omega) le_rfl List.length_replicate List.length_replicate List.length_replicate
    (fun w => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact w.isLt),
          List.getElem_replicate]; simp)
    (fun _ h1 h2 => by omega)
    (fun _ h => by omega)
  set seeded := Countdown.run dijkSeedFlag dijkSeedStep d.n
    ((d.n, 0, 0, d.ellDen + 1), (srcMask, List.replicate d.n (d.ellDen + 1),
      List.replicate (d.n + d.m + 2) 0, List.replicate (d.n + d.m + 2) 0))
  obtain ⟨hhSz0_le, hd0_len, hk0_len, hv0_len, hd0_eq, hh0_snd, hh0_comp⟩ := hseed
  set rem0 := 2 * (d.n + d.m + 1) * (Nat.clog 2 (d.n + d.m + 2) + 5)
  refine hrun_inv rem0 0 seeded.1.2.2.1 1 0 0 0 0 seeded.2.2.1 (List.replicate d.n 0)
    seeded.2.2.2.1 seeded.2.2.2.2 ?_
  have hset0_get : ∀ v : Fin d.n, (List.replicate d.n 0).getD v.val 0 = 0 := fun v => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt), List.getElem_replicate]
  refine ⟨by omega, hd0_len, List.length_replicate, hk0_len, hv0_len,
    fun v => by rw [hd0_eq v]; split_ifs <;> omega,
    fun v => Or.inl (hset0_get v),
    fun v hv => by rw [hd0_eq v, if_pos hv],
    fun v hlt => by
      rw [hd0_eq v] at hlt ⊢
      by_cases hvS : v ∈ S
      · rw [if_pos hvS]; exact ⟨v, hvS, SimpleGraph.Walk.nil, rfl⟩
      · rw [if_neg hvS] at hlt; omega,
    fun i hi1 hiSz => by
      obtain ⟨hk0, hv_lt, hsrc1⟩ := hh0_snd i hi1 hiSz
      have hvS : (⟨seeded.2.2.2.2.getD i 0, hv_lt⟩ : Fin d.n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc1⟩
      have hdv := hd0_eq ⟨seeded.2.2.2.2.getD i 0, hv_lt⟩
      rw [if_pos hvS] at hdv
      dsimp only at hdv
      exact ⟨hv_lt, by omega⟩,
    fun v _ hlt => by
      left
      have hvS : v ∈ S := by
        rw [hd0_eq v] at hlt
        by_contra hnot; rw [if_neg hnot] at hlt; omega
      obtain ⟨i, hi1, hiSz, hvi⟩ := hh0_comp v hvS
      exact ⟨i, hi1, hiSz, hvi, by rw [(hh0_snd i hi1 hiSz).1, hd0_eq v, if_pos hvS]⟩,
    fun a _ ha1 _ => by rw [hset0_get a] at ha1; omega,
    fun _ i hi2 hiSz => by
      rw [(hh0_snd (i / 2) (by omega) (by omega)).1, (hh0_snd i (by omega) hiSz).1],
    fun h => by omega, fun h => by omega, fun h => by omega,
    fun a ha1 => by rw [hset0_get a] at ha1; omega, ?_, ?_⟩
  · simp only [OfNat.zero_ne_ofNat, or_self, ↓reduceIte, Nat.add_zero]
    have hdeg := hdeg_sum_le (Finset.univ.filter fun v : Fin d.n => (List.replicate d.n 0).getD v.val 0 = 0)
    omega
  · rw [if_neg (by decide : ¬ (0 = 2 ∨ 0 = 3)), Nat.add_zero,
        if_neg (by decide : ¬ (0 = 1)), if_neg (by decide : ¬ (0 = 2)),
        if_neg (by decide : ¬ (0 = 3)), Nat.add_zero]
    have hdeg := hdeg_sum_le (Finset.univ.filter fun v : Fin d.n => (List.replicate d.n 0).getD v.val 0 = 0)
    have hcard : (Finset.univ.filter fun v : Fin d.n => (List.replicate d.n 0).getD v.val 0 = 0).card ≤ d.n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hsum_le : seeded.1.2.2.1 + 2 * ∑ v ∈ Finset.univ.filter
        (fun v : Fin d.n => (List.replicate d.n 0).getD v.val 0 = 0),
        (env.2.1.getD (v.val + 1) 0 - env.2.1.getD v.val 0) ≤ 2 * (d.n + d.m + 1) := by omega
    set lg := Nat.clog 2 (d.n + d.m + 2)
    have h1 := Nat.mul_le_mul_right (lg + 4) hsum_le
    dsimp only [rem0, lg] at h1 ⊢
    nlinarith

/-! ## Section 3: Compiled `O(n + m)` Connected-Components BFS (`compBFSRegion`) -/

/-- Bilinear polynomial `Envelope` (`5 * m * (i + 1) + 4 * i`) for loops with mass accumulators. -/
private def fsBilinEnv : Envelope where
  eval m i := 5 * m * (i + 1) + 4 * i
  mono hm hi := Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 5 hm) (Nat.add_le_add_right hi 1))
    (Nat.mul_le_mul_left 4 hi)
  covers _ _ := by nlinarith
  small := by
    intro A _ f g hf hg
    letI := hf; letI := hg
    have h1 : Growth (fun x => 5 * f x) := by
      have : (fun x => 5 * f x) = (fun x => f x + (f x + (f x + (f x + f x)))) := by
        funext x; omega
      rw [this]; infer_instance
    have h2 : Growth (fun x => 4 * g x) := by
      have : (fun x => 4 * g x) = (fun x => g x + (g x + (g x + g x))) := by
        funext x; omega
      rw [this]; infer_instance
    have h3 : Growth (fun x => (5 * f x) * (g x + 1)) := Growth.mul
    exact Growth.add

private abbrev CompBFSScalars :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
-- `((rem, scanV, qHead, qTail), (curE, endE, curStart, curMass),`
-- ` (accMass, inS1, heavyFlag, heavyStart, heavyEnd), (n, M', piTotal))`

private abbrev CompBFSArrays :=
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ)
-- `((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis, compQ, s1Mask, s2Mask))`

private abbrev CompBFSState := CompBFSScalars × CompBFSArrays

private def compBFSRem (s : CompBFSState) : ℕ := s.1.1.1

private def compBFSFlag (s : CompBFSState) : ℕ :=
  let scanV := s.1.1.2.1; let qHead := s.1.1.2.2.1; let qTail := s.1.1.2.2.2
  let curStart := s.1.2.1.2.2.1
  let heavyFlag := s.1.2.2.1.2.2.1
  let n := s.1.2.2.2.1
  if heavyFlag = 1 ∨ (qHead = qTail ∧ n ≤ scanV ∧ curStart = qTail) then 1 else 0

private def compBFSStep (s : CompBFSState) : CompBFSState :=
  let rem := s.1.1.1; let scanV := s.1.1.2.1
  let qHead := s.1.1.2.2.1; let qTail := s.1.1.2.2.2
  let curE := s.1.2.1.1; let endE := s.1.2.1.2.1
  let curStart := s.1.2.1.2.2.1; let curMass := s.1.2.1.2.2.2
  let accMass := s.1.2.2.1.1; let inS1 := s.1.2.2.1.2.1
  let heavyFlag := s.1.2.2.1.2.2.1; let heavyStart := s.1.2.2.1.2.2.2.1
  let heavyEnd := s.1.2.2.1.2.2.2.2
  let n := s.1.2.2.2.1; let M' := s.1.2.2.2.2.1; let piTot := s.1.2.2.2.2.2
  let off := s.2.1.1; let adj := s.2.1.2.1; let heads := s.2.1.2.2.1
  let piNum := s.2.1.2.2.2.1; let truncMask := s.2.1.2.2.2.2
  let UMask := s.2.2.1.1; let YMask := s.2.2.1.2.1; let WMask := s.2.2.1.2.2
  let vis := s.2.2.2.1; let compQ := s.2.2.2.2.1
  let s1 := s.2.2.2.2.2.1; let s2 := s.2.2.2.2.2.2
  if qHead < qTail then
    if curE < endE then
      let e := adj.getD curE 0
      let w := heads.getD e 0
      if truncMask.getD e 0 = 1 ∧ UMask.getD w 0 = 1 ∧ vis.getD w 0 = 0 then
        let vis' := vis.set w 1
        let compQ' := compQ.set qTail w
        let isY := YMask.getD w 0
        let isW := WMask.getD w 0
        let s1' := if isY = 1 ∧ inS1 = 1 then s1.set w 1 else s1
        let s2' := if isY = 1 ∧ inS1 = 0 then s2.set w 1 else s2
        let curMass' := if isY = 1 ∧ isW = 1 then curMass + piNum.getD w 0 else curMass
        (((rem - 1, scanV, qHead, qTail + 1), (curE + 1, endE, curStart, curMass'),
          (accMass, inS1, heavyFlag, heavyStart, heavyEnd), (n, M', piTot)),
         ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis', compQ', s1', s2')))
      else
        (((rem - 1, scanV, qHead, qTail), (curE + 1, endE, curStart, curMass),
          (accMass, inS1, heavyFlag, heavyStart, heavyEnd), (n, M', piTot)),
         ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis, compQ, s1, s2)))
    else
      let qHead' := qHead + 1
      let vNext := compQ.getD qHead' 0
      let curE' := if qHead' < qTail then off.getD vNext 0 else 0
      let endE' := if qHead' < qTail then off.getD (vNext + 1) 0 else 0
      (((rem - 1, scanV, qHead', qTail), (curE', endE', curStart, curMass),
        (accMass, inS1, heavyFlag, heavyStart, heavyEnd), (n, M', piTot)),
       ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis, compQ, s1, s2)))
  else if curStart < qTail then
    if piTot < 8 * M' * curMass then
      (((rem - 1, scanV, qHead, qTail), (curE, endE, curStart, curMass),
        (accMass, inS1, 1, curStart, qTail), (n, M', piTot)),
       ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis, compQ, s1, s2)))
    else
      let accMass' := if inS1 = 1 then accMass + curMass else accMass
      (((rem - 1, scanV, qHead, qTail), (curE, endE, qTail, 0),
        (accMass', inS1, heavyFlag, heavyStart, heavyEnd), (n, M', piTot)),
       ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis, compQ, s1, s2)))
  else if scanV < n then
    if UMask.getD scanV 0 = 1 ∧ vis.getD scanV 0 = 0 then
      let inS1' := if 8 * M' * accMass ≤ piTot then 1 else 0
      let vis' := vis.set scanV 1
      let compQ' := compQ.set qTail scanV
      let isY := YMask.getD scanV 0
      let isW := WMask.getD scanV 0
      let s1' := if isY = 1 ∧ inS1' = 1 then s1.set scanV 1 else s1
      let s2' := if isY = 1 ∧ inS1' = 0 then s2.set scanV 1 else s2
      let curMass' := if isY = 1 ∧ isW = 1 then piNum.getD scanV 0 else 0
      let curE' := off.getD scanV 0
      let endE' := off.getD (scanV + 1) 0
      (((rem - 1, scanV + 1, qHead, qTail + 1), (curE', endE', qTail, curMass'),
        (accMass, inS1', heavyFlag, heavyStart, heavyEnd), (n, M', piTot)),
       ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis', compQ', s1', s2')))
    else
      (((rem - 1, scanV + 1, qHead, qTail), (curE, endE, curStart, curMass),
        (accMass, inS1, heavyFlag, heavyStart, heavyEnd), (n, M', piTot)),
       ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis, compQ, s1, s2)))
  else
    (((rem - 1, scanV, qHead, qTail), (curE, endE, curStart, curMass),
      (accMass, inS1, heavyFlag, heavyStart, heavyEnd), (n, M', piTot)),
     ((off, adj, heads, piNum, truncMask), (UMask, YMask, WMask), (vis, compQ, s1, s2)))

private noncomputable def compBFSStepReg : VerifiedRegion compBFSStep :=
  verified_action(compBFSStep)

private noncomputable def compBFSProbe : CheckedProbe (Countdown.more compBFSRem compBFSFlag) :=
  compile_checked_probe(Countdown.more compBFSRem compBFSFlag)

private def compBFSBound : IterationBound (Kernel.call compBFSStep compBFSStepReg.plan.cost) where
  cap := fsBilinEnv
  inv m k s :=
    0 < m ∧
    SizeOK (m + k) s.1.1.1 ∧ SizeOK (m + k) s.1.1.2.1 ∧
    SizeOK (m + k) s.1.1.2.2.1 ∧ SizeOK (m + k) s.1.1.2.2.2 ∧
    SizeOK (m + k) s.1.2.1.1 ∧ SizeOK m s.1.2.1.2.1 ∧
    SizeOK (m + k) s.1.2.1.2.2.1 ∧ SizeOK (m * (k + 1) + m) s.1.2.1.2.2.2 ∧
    SizeOK (m * (k + 1) + m) s.1.2.2.1.1 ∧ SizeOK (m + 2) s.1.2.2.1.2.1 ∧
    SizeOK (m + 2) s.1.2.2.1.2.2.1 ∧ SizeOK (m + k) s.1.2.2.1.2.2.2.1 ∧
    SizeOK (m + k) s.1.2.2.1.2.2.2.2 ∧
    SizeOK m s.1.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧
    SizeOK (m + 2) s.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.1 ∧
    SizeOK (m + 2) s.2.2.2.2.2.1 ∧ SizeOK (m + 2) s.2.2.2.2.2.2 ∧
    s.1.2.1.2.2.2 + s.1.2.2.1.1 < m * (k + 1) + m
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h111, h112⟩ := SizeOK.pair_iff.mp h11
    obtain ⟨h1121, h1122⟩ := SizeOK.pair_iff.mp h112
    obtain ⟨h11221, h11222⟩ := SizeOK.pair_iff.mp h1122
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1211, h1212⟩ := SizeOK.pair_iff.mp h121
    obtain ⟨h12121, h12122⟩ := SizeOK.pair_iff.mp h1212
    obtain ⟨h121221, h121222⟩ := SizeOK.pair_iff.mp h12122
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12211, h12212⟩ := SizeOK.pair_iff.mp h1221
    obtain ⟨h122121, h122122⟩ := SizeOK.pair_iff.mp h12212
    obtain ⟨h1221221, h1221222⟩ := SizeOK.pair_iff.mp h122122
    obtain ⟨h12212221, h12212222⟩ := SizeOK.pair_iff.mp h1221222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h111; omega
    have hcm : s.1.2.1.2.2.2 < m := SizeOK.nat_iff.mp h121222
    have ham : s.1.2.2.1.1 < m := SizeOK.nat_iff.mp h12211
    have hm2 : m * (0 + 1) + m = m + m := by ring
    exact ⟨hm, h111.widen (by omega), h1121.widen (by omega), h11221.widen (by omega),
      h11222.widen (by omega), h1211.widen (by omega), h12121, h121221.widen (by omega),
      h121222.widen (by omega), h12211.widen (by omega), h122121.widen (by omega),
      h1221221.widen (by omega), h12212221.widen (by omega), h12212222.widen (by omega),
      h1222, h21, h221, h2221.widen (by omega), h22221.widen (by omega),
      h222221.widen (by omega), h222222.widen (by omega), by omega⟩
  step := by
    intro m k s y j hst hrun
    rcases hrun with ⟨rfl, _⟩
    obtain ⟨hm, hrem, hsc, hqh, hqt, hce, hee, hcs, hcm, ham, hin, hhf, hhs, hhe,
      hmeta, hgarr, hmask, hvis, hcq, hs1, hs2, hsum⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem; have hscv := SizeOK.nat_iff.mp hsc
    have hqhv := SizeOK.nat_iff.mp hqh; have hqtv := SizeOK.nat_iff.mp hqt
    have hcev := SizeOK.nat_iff.mp hce; have hcsv := SizeOK.nat_iff.mp hcs
    have hcmv := SizeOK.nat_iff.mp hcm; have hamv := SizeOK.nat_iff.mp ham
    have hmk_step : m * (k + 1 + 1) + m = m * (k + 1) + m + m := by ring
    have hmk_le : m * (k + 1) + m ≤ m * (k + 1 + 1) + m := by omega
    have hmk1_le : m + k ≤ m + (k + 1) := by omega
    have hoff := (SizeOK.pair_iff.mp hgarr).1
    have hheads := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hgarr).2).2).1
    have hpi := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hgarr).2).2).2).1
    unfold compBFSStep; dsimp only
    by_cases h1 : s.1.1.2.2.1 < s.1.1.2.2.2
    · rw [if_pos h1]
      by_cases h2 : s.1.2.1.1 < s.1.2.1.2.1
      · rw [if_pos h2]
        set e := s.2.1.2.1.getD s.1.2.1.1 0
        set w := s.2.1.2.2.1.getD e 0
        by_cases h3 : s.2.1.2.2.2.2.getD e 0 = 1 ∧ s.2.2.1.1.getD w 0 = 1 ∧ s.2.2.2.1.getD w 0 = 0
        · rw [if_pos h3]; dsimp only
          have hw : w < m := sizeOK_getD_lt hheads hm e
          have hpiw : s.2.1.2.2.2.1.getD w 0 < m := sizeOK_getD_lt hpi hm w
          have hcm'_lt : (if s.2.2.1.2.1.getD w 0 = 1 ∧ s.2.2.1.2.2.getD w 0 = 1
              then s.1.2.1.2.2.2 + s.2.1.2.2.2.1.getD w 0 else s.1.2.1.2.2.2) +
              s.1.2.2.1.1 < m * (k + 1 + 1) + m := by
            split_ifs <;> omega
          have hs1' : SizeOK (m + 2)
              (if s.2.2.1.2.1.getD w 0 = 1 ∧ s.1.2.2.1.2.1 = 1 then s.2.2.2.2.2.1.set w 1
               else s.2.2.2.2.2.1) := by
            split_ifs
            · exact SizeOK.rowSet hs1 (SizeOK.nat_iff.mpr (by omega))
            · exact hs1
          have hs2' : SizeOK (m + 2)
              (if s.2.2.1.2.1.getD w 0 = 1 ∧ s.1.2.2.1.2.1 = 0 then s.2.2.2.2.2.2.set w 1
               else s.2.2.2.2.2.2) := by
            split_ifs
            · exact SizeOK.rowSet hs2 (SizeOK.nat_iff.mpr (by omega))
            · exact hs2
          have hw_lt : w < m + (k + 1) := by omega
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hsc.widen hmk1_le, hqh.widen hmk1_le,
            SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hee, hcs.widen hmk1_le,
            SizeOK.nat_iff.mpr (by omega), ham.widen hmk_le, hin, hhf, hhs.widen hmk1_le,
            hhe.widen hmk1_le, hmeta, hgarr, hmask,
            SizeOK.rowSet hvis (SizeOK.nat_iff.mpr (by omega)),
            SizeOK.rowSet (hcq.widen hmk1_le) (SizeOK.nat_iff.mpr hw_lt),
            hs1', hs2', hcm'_lt⟩
        · rw [if_neg h3]; dsimp only
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hsc.widen hmk1_le, hqh.widen hmk1_le,
            hqt.widen hmk1_le, SizeOK.nat_iff.mpr (by omega), hee, hcs.widen hmk1_le,
            hcm.widen hmk_le, ham.widen hmk_le, hin, hhf, hhs.widen hmk1_le,
            hhe.widen hmk1_le, hmeta, hgarr, hmask, hvis, hcq.widen hmk1_le, hs1, hs2,
            by omega⟩
      · rw [if_neg h2]; dsimp only
        have hc' : (if s.1.1.2.2.1 + 1 < s.1.1.2.2.2
            then s.2.1.1.getD (s.2.2.2.2.1.getD (s.1.1.2.2.1 + 1) 0) 0 else 0) < m + (k + 1) := by
          split_ifs
          · have htmp : s.2.1.1.getD (s.2.2.2.2.1.getD (s.1.1.2.2.1 + 1) 0) 0 < m :=
              sizeOK_getD_lt hoff hm (s.2.2.2.2.1.getD (s.1.1.2.2.1 + 1) 0)
            omega
          · omega
        have he' : (if s.1.1.2.2.1 + 1 < s.1.1.2.2.2
            then s.2.1.1.getD (s.2.2.2.2.1.getD (s.1.1.2.2.1 + 1) 0 + 1) 0 else 0) < m := by
          split_ifs
          · exact sizeOK_getD_lt hoff hm (s.2.2.2.2.1.getD (s.1.1.2.2.1 + 1) 0 + 1)
          · omega
        exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hsc.widen hmk1_le,
          SizeOK.nat_iff.mpr (by omega), hqt.widen hmk1_le, SizeOK.nat_iff.mpr hc',
          SizeOK.nat_iff.mpr he', hcs.widen hmk1_le, hcm.widen hmk_le,
          ham.widen hmk_le, hin, hhf, hhs.widen hmk1_le, hhe.widen hmk1_le,
          hmeta, hgarr, hmask, hvis, hcq.widen hmk1_le, hs1, hs2, by omega⟩
    · rw [if_neg h1]
      by_cases h2 : s.1.2.1.2.2.1 < s.1.1.2.2.2
      · rw [if_pos h2]
        by_cases h3 : s.1.2.2.2.2.2 < 8 * s.1.2.2.2.2.1 * s.1.2.1.2.2.2
        · rw [if_pos h3]; dsimp only
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hsc.widen hmk1_le, hqh.widen hmk1_le,
            hqt.widen hmk1_le, hce.widen hmk1_le, hee, hcs.widen hmk1_le,
            hcm.widen hmk_le, ham.widen hmk_le, hin, SizeOK.nat_iff.mpr (by omega),
            hcs.widen hmk1_le, hqt.widen hmk1_le, hmeta, hgarr, hmask, hvis,
            hcq.widen hmk1_le, hs1, hs2, by omega⟩
        · rw [if_neg h3]; dsimp only
          have ham'_lt : (if s.1.2.2.1.2.1 = 1 then s.1.2.2.1.1 + s.1.2.1.2.2.2 else s.1.2.2.1.1) <
              m * (k + 1 + 1) + m := by split_ifs <;> omega
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hsc.widen hmk1_le, hqh.widen hmk1_le,
            hqt.widen hmk1_le, hce.widen hmk1_le, hee, hqt.widen hmk1_le,
            SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr ham'_lt, hin, hhf,
            hhs.widen hmk1_le, hhe.widen hmk1_le, hmeta, hgarr, hmask, hvis,
            hcq.widen hmk1_le, hs1, hs2, by omega⟩
      · rw [if_neg h2]
        by_cases h3 : s.1.1.2.1 < s.1.2.2.2.1
        · rw [if_pos h3]
          by_cases h4 : s.2.2.1.1.getD s.1.1.2.1 0 = 1 ∧ s.2.2.2.1.getD s.1.1.2.1 0 = 0
          · rw [if_pos h4]; dsimp only
            have hpiv : s.2.1.2.2.2.1.getD s.1.1.2.1 0 < m := sizeOK_getD_lt hpi hm s.1.1.2.1
            have hc0 : s.2.1.1.getD s.1.1.2.1 0 < m := sizeOK_getD_lt hoff hm s.1.1.2.1
            have he0 : s.2.1.1.getD (s.1.1.2.1 + 1) 0 < m := sizeOK_getD_lt hoff hm (s.1.1.2.1 + 1)
            set inS1' := if 8 * s.1.2.2.2.2.1 * s.1.2.2.1.1 ≤ s.1.2.2.2.2.2 then 1 else 0
            have hin' : SizeOK (m + 2) inS1' := SizeOK.nat_iff.mpr (by dsimp only [inS1']; split_ifs <;> omega)
            have hs1' : SizeOK (m + 2)
                (if s.2.2.1.2.1.getD s.1.1.2.1 0 = 1 ∧ inS1' = 1 then s.2.2.2.2.2.1.set s.1.1.2.1 1
                 else s.2.2.2.2.2.1) := by
              split_ifs
              · exact SizeOK.rowSet hs1 (SizeOK.nat_iff.mpr (by omega))
              · exact hs1
            have hs2' : SizeOK (m + 2)
                (if s.2.2.1.2.1.getD s.1.1.2.1 0 = 1 ∧ inS1' = 0 then s.2.2.2.2.2.2.set s.1.1.2.1 1
                 else s.2.2.2.2.2.2) := by
              split_ifs
              · exact SizeOK.rowSet hs2 (SizeOK.nat_iff.mpr (by omega))
              · exact hs2
            have hcm'_sum : (if s.2.2.1.2.1.getD s.1.1.2.1 0 = 1 ∧ s.2.2.1.2.2.getD s.1.1.2.1 0 = 1
                then s.2.1.2.2.2.1.getD s.1.1.2.1 0 else 0) + s.1.2.2.1.1 < m * (k + 1 + 1) + m := by
              split_ifs <;> omega
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              hqh.widen hmk1_le, SizeOK.nat_iff.mpr (by omega),
              (SizeOK.nat_iff.mpr hc0).widen (by omega), SizeOK.nat_iff.mpr he0,
              hqt.widen hmk1_le, SizeOK.nat_iff.mpr (by omega), ham.widen hmk_le,
              hin', hhf, hhs.widen hmk1_le, hhe.widen hmk1_le, hmeta, hgarr, hmask,
              SizeOK.rowSet hvis (SizeOK.nat_iff.mpr (by omega)),
              SizeOK.rowSet (hcq.widen hmk1_le) (SizeOK.nat_iff.mpr (by omega)),
              hs1', hs2', hcm'_sum⟩
          · rw [if_neg h4]; dsimp only
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              hqh.widen hmk1_le, hqt.widen hmk1_le, hce.widen hmk1_le, hee,
              hcs.widen hmk1_le, hcm.widen hmk_le, ham.widen hmk_le, hin, hhf,
              hhs.widen hmk1_le, hhe.widen hmk1_le, hmeta, hgarr, hmask, hvis,
              hcq.widen hmk1_le, hs1, hs2, by omega⟩
        · rw [if_neg h3]; dsimp only
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hsc.widen hmk1_le, hqh.widen hmk1_le,
            hqt.widen hmk1_le, hce.widen hmk1_le, hee, hcs.widen hmk1_le,
            hcm.widen hmk_le, ham.widen hmk_le, hin, hhf, hhs.widen hmk1_le,
            hhe.widen hmk1_le, hmeta, hgarr, hmask, hvis, hcq.widen hmk1_le, hs1, hs2,
            by omega⟩
  fits := by
    intro m k s _ ⟨hm, hrem, hsc, hqh, hqt, hce, hee, hcs, hcm, ham, hin, hhf, hhs, hhe,
      hmeta, hgarr, hmask, hvis, hcq, hs1, hs2, _⟩
    change SizeOK (5 * m * (k + 1) + 4 * k) s
    have hmk_ge : m * (k + 1) ≥ m := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
    have h1 : m + k ≤ 5 * m * (k + 1) + 4 * k := by
      have : m ≤ 5 * m * (k + 1) := by
        calc m ≤ m * (k + 1) := hmk_ge
          _ ≤ 5 * (m * (k + 1)) := by omega
          _ = 5 * m * (k + 1) := by ring
      omega
    have h2 : m + 2 ≤ 5 * m * (k + 1) + 4 * k := by
      have : 5 * m * (k + 1) ≥ 5 * m := by
        calc 5 * m = 5 * m * 1 := (Nat.mul_one _).symm
          _ ≤ 5 * m * (k + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le k))
      omega
    have h3 : m * (k + 1) + m ≤ 5 * m * (k + 1) + 4 * k := by
      have : 2 * (m * (k + 1)) ≤ 5 * m * (k + 1) := by
        calc 2 * (m * (k + 1)) ≤ 5 * (m * (k + 1)) := by omega
          _ = 5 * m * (k + 1) := by ring
      omega
    have h4 : m ≤ 5 * m * (k + 1) + 4 * k := by omega
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hrem.widen h1, SizeOK.pair_iff.mpr ⟨hsc.widen h1,
          SizeOK.pair_iff.mpr ⟨hqh.widen h1, hqt.widen h1⟩⟩⟩,
         SizeOK.pair_iff.mpr
          ⟨SizeOK.pair_iff.mpr ⟨hce.widen h1, SizeOK.pair_iff.mpr ⟨hee.widen h4,
            SizeOK.pair_iff.mpr ⟨hcs.widen h1, hcm.widen h3⟩⟩⟩,
           SizeOK.pair_iff.mpr
            ⟨SizeOK.pair_iff.mpr ⟨ham.widen h3, SizeOK.pair_iff.mpr ⟨hin.widen h2,
              SizeOK.pair_iff.mpr ⟨hhf.widen h2, SizeOK.pair_iff.mpr ⟨hhs.widen h1, hhe.widen h1⟩⟩⟩⟩,
             hmeta.widen h4⟩⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨hgarr.widen h4,
         SizeOK.pair_iff.mpr ⟨hmask.widen h4,
          SizeOK.pair_iff.mpr ⟨hvis.widen h2, SizeOK.pair_iff.mpr ⟨hcq.widen h1,
            SizeOK.pair_iff.mpr ⟨hs1.widen h2, hs2.widen h2⟩⟩⟩⟩⟩⟩

private instance : Growth compBFSRem := by unfold compBFSRem; infer_instance

private noncomputable def compBFSLoopReg :
    VerifiedRegion (Countdown.output compBFSRem compBFSFlag compBFSStep) :=
  VerifiedRegion.countdown compBFSRem compBFSFlag compBFSStep compBFSStepReg compBFSProbe
    (fun s _ => by
      unfold compBFSRem compBFSStep; dsimp only
      split_ifs <;> rfl) compBFSBound

/-- Input to `compBFS`: `(env, (M', UMask, YMask, WMask))`. -/
abbrev CompBFSIn := FSGraphEnv × (ℕ × List ℕ × List ℕ × List ℕ)

/-- Output of `compBFS`: `((heavyFlag, heavyStart, heavyEnd), (compQ, s1Mask, s2Mask))`. -/
abbrev CompBFSOut := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

def compBFS (x : CompBFSIn) : CompBFSOut :=
  let env := x.1; let M' := x.2.1
  let UMask := x.2.2.1; let YMask := x.2.2.2.1; let WMask := x.2.2.2.2
  let n := env.1.1; let m := env.1.2.1; let piTot := env.1.2.2.2.1
  let rem0 := 3 * n + m + 2
  let init : CompBFSState :=
    (((rem0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0, 0), (n, M', piTot)),
     ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2.2),
      (UMask, YMask, WMask),
      (List.replicate n 0, List.replicate n 0, List.replicate n 0, List.replicate n 0)))
  let fin := Countdown.output compBFSRem compBFSFlag compBFSStep init
  ((fin.1.2.2.1.2.2.1, fin.1.2.2.1.2.2.2.1, fin.1.2.2.1.2.2.2.2),
   (fin.2.2.2.2.1, fin.2.2.2.2.2.1, fin.2.2.2.2.2.2))

noncomputable def compBFSRegion : VerifiedRegion compBFS :=
  ((verified_moving_action (fun x : CompBFSIn => (x.1.1.1, x)))
    |>.thenDo (zerosRegion.first CompBFSIn)
    |>.thenDo (verified_moving_action (fun z : List ℕ × CompBFSIn => (z.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × CompBFSIn))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × CompBFSIn) => (z.2.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × CompBFSIn))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × List ℕ × CompBFSIn) => (z.2.2.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × List ℕ × CompBFSIn))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × List ℕ × List ℕ × CompBFSIn) =>
        let s2 := z.1; let s1 := z.2.1; let compQ := z.2.2.1; let vis := z.2.2.2.1
        let x := z.2.2.2.2
        let env := x.1; let M' := x.2.1
        let UMask := x.2.2.1; let YMask := x.2.2.2.1; let WMask := x.2.2.2.2
        let n := env.1.1; let m := env.1.2.1; let piTot := env.1.2.2.2.1
        ((((3 * n + m + 2, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0, 0), (n, M', piTot)),
          ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2.2),
           (UMask, YMask, WMask), (vis, compQ, s1, s2))) : CompBFSState)))
    |>.thenDo compBFSLoopReg
    |>.thenDo (verified_moving_action (fun fin : CompBFSState =>
      ((fin.1.2.2.1.2.2.1, fin.1.2.2.1.2.2.2.1, fin.1.2.2.1.2.2.2.2),
       (fin.2.2.2.2.1, fin.2.2.2.2.2.1, fin.2.2.2.2.2.2))))).congr (fun _ => rfl)

private theorem compBFSRegion_cost (x : CompBFSIn) :
    compBFSRegion.plan.cost x ≤ 34 * x.1.1.1 + 4 * x.1.1.2.1 + 40 := by
  dsimp only [compBFSRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  set n := x.1.1.1; set m := x.1.1.2.1
  have hloop : ∀ s : CompBFSState, compBFSLoopReg.plan.cost s ≤ 3 * s.1.1.1 + 1 := fun s =>
    countdown_charge_le_const_one compBFSFlag compBFSStep s.1.1.1 s
  have h0 := hloop (((3 * n + m + 2, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0, 0), n, x.2.1, x.1.1.2.2.2.1),
    (x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.2), (x.2.2.1, x.2.2.2.1, x.2.2.2.2),
    List.replicate n 0, List.replicate n 0, List.replicate n 0, List.replicate n 0)
  dsimp only at h0
  omega

/-! ### 3.2 Exact Specification of `compBFS` -/

/-- Convenience abbreviation for the `1/48`-truncated graph of `Γ` under `d.ellReal`. -/
private noncomputable def fsTruncG (d : FarSetsRoundData) (Γ : SimpleGraph (Fin d.n)) :
    SimpleGraph (Fin d.n) :=
  truncGraph Γ d.ellReal (1 / 48)

private theorem fsTruncMask_iff_adj {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env) (e : Fin d.m) :
    env.2.2.2.2.2.2.getD e.val 0 = 1 ↔ (fsTruncG d Γ).Adj (d.tail e) (d.head e) := by
  have h := dijkActive_iff_mask hd hbi henv 1 e
  unfold dijkActiveGraph at h
  rw [if_neg (by decide : ¬ (1 = 0))] at h
  exact h

/-- Prefix vertex set `{compQ[start + k] | k < len}` for `compBFS`. -/
private def compPrefixSet (n : ℕ) (compQ : List ℕ) (start len : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ k < len, compQ.getD (start + k) 0 = v.val

/-- Sum of CSR out-degrees over an injective queue prefix `compQ[0..qHead)` plus current scanned edges. -/
private def compBFSScanned (off compQ : List ℕ) (qHead qTail curE : ℕ) : ℕ :=
  (∑ k ∈ Finset.range qHead, (off.getD (compQ.getD k 0 + 1) 0 - off.getD (compQ.getD k 0) 0)) +
    (if qHead < qTail then curE - off.getD (compQ.getD qHead 0) 0 else 0)

private theorem compBFSScanned_le_m {d : FarSetsRoundData} {off adj : List ℕ}
    (hcsr : CSRSpec d.tail off adj)
    {compQ : List ℕ} {qHead qTail curE endE : ℕ}
    (hqh_le : qHead ≤ qTail) (hqt_le : qTail ≤ d.n)
    (hq_lt : ∀ k < qTail, compQ.getD k 0 < d.n)
    (hq_inj : ∀ k₁ < qTail, ∀ k₂ < qTail, compQ.getD k₁ 0 = compQ.getD k₂ 0 → k₁ = k₂)
    (hcur : qHead < qTail →
      off.getD (compQ.getD qHead 0) 0 ≤ curE ∧ curE ≤ endE ∧
      endE = off.getD (compQ.getD qHead 0 + 1) 0) :
    compBFSScanned off compQ qHead qTail curE ≤ d.m := by
  unfold compBFSScanned
  have hsum_range : ∀ t ≤ qTail,
      (∑ k ∈ Finset.range t, (off.getD (compQ.getD k 0 + 1) 0 - off.getD (compQ.getD k 0) 0)) ≤ d.m := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have hn_pos : 0 < d.n := by omega
      let f : ℕ → Fin d.n := fun k => if hk : k < qTail then ⟨compQ.getD k 0, hq_lt k hk⟩ else ⟨0, hn_pos⟩
      have hf_eq : ∀ k ∈ Finset.range t,
          off.getD (compQ.getD k 0 + 1) 0 - off.getD (compQ.getD k 0) 0 =
            off.getD ((f k).val + 1) 0 - off.getD (f k).val 0 := by
        intro k hk
        have hkt : k < qTail := lt_of_lt_of_le (Finset.mem_range.mp hk) ht
        simp only [f, dif_pos hkt]
      rw [Finset.sum_congr rfl hf_eq]
      have hinj : Set.InjOn f (Finset.range t : Set ℕ) := by
        intro a ha b hb hab
        have ha' : a < qTail := lt_of_lt_of_le (Finset.mem_range.mp ha) ht
        have hb' : b < qTail := lt_of_lt_of_le (Finset.mem_range.mp hb) ht
        simp only [f, dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
        exact hq_inj a ha' b hb' hab
      rw [← Finset.sum_image (f := fun v : Fin d.n => off.getD (v.val + 1) 0 - off.getD v.val 0)
        (by intro a ha b hb hab; exact hinj ha hb hab)]
      have hle_all : ∑ v ∈ (Finset.range t).image f, (off.getD (v.val + 1) 0 - off.getD v.val 0) ≤
          ∑ v : Fin d.n, (off.getD (v.val + 1) 0 - off.getD v.val 0) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have htot : ∑ v : Fin d.n, (off.getD (v.val + 1) 0 - off.getD v.val 0) = d.m := by
        have h1 : ∀ k ≤ d.n,
            ∑ i ∈ Finset.range k, (off.getD (i + 1) 0 - off.getD i 0) = off.getD k 0 - off.getD 0 0 := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            have h0 := hcsr.off_zero
            have hm2 : off.getD k 0 ≤ off.getD (k + 1) 0 := hcsr.off_mono ⟨k, hk⟩
            omega
        have h2 := h1 d.n le_rfl
        rw [hcsr.off_zero, hcsr.off_last, Nat.sub_zero] at h2
        rw [← h2]
        exact Fin.sum_univ_eq_sum_range (fun i => off.getD (i + 1) 0 - off.getD i 0) d.n
      exact hle_all.trans (le_of_eq htot)
  by_cases hlt : qHead < qTail
  · rw [if_pos hlt]
    obtain ⟨_, hce, hee⟩ := hcur hlt
    have hstep := hsum_range (qHead + 1) (by omega)
    rw [Finset.sum_range_succ] at hstep
    omega
  · rw [if_neg hlt, Nat.add_zero]
    exact hsum_range qHead hqh_le

/-- Complete loop invariant for `compBFS` (factored into a structure for fast kernel checking). -/
private structure CompBFSInv (d : FarSetsRoundData) (Γ : SimpleGraph (Fin d.n))
    (env : FSGraphEnv) (M' : ℕ) (UMask YMask WMask : List ℕ)
    (rem scanV qHead qTail curE endE curStart curMass accMass inS1
      heavyFlag heavyStart heavyEnd : ℕ)
    (vis compQ s1 s2 : List ℕ) : Prop where
  vis_len : vis.length = d.n
  compQ_len : compQ.length = d.n
  s1_len : s1.length = d.n
  s2_len : s2.length = d.n
  vis_01 : ∀ v < d.n, vis.getD v 0 ≤ 1
  s1_01 : ∀ v < d.n, s1.getD v 0 ≤ 1
  s2_01 : ∀ v < d.n, s2.getD v 0 ≤ 1
  inS1_01 : inS1 ≤ 1
  heavyFlag_01 : heavyFlag ≤ 1
  scanV_le : scanV ≤ d.n
  curStart_le : curStart ≤ qHead
  qHead_le : qHead ≤ qTail
  qTail_le : qTail ≤ d.n
  q_mem_U : ∀ k < qTail, compQ.getD k 0 < d.n ∧ UMask.getD (compQ.getD k 0) 0 = 1
  q_inj : ∀ k₁ < qTail, ∀ k₂ < qTail, compQ.getD k₁ 0 = compQ.getD k₂ 0 → k₁ = k₂
  vis_iff : ∀ v < d.n, vis.getD v 0 = 1 ↔ ∃ k < qTail, compQ.getD k 0 = v
  scan_done : ∀ v < scanV, UMask.getD v 0 = 1 → vis.getD v 0 = 1
  edge_ptr : qHead < qTail →
    env.2.1.getD (compQ.getD qHead 0) 0 ≤ curE ∧ curE ≤ endE ∧
    endE = env.2.1.getD (compQ.getD qHead 0 + 1) 0
  comp_closed : ∀ k (hk : k < curStart), ∀ w : Fin d.n,
    (fsTruncG d Γ).Adj ⟨compQ.getD k 0, (q_mem_U k (by omega)).1⟩ w →
    UMask.getD w.val 0 = 1 → ∃ j < curStart, compQ.getD j 0 = w.val
  bfs_parent : ∀ k (hk : curStart < k ∧ k < qTail),
    ∃ p, curStart ≤ p ∧ p < k ∧
      ∃ (hp : p < qTail),
        (fsTruncG d Γ).Adj ⟨compQ.getD p 0, (q_mem_U p hp).1⟩
          ⟨compQ.getD k 0, (q_mem_U k hk.2).1⟩
  side_exists : ∃ side : Fin d.n → Bool,
    (∀ v : Fin d.n, vis.getD v.val 0 = 1 → YMask.getD v.val 0 = 1 →
      (s1.getD v.val 0 = 1 ↔ side v = true) ∧ (s2.getD v.val 0 = 1 ↔ side v = false)) ∧
    (∀ v : Fin d.n, vis.getD v.val 0 = 0 → s1.getD v.val 0 = 0 ∧ s2.getD v.val 0 = 0) ∧
    (∀ v : Fin d.n, YMask.getD v.val 0 ≠ 1 → s1.getD v.val 0 = 0 ∧ s2.getD v.val 0 = 0) ∧
    (∀ k (hk : curStart ≤ k ∧ k < qTail),
      side ⟨compQ.getD k 0, (q_mem_U k hk.2).1⟩ = decide (inS1 = 1)) ∧
    (∀ k (hk : k < qHead), ∀ w : Fin d.n,
      (fsTruncG d Γ).Adj ⟨compQ.getD k 0, (q_mem_U k (by omega)).1⟩ w →
      UMask.getD w.val 0 = 1 →
      vis.getD w.val 0 = 1 ∧ side ⟨compQ.getD k 0, (q_mem_U k (by omega)).1⟩ = side w) ∧
    (∀ (hlt : qHead < qTail), ∀ idx,
      env.2.1.getD (compQ.getD qHead 0) 0 ≤ idx → idx < curE →
      env.2.2.2.2.2.2.getD (env.2.2.1.getD idx 0) 0 = 1 →
      UMask.getD (env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0) 0 = 1 →
      vis.getD (env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0) 0 = 1 ∧
      ∀ (hw : env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0 < d.n),
        side ⟨compQ.getD qHead 0, (q_mem_U qHead hlt).1⟩ =
          side ⟨env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0, hw⟩)
  curMass_eq : curMass = ∑ k ∈ Finset.Ico curStart qTail,
    if YMask.getD (compQ.getD k 0) 0 = 1 ∧ WMask.getD (compQ.getD k 0) 0 = 1
    then env.2.2.2.2.1.getD (compQ.getD k 0) 0 else 0
  accMass_eq : accMass = ∑ k ∈ Finset.range curStart,
    if s1.getD (compQ.getD k 0) 0 = 1 ∧ WMask.getD (compQ.getD k 0) 0 = 1
    then env.2.2.2.2.1.getD (compQ.getD k 0) 0 else 0
  accMass_le : 8 * M' * accMass ≤ 2 * d.piTotal
  inS1_spec : (qHead < qTail ∨ curStart < qTail) →
    (inS1 = 1 ↔ 8 * M' * accMass ≤ d.piTotal)
  s2_empty_if_small : 8 * M' * accMass ≤ d.piTotal →
    ∀ k < curStart, s2.getD (compQ.getD k 0) 0 = 0
  heavy_spec : heavyFlag = 1 →
    heavyStart < heavyEnd ∧ heavyEnd ≤ qTail ∧
    (∀ k (hk : heavyStart < k ∧ k < heavyEnd),
      ∃ p, heavyStart ≤ p ∧ p < k ∧
        ∃ (hp : p < qTail) (hk' : k < qTail),
          (fsTruncG d Γ).Adj ⟨compQ.getD p 0, (q_mem_U p hp).1⟩
            ⟨compQ.getD k 0, (q_mem_U k hk').1⟩) ∧
    d.piTotal < 8 * M' * (∑ k ∈ Finset.Ico heavyStart heavyEnd,
      if YMask.getD (compQ.getD k 0) 0 = 1 ∧ WMask.getD (compQ.getD k 0) 0 = 1
      then env.2.2.2.2.1.getD (compQ.getD k 0) 0 else 0)
  pot_ge : heavyFlag = 1 ∨
    3 * d.n + d.m + 2 ≤ rem + scanV + qHead + curStart +
      compBFSScanned env.2.1 compQ qHead qTail curE

/-- Helper: CSR expansion of a vertex `u` finishes all its `Γ'[U]`-neighbors. -/
private theorem compBFS_csr_complete {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {UMask vis : List ℕ} {side : Fin d.n → Bool} (u : Fin d.n)
    (hall : ∀ idx, env.2.1.getD u.val 0 ≤ idx → idx < env.2.1.getD (u.val + 1) 0 →
      env.2.2.2.2.2.2.getD (env.2.2.1.getD idx 0) 0 = 1 →
      UMask.getD (env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0) 0 = 1 →
      vis.getD (env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0) 0 = 1 ∧
      ∀ (hw : env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0 < d.n),
        side u = side ⟨env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0, hw⟩) :
    ∀ w : Fin d.n, (fsTruncG d Γ).Adj u w → UMask.getD w.val 0 = 1 →
      vis.getD w.val 0 = 1 ∧ side u = side w := by
  intro w hadj hwU
  obtain ⟨e, he_t, he_h⟩ := hbi.exists_arc u w hadj.1
  change d.tail e = u at he_t
  change d.head e = w at he_h
  obtain ⟨idx, hlo, hhi, hadj_idx⟩ := henv.csr.adj_surj e
  rw [he_t] at hlo hhi
  have htr : env.2.2.2.2.2.2.getD e.val 0 = 1 :=
    (fsTruncMask_iff_adj hd hbi henv e).mpr (by rwa [he_t, he_h])
  have hh_eq : env.2.2.2.1.getD e.val 0 = w.val := by rw [henv.heads_eq e, he_h]
  have hres := hall idx hlo hhi (by rw [hadj_idx]; exact htr) (by rw [hadj_idx, hh_eq]; exact hwU)
  rw [hadj_idx, hh_eq] at hres
  exact ⟨hres.1, hres.2 w.isLt⟩

/-- Step preservation for `CompBFSInv` when `compBFSFlag = 0` and `rem > 0`. -/
private theorem compBFSInv_step {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' : ℕ} {UMask YMask WMask : List ℕ}
    {s : CompBFSState}
    (hs_meta : s.1.2.2.2 = (d.n, M', d.piTotal))
    (hs_garr : s.2.1 = (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2.2))
    (hs_mask : s.2.2.1 = (UMask, YMask, WMask))
    (hflag : compBFSFlag s = 0)
    (hinv : CompBFSInv d Γ env M' UMask YMask WMask
      s.1.1.1 s.1.1.2.1 s.1.1.2.2.1 s.1.1.2.2.2 s.1.2.1.1 s.1.2.1.2.1
      s.1.2.1.2.2.1 s.1.2.1.2.2.2 s.1.2.2.1.1 s.1.2.2.1.2.1
      s.1.2.2.1.2.2.1 s.1.2.2.1.2.2.2.1 s.1.2.2.1.2.2.2.2
      s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2) :
    let s' := compBFSStep s
    s'.1.2.2.2 = (d.n, M', d.piTotal) ∧
    s'.2.1 = (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2.2) ∧
    s'.2.2.1 = (UMask, YMask, WMask) ∧
    CompBFSInv d Γ env M' UMask YMask WMask
      s'.1.1.1 s'.1.1.2.1 s'.1.1.2.2.1 s'.1.1.2.2.2 s'.1.2.1.1 s'.1.2.1.2.1
      s'.1.2.1.2.2.1 s'.1.2.1.2.2.2 s'.1.2.2.1.1 s'.1.2.2.1.2.1
      s'.1.2.2.1.2.2.1 s'.1.2.2.1.2.2.2.1 s'.1.2.2.1.2.2.2.2
      s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2 := by
  rcases s with ⟨⟨⟨rem, scanV, qHead, qTail⟩, ⟨curE, endE, curStart, curMass⟩,
    ⟨accMass, inS1, heavyFlag, heavyStart, heavyEnd⟩, meta_s⟩,
    ⟨garr_s, mask_s, ⟨vis, compQ, s1, s2⟩⟩⟩
  dsimp only at hs_meta hs_garr hs_mask hflag hinv
  subst hs_meta hs_garr hs_mask
  have hhf0 : heavyFlag = 0 := by
    unfold compBFSFlag at hflag; dsimp only at hflag
    by_contra hne
    have : heavyFlag = 1 := by have := hinv.heavyFlag_01; omega
    simp [this] at hflag
  have hrem_pos : 1 ≤ rem := by
    have hsc := compBFSScanned_le_m henv.csr hinv.qHead_le hinv.qTail_le
      (fun k hk => (hinv.q_mem_U k hk).1) hinv.q_inj hinv.edge_ptr
    rcases hinv.pot_ge with h1 | h2
    · omega
    · have := hinv.scanV_le; have := hinv.qHead_le; have := hinv.curStart_le; have := hinv.qTail_le
      omega
  obtain ⟨side, hside_y, hside_v0, hside_ny, hside_cur, hside_done, hside_scan⟩ := hinv.side_exists
  unfold compBFSStep; dsimp only
  -- Branch 1: `qHead < qTail` (expanding queue head `u = compQ[qHead]`)
  by_cases h1 : qHead < qTail
  · rw [if_pos h1]
    obtain ⟨hce_lo, hce_hi, hee_eq⟩ := hinv.edge_ptr h1
    set u := compQ.getD qHead 0
    have hu_lt : u < d.n := (hinv.q_mem_U qHead h1).1
    let uFin : Fin d.n := ⟨u, hu_lt⟩
    -- Branch 1a: `curE < endE`
    by_cases h2 : curE < endE
    · rw [if_pos h2]
      set e := env.2.2.1.getD curE 0
      set w := env.2.2.2.1.getD e 0
      have hadj_src := henv.csr.adj_src uFin curE hce_lo (by rw [← hee_eq]; exact h2)
      have he_lt : e < d.m := hadj_src.1
      let eFin : Fin d.m := ⟨e, he_lt⟩
      have he_tail : d.tail eFin = uFin := hadj_src.2
      have hw_eq : w = (d.head eFin).val := henv.heads_eq eFin
      have hw_lt : w < d.n := by rw [hw_eq]; exact (d.head eFin).isLt
      let wFin : Fin d.n := ⟨w, hw_lt⟩
      have hw_fin_eq : wFin = d.head eFin := Fin.ext hw_eq
      -- Branch 1a-i: undiscovered neighbor `w ∈ U` via a truncated edge
      by_cases h3 : env.2.2.2.2.2.2.getD e 0 = 1 ∧ UMask.getD w 0 = 1 ∧ vis.getD w 0 = 0
      · rw [if_pos h3]; dsimp only
        have hadj_uw : (fsTruncG d Γ).Adj uFin wFin := by
          have htr := (fsTruncMask_iff_adj hd hbi henv eFin).mp h3.1
          rwa [he_tail, ← hw_fin_eq] at htr
        have hw_not_q : ∀ k < qTail, compQ.getD k 0 ≠ w := by
          intro k hk hEq
          have hv1 : vis.getD w 0 = 1 := (hinv.vis_iff w hw_lt).mpr ⟨k, hk, hEq⟩
          omega
        have hqt1_le : qTail + 1 ≤ d.n := by
          -- `qTail` distinct vertices in `Fin d.n` plus `w ∉ range`, so `qTail < d.n`
          let S : Finset (Fin d.n) := (Finset.range qTail).image fun k =>
            if hk : k < qTail then ⟨compQ.getD k 0, (hinv.q_mem_U k hk).1⟩ else ⟨0, by omega⟩
          have hcard : S.card = qTail := by
            rw [Finset.card_image_of_injOn, Finset.card_range]
            intro a ha b hb hab
            have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
            simp only [dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
            exact hinv.q_inj a ha' b hb' hab
          have hw_nmem : wFin ∉ S := by
            intro hmem
            obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hmem
            have hk' := Finset.mem_range.mp hk
            simp only [dif_pos hk', Fin.ext_iff] at hkEq
            exact hw_not_q k hk' hkEq
          have hsub : insert wFin S ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hw_nmem, hcard, Finset.card_univ, Fintype.card_fin] at hle
          omega
        set vis' := vis.set w 1
        set compQ' := compQ.set qTail w
        set s1' := if YMask.getD w 0 = 1 ∧ inS1 = 1 then s1.set w 1 else s1
        set s2' := if YMask.getD w 0 = 1 ∧ inS1 = 0 then s2.set w 1 else s2
        set curMass' := if YMask.getD w 0 = 1 ∧ WMask.getD w 0 = 1
          then curMass + env.2.2.2.2.1.getD w 0 else curMass
        have hvis'_eq : ∀ v < d.n, vis'.getD v 0 = if v = w then 1 else vis.getD v 0 := by
          intro v _
          by_cases hvw : v = w
          · subst hvw; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by rw [hinv.vis_len]; omega)
          · rw [if_neg hvw]; exact getD_set_ne _ _ _ _ _ (Ne.symm hvw)
        have hcq'_eq : ∀ k < qTail + 1, compQ'.getD k 0 = if k = qTail then w else compQ.getD k 0 := by
          intro k _
          by_cases hk : k = qTail
          · subst hk; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by rw [hinv.compQ_len]; omega)
          · rw [if_neg hk]; exact getD_set_ne _ _ _ _ _ (Ne.symm hk)
        have hs1'_eq : ∀ v < d.n, s1'.getD v 0 =
            if v = w ∧ YMask.getD w 0 = 1 ∧ inS1 = 1 then 1 else s1.getD v 0 := by
          intro v _
          dsimp only [s1']
          by_cases hc : YMask.getD w 0 = 1 ∧ inS1 = 1
          · rw [if_pos hc]
            by_cases hvw : v = w
            · subst hvw; rw [if_pos ⟨rfl, hc⟩]; exact getD_set_self _ _ _ _ (by rw [hinv.s1_len]; omega)
            · rw [if_neg (by tauto)]; exact getD_set_ne _ _ _ _ _ (Ne.symm hvw)
          · rw [if_neg hc, if_neg (by tauto)]
        have hs2'_eq : ∀ v < d.n, s2'.getD v 0 =
            if v = w ∧ YMask.getD w 0 = 1 ∧ inS1 = 0 then 1 else s2.getD v 0 := by
          intro v _
          dsimp only [s2']
          by_cases hc : YMask.getD w 0 = 1 ∧ inS1 = 0
          · rw [if_pos hc]
            by_cases hvw : v = w
            · subst hvw; rw [if_pos ⟨rfl, hc⟩]; exact getD_set_self _ _ _ _ (by rw [hinv.s2_len]; omega)
            · rw [if_neg (by tauto)]; exact getD_set_ne _ _ _ _ _ (Ne.symm hvw)
          · rw [if_neg hc, if_neg (by tauto)]
        have hq_mem_U' : ∀ k < qTail + 1, compQ'.getD k 0 < d.n ∧ UMask.getD (compQ'.getD k 0) 0 = 1 := by
          intro k hk; rw [hcq'_eq k hk]; split_ifs
          · exact ⟨hw_lt, h3.2.1⟩
          · exact hinv.q_mem_U k (by omega)
        have hq_inj' : ∀ k₁ < qTail + 1, ∀ k₂ < qTail + 1,
            compQ'.getD k₁ 0 = compQ'.getD k₂ 0 → k₁ = k₂ := by
          intro k₁ hk₁ k₂ hk₂ hEq
          rw [hcq'_eq k₁ hk₁, hcq'_eq k₂ hk₂] at hEq
          split_ifs at hEq with h1' h2' h2'
          · omega
          · exact absurd hEq.symm (hw_not_q k₂ (by omega))
          · exact absurd hEq (hw_not_q k₁ (by omega))
          · exact hinv.q_inj k₁ (by omega) k₂ (by omega) hEq
        refine ⟨rfl, rfl, rfl, ⟨by simp [vis', hinv.vis_len], by simp [compQ', hinv.compQ_len],
          by dsimp only [s1']; split_ifs <;> simp [hinv.s1_len],
          by dsimp only [s2']; split_ifs <;> simp [hinv.s2_len],
          fun v hv => by rw [hvis'_eq v hv]; split_ifs <;> [exact le_rfl; exact hinv.vis_01 v hv],
          fun v hv => by rw [hs1'_eq v hv]; split_ifs <;> [exact le_rfl; exact hinv.s1_01 v hv],
          fun v hv => by rw [hs2'_eq v hv]; split_ifs <;> [exact le_rfl; exact hinv.s2_01 v hv],
          hinv.inS1_01, hinv.heavyFlag_01, hinv.scanV_le, hinv.curStart_le, by omega, hqt1_le,
          hq_mem_U', hq_inj', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hinv.accMass_le, fun _ => hinv.inS1_spec (Or.inl h1), ?_,
          fun h => by omega, ?_⟩⟩
        · intro v hv
          rw [hvis'_eq v hv]
          by_cases hvw : v = w
          · subst hvw; simp only [ite_true, true_iff]
            exact ⟨qTail, by omega, by rw [hcq'_eq qTail (by omega), if_pos rfl]⟩
          · rw [if_neg hvw, hinv.vis_iff v hv]
            constructor
            · rintro ⟨k, hk, hEq⟩
              exact ⟨k, by omega, by rw [hcq'_eq k (by omega), if_neg (by omega)]; exact hEq⟩
            · rintro ⟨k, hk, hEq⟩
              rw [hcq'_eq k hk] at hEq
              by_cases hkq : k = qTail
              · rw [if_pos hkq] at hEq; exact absurd hEq.symm hvw
              · rw [if_neg hkq] at hEq; exact ⟨k, by omega, hEq⟩
        · intro v hv hvU
          rw [hvis'_eq v (by have := hinv.scanV_le; omega)]
          split_ifs
          · rfl
          · exact hinv.scan_done v hv hvU
        · intro _
          rw [hcq'_eq qHead (by omega), if_neg (by omega)]
          exact ⟨by dsimp only [u] at hce_lo; omega, by omega, hee_eq⟩
        · intro k hk w' hadj' hw'U
          have hkq : k < qTail := by have := hinv.curStart_le; omega
          have hck : compQ'.getD k 0 = compQ.getD k 0 := by
            rw [hcq'_eq k (by omega), if_neg (by omega)]
          have hadj0 : (fsTruncG d Γ).Adj ⟨compQ.getD k 0, (hinv.q_mem_U k hkq).1⟩ w' := by
            convert hadj' using 1; exact Fin.ext hck.symm
          obtain ⟨j, hj, hjEq⟩ := hinv.comp_closed k hk w' hadj0 hw'U
          exact ⟨j, hj, by rw [hcq'_eq j (by have := hinv.curStart_le; omega), if_neg (by have := hinv.curStart_le; omega)]; exact hjEq⟩
        · intro k hk
          by_cases hkq : k = qTail
          · refine ⟨qHead, hinv.curStart_le, by omega, by omega, ?_⟩
            have h1' : compQ'.getD qHead 0 = u := by rw [hcq'_eq qHead (by omega), if_neg (by omega)]
            have h2' : compQ'.getD k 0 = w := by rw [hcq'_eq k (by omega), if_pos hkq]
            convert hadj_uw using 1
            · exact Fin.ext h1'
            · exact Fin.ext h2'
          · obtain ⟨p, hp1, hp2, hp_lt, hpAdj⟩ := hinv.bfs_parent k ⟨hk.1, by omega⟩
            refine ⟨p, hp1, hp2, by omega, ?_⟩
            have h1' : compQ'.getD p 0 = compQ.getD p 0 := by rw [hcq'_eq p (by omega), if_neg (by omega)]
            have h2' : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k (by omega), if_neg hkq]
            convert hpAdj using 1
            · exact Fin.ext h1'
            · exact Fin.ext h2'
        · -- Update ghost coloring `side' := Function.update side wFin (decide (inS1 = 1))`
          refine ⟨Function.update side wFin (decide (inS1 = 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv1 hvY
            by_cases hvw : v = wFin
            · subst hvw
              have hvYw : YMask.getD w 0 = 1 := hvY
              have hs1v : s1'.getD w 0 = if inS1 = 1 then 1 else s1.getD w 0 := by
                rw [hs1'_eq w hw_lt]; by_cases hi : inS1 = 1
                · rw [if_pos ⟨rfl, hvYw, hi⟩, if_pos hi]
                · rw [if_neg (by tauto), if_neg hi]
              have hs2v : s2'.getD w 0 = if inS1 = 0 then 1 else s2.getD w 0 := by
                rw [hs2'_eq w hw_lt]; by_cases hi : inS1 = 0
                · rw [if_pos ⟨rfl, hvYw, hi⟩, if_pos hi]
                · rw [if_neg (by tauto), if_neg hi]
              have h0 := hside_v0 wFin h3.2.2
              have hin01 := hinv.inS1_01
              change (s1'.getD w 0 = 1 ↔ Function.update side wFin (decide (inS1 = 1)) wFin = true) ∧
                (s2'.getD w 0 = 1 ↔ Function.update side wFin (decide (inS1 = 1)) wFin = false)
              rw [Function.update_self, hs1v, hs2v]
              have h01 : s1.getD w 0 = 0 := h0.1
              have h02 : s2.getD w 0 = 0 := h0.2
              by_cases hi : inS1 = 1
              · rw [if_pos hi, if_neg (by omega), hi, h02]; decide
              · have hi0 : inS1 = 0 := by omega
                rw [if_neg hi, if_pos hi0, hi0, h01]; decide
            · have hvw' : v.val ≠ w := fun h => hvw (Fin.ext h)
              rw [hvis'_eq v.val v.isLt, if_neg hvw'] at hv1
              rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt, if_neg (by tauto), if_neg (by tauto),
                Function.update_of_ne hvw]
              exact hside_y v hv1 hvY
          · intro v hv0
            rw [hvis'_eq v.val v.isLt] at hv0
            by_cases hvw : v.val = w
            · rw [if_pos hvw] at hv0; omega
            · rw [if_neg hvw] at hv0
              rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt, if_neg (by tauto), if_neg (by tauto)]
              exact hside_v0 v hv0
          · intro v hvNY
            by_cases hvw : v.val = w
            · have hwNY : YMask.getD w 0 ≠ 1 := by rwa [← hvw]
              rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt,
                if_neg (fun h => hwNY h.2.1), if_neg (fun h => hwNY h.2.1)]
              exact hside_ny v hvNY
            · rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt, if_neg (by tauto), if_neg (by tauto)]
              exact hside_ny v hvNY
          · intro k hk
            by_cases hkq : k = qTail
            · have hck_v : compQ'.getD k 0 = w := by rw [hcq'_eq k hk.2, if_pos hkq]
              have hck : (⟨compQ'.getD k 0, (hq_mem_U' k hk.2).1⟩ : Fin d.n) = wFin := Fin.ext hck_v
              rw [hck, Function.update_self]
            · have hk' : k < qTail := by omega
              have hck_v : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k hk.2, if_neg hkq]
              have hck : (⟨compQ'.getD k 0, (hq_mem_U' k hk.2).1⟩ : Fin d.n) =
                  ⟨compQ.getD k 0, (hinv.q_mem_U k hk').1⟩ := Fin.ext hck_v
              have hne : (⟨compQ.getD k 0, (hinv.q_mem_U k hk').1⟩ : Fin d.n) ≠ wFin :=
                fun h => hw_not_q k hk' (congrArg Fin.val h)
              rw [hck, Function.update_of_ne hne]
              exact hside_cur k ⟨hk.1, hk'⟩
          · intro k hk w' hadj' hw'U
            have hk' : k < qTail := by omega
            have hck_v : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k (by omega), if_neg (by omega)]
            have hck : (⟨compQ'.getD k 0, (hq_mem_U' k (by omega)).1⟩ : Fin d.n) =
                ⟨compQ.getD k 0, (hinv.q_mem_U k hk').1⟩ := Fin.ext hck_v
            rw [hck] at hadj' ⊢
            obtain ⟨hv1, hseq⟩ := hside_done k hk w' hadj' hw'U
            have hne1 : (⟨compQ.getD k 0, (hinv.q_mem_U k hk').1⟩ : Fin d.n) ≠ wFin :=
              fun h => hw_not_q k hk' (congrArg Fin.val h)
            have hne2 : w' ≠ wFin := by
              intro h; subst h; have h3w := h3.2.2; change vis.getD w 0 = 1 at hv1; omega
            rw [hvis'_eq w'.val w'.isLt, if_neg (fun h => hne2 (Fin.ext h)),
              Function.update_of_ne hne1, Function.update_of_ne hne2]
            exact ⟨hv1, hseq⟩
          · intro _ idx hlo hhi htr hw'U
            have hcqH : compQ'.getD qHead 0 = u := by rw [hcq'_eq qHead (by omega), if_neg (by omega)]
            have hlo' : env.2.1.getD u 0 ≤ idx := by rwa [hcqH] at hlo
            have hu_ne_w : uFin ≠ wFin := fun h => hw_not_q qHead h1 (congrArg Fin.val h)
            have huf : (⟨compQ'.getD qHead 0, (hq_mem_U' qHead (by omega)).1⟩ : Fin d.n) = uFin :=
              Fin.ext hcqH
            by_cases hidx : idx = curE
            · subst hidx
              refine ⟨by rw [hvis'_eq w hw_lt, if_pos rfl], fun hw' => ?_⟩
              have hwf : (⟨w, hw'⟩ : Fin d.n) = wFin := Fin.ext rfl
              rw [huf, hwf, Function.update_of_ne hu_ne_w, Function.update_self]
              exact hside_cur qHead ⟨hinv.curStart_le, h1⟩
            · obtain ⟨hv1, hseq⟩ := hside_scan h1 idx hlo' (by omega) htr hw'U
              set w' := env.2.2.2.1.getD (env.2.2.1.getD idx 0) 0
              have hw'_ne : w' ≠ w := by intro h; rw [h] at hv1; omega
              have he_lt' : env.2.2.1.getD idx 0 < d.m :=
                (henv.csr.adj_src uFin idx hlo' (by change idx < env.2.1.getD (u + 1) 0; omega)).1
              have hw'_lt : w' < d.n := by
                dsimp only [w']; rw [henv.heads_eq ⟨env.2.2.1.getD idx 0, he_lt'⟩]
                exact (d.head _).isLt
              refine ⟨by rw [hvis'_eq w' hw'_lt, if_neg hw'_ne]; exact hv1, fun hw' => ?_⟩
              rw [huf, Function.update_of_ne hu_ne_w,
                Function.update_of_ne (fun h => hw'_ne (congrArg Fin.val h))]
              exact hseq hw'
        · -- `curMass_eq`
          rw [Finset.sum_Ico_succ_top (by have := hinv.curStart_le; omega)]
          have hsum_old : (∑ k ∈ Finset.Ico curStart qTail,
              if YMask.getD (compQ'.getD k 0) 0 = 1 ∧ WMask.getD (compQ'.getD k 0) 0 = 1
              then env.2.2.2.2.1.getD (compQ'.getD k 0) 0 else 0) = curMass := by
            rw [hinv.curMass_eq]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkq : k < qTail := (Finset.mem_Ico.mp hk).2
            have hck : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k (by omega), if_neg (by omega)]
            simp only [hck]
          rw [hsum_old, hcq'_eq qTail (by omega), if_pos rfl]
          dsimp only [curMass']; split_ifs <;> omega
        · -- `accMass_eq`
          rw [hinv.accMass_eq]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkc : k < curStart := Finset.mem_range.mp hk
          have hkq : k < qTail := by have := hinv.curStart_le; omega
          have hck : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k (by omega), if_neg (by omega)]
          have hne_w : compQ.getD k 0 ≠ w := hw_not_q k hkq
          have hs1k : s1'.getD (compQ.getD k 0) 0 = s1.getD (compQ.getD k 0) 0 := by
            rw [hs1'_eq _ (hinv.q_mem_U k hkq).1, if_neg (by tauto)]
          simp only [hck, hs1k]
        · intro hsm k hk
          have hkq : k < qTail := by have := hinv.curStart_le; omega
          rw [hcq'_eq k (by omega), if_neg (by omega),
            hs2'_eq _ (hinv.q_mem_U k hkq).1, if_neg (by have := hw_not_q k hkq; tauto)]
          exact hinv.s2_empty_if_small hsm k hk
        · -- `pot_ge`
          right
          rcases hinv.pot_ge with h1' | hpot
          · omega
          · have hsc_eq : compBFSScanned env.2.1 compQ' qHead (qTail + 1) (curE + 1) =
                compBFSScanned env.2.1 compQ qHead qTail curE + 1 := by
              unfold compBFSScanned
              rw [if_pos (by omega : qHead < qTail + 1), if_pos h1,
                hcq'_eq qHead (by omega), if_neg (by omega)]
              have hsum : ∑ k ∈ Finset.range qHead,
                  (env.2.1.getD (compQ'.getD k 0 + 1) 0 - env.2.1.getD (compQ'.getD k 0) 0) =
                ∑ k ∈ Finset.range qHead,
                  (env.2.1.getD (compQ.getD k 0 + 1) 0 - env.2.1.getD (compQ.getD k 0) 0) :=
                Finset.sum_congr rfl fun k hk => by
                  have := Finset.mem_range.mp hk
                  rw [hcq'_eq k (by omega), if_neg (by omega)]
              rw [hsum]; dsimp only [u] at hce_lo; omega
            rw [hsc_eq]; omega
      -- Branch 1a-ii: edge skipped (either not truncated, or `w ∉ U`, or `w` already visited)
      · rw [if_neg h3]; dsimp only
        refine ⟨rfl, rfl, rfl, ⟨hinv.vis_len, hinv.compQ_len, hinv.s1_len, hinv.s2_len,
          hinv.vis_01, hinv.s1_01, hinv.s2_01, hinv.inS1_01, hinv.heavyFlag_01,
          hinv.scanV_le, hinv.curStart_le, hinv.qHead_le, hinv.qTail_le,
          hinv.q_mem_U, hinv.q_inj, hinv.vis_iff, hinv.scan_done,
          fun _ => ⟨by dsimp only [u] at hce_lo; omega, by omega, hee_eq⟩, hinv.comp_closed, hinv.bfs_parent,
          ?_, hinv.curMass_eq, hinv.accMass_eq, hinv.accMass_le, hinv.inS1_spec,
          hinv.s2_empty_if_small, hinv.heavy_spec, ?_⟩⟩
        · refine ⟨side, hside_y, hside_v0, hside_ny, hside_cur, hside_done, ?_⟩
          intro _ idx hlo hhi htr hw'U
          by_cases hidx : idx = curE
          · subst hidx
            have hv1 : vis.getD w 0 = 1 := by
              have hv01 := hinv.vis_01 w hw_lt
              by_contra hne; exact h3 ⟨htr, hw'U, by omega⟩
            refine ⟨hv1, fun hw' => ?_⟩
            obtain ⟨j, hj, hjEq⟩ := (hinv.vis_iff w hw_lt).mp hv1
            -- Show `curStart ≤ j` (since `comp_closed` prevents `j < curStart`)
            have hj_ge : curStart ≤ j := by
              by_contra hlt_j; push Not at hlt_j
              have hadj_uw : (fsTruncG d Γ).Adj uFin wFin := by
                have htr' := (fsTruncMask_iff_adj hd hbi henv eFin).mp htr
                rwa [he_tail, ← hw_fin_eq] at htr'
              have hadj_wu : (fsTruncG d Γ).Adj ⟨compQ.getD j 0, (hinv.q_mem_U j hj).1⟩ uFin := by
                convert hadj_uw.symm using 1; exact Fin.ext hjEq
              obtain ⟨k, hk, hkEq⟩ := hinv.comp_closed j hlt_j uFin hadj_wu (hinv.q_mem_U qHead h1).2
              have hEq_kq : k = qHead := hinv.q_inj k (by have := hinv.curStart_le; omega) qHead h1 hkEq
              have := hinv.curStart_le; omega
            have hs1 : side ⟨compQ.getD qHead 0, (hinv.q_mem_U qHead h1).1⟩ = decide (inS1 = 1) :=
              hside_cur qHead ⟨hinv.curStart_le, h1⟩
            have hs2 : side ⟨w, hw'⟩ = decide (inS1 = 1) := by
              have hEqF : (⟨w, hw'⟩ : Fin d.n) = ⟨compQ.getD j 0, (hinv.q_mem_U j hj).1⟩ :=
                Fin.ext hjEq.symm
              rw [hEqF]; exact hside_cur j ⟨hj_ge, hj⟩
            rw [hs1, hs2]
          · exact hside_scan h1 idx hlo (by omega) htr hw'U
        · right
          rcases hinv.pot_ge with h1' | hpot
          · omega
          · have hsc_eq : compBFSScanned env.2.1 compQ qHead qTail (curE + 1) =
                compBFSScanned env.2.1 compQ qHead qTail curE + 1 := by
              unfold compBFSScanned; simp only [if_pos h1]
              have hlo0 : env.2.1.getD (compQ.getD qHead 0) 0 ≤ curE := hce_lo
              omega
            rw [hsc_eq]; omega
    -- Branch 1b: `curE = endE`, advance `qHead`
    · rw [if_neg h2]; dsimp only
      have hce_eq : curE = endE := by omega
      have hu_done : ∀ w : Fin d.n, (fsTruncG d Γ).Adj uFin w → UMask.getD w.val 0 = 1 →
          vis.getD w.val 0 = 1 ∧ side uFin = side w :=
        compBFS_csr_complete hd hbi henv uFin fun idx hlo hhi htr hwU =>
          hside_scan h1 idx hlo (by change idx < env.2.1.getD (u + 1) 0 at hhi; omega) htr hwU
      refine ⟨rfl, rfl, rfl, ⟨hinv.vis_len, hinv.compQ_len, hinv.s1_len, hinv.s2_len,
        hinv.vis_01, hinv.s1_01, hinv.s2_01, hinv.inS1_01, hinv.heavyFlag_01,
        hinv.scanV_le, by have := hinv.curStart_le; omega, by omega, hinv.qTail_le,
        hinv.q_mem_U, hinv.q_inj, hinv.vis_iff, hinv.scan_done, ?_, hinv.comp_closed,
        hinv.bfs_parent, ?_, hinv.curMass_eq, hinv.accMass_eq, hinv.accMass_le,
        fun _ => hinv.inS1_spec (Or.inl h1), hinv.s2_empty_if_small, hinv.heavy_spec, ?_⟩⟩
      · intro hlt'
        rw [if_pos hlt', if_pos hlt']
        exact ⟨le_rfl, henv.csr.off_mono ⟨compQ.getD (qHead + 1) 0, (hinv.q_mem_U (qHead + 1) hlt').1⟩, rfl⟩
      · refine ⟨side, hside_y, hside_v0, hside_ny, hside_cur, ?_, ?_⟩
        · intro k hk w' hadj' hw'U
          by_cases hkq : k = qHead
          · subst hkq; exact hu_done w' hadj' hw'U
          · exact hside_done k (by omega) w' hadj' hw'U
        · intro hlt' idx hlo hhi
          rw [if_pos hlt'] at hhi; omega
      · right
        rcases hinv.pot_ge with h1' | hpot
        · omega
        · have hsc_eq : compBFSScanned env.2.1 compQ (qHead + 1) qTail
              (if qHead + 1 < qTail then env.2.1.getD (compQ.getD (qHead + 1) 0) 0 else 0) =
              compBFSScanned env.2.1 compQ qHead qTail curE := by
            unfold compBFSScanned
            rw [Finset.sum_range_succ, if_pos h1]
            by_cases hlt' : qHead + 1 < qTail
            · rw [if_pos hlt', if_pos hlt', Nat.sub_self, Nat.add_zero, hce_eq, hee_eq]
            · rw [if_neg hlt', Nat.add_zero, hce_eq, hee_eq]
          rw [hsc_eq]; omega
  -- Branch 2: `qHead = qTail`, `curStart < qTail` (component finished!)
  · rw [if_neg h1]
    have hqh_eq : qHead = qTail := by have := hinv.qHead_le; omega
    by_cases h2 : curStart < qTail
    · rw [if_pos h2]
      by_cases h3 : d.piTotal < 8 * M' * curMass
      -- Branch 2a: heavy component found! Set `heavyFlag := 1`.
      · rw [if_pos h3]; dsimp only
        refine ⟨rfl, rfl, rfl, ⟨hinv.vis_len, hinv.compQ_len, hinv.s1_len, hinv.s2_len,
          hinv.vis_01, hinv.s1_01, hinv.s2_01, hinv.inS1_01, le_rfl,
          hinv.scanV_le, hinv.curStart_le, hinv.qHead_le, hinv.qTail_le,
          hinv.q_mem_U, hinv.q_inj, hinv.vis_iff, hinv.scan_done,
          hinv.edge_ptr, hinv.comp_closed, hinv.bfs_parent, hinv.side_exists,
          hinv.curMass_eq, hinv.accMass_eq, hinv.accMass_le, hinv.inS1_spec,
          hinv.s2_empty_if_small, ?_, Or.inl rfl⟩⟩
        intro _
        refine ⟨h2, le_rfl, fun k hk => ?_, by rwa [← hinv.curMass_eq]⟩
        obtain ⟨p, hp1, hp2, hp_lt, hpAdj⟩ := hinv.bfs_parent k hk
        exact ⟨p, hp1, hp2, hp_lt, hk.2, hpAdj⟩
      -- Branch 2b: light component (`8 * M' * curMass ≤ piTotal`); close component & update `accMass`
      · rw [if_neg h3]; dsimp only
        have hin_spec := hinv.inS1_spec (Or.inr h2)
        have hcomp_closed' : ∀ k (hk : k < qTail), ∀ w : Fin d.n,
            (fsTruncG d Γ).Adj ⟨compQ.getD k 0, (hinv.q_mem_U k hk).1⟩ w →
            UMask.getD w.val 0 = 1 → ∃ j < qTail, compQ.getD j 0 = w.val := by
          intro k hk w hadj hwU
          obtain ⟨hv1, _⟩ := hside_done k (by omega) w hadj hwU
          exact (hinv.vis_iff w.val w.isLt).mp hv1
        have hacc_eq' : (if inS1 = 1 then accMass + curMass else accMass) =
            ∑ k ∈ Finset.range qTail,
              if s1.getD (compQ.getD k 0) 0 = 1 ∧ WMask.getD (compQ.getD k 0) 0 = 1
              then env.2.2.2.2.1.getD (compQ.getD k 0) 0 else 0 := by
          have hsplit : Finset.range qTail = Finset.range curStart ∪ Finset.Ico curStart qTail := by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
            rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega), ← hinv.accMass_eq]
          by_cases hi : inS1 = 1
          · rw [if_pos hi, hinv.curMass_eq]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
            have hv1 : vis.getD (compQ.getD k 0) 0 = 1 :=
              (hinv.vis_iff _ (hinv.q_mem_U k hk2).1).mpr ⟨k, hk2, rfl⟩
            by_cases hy : YMask.getD (compQ.getD k 0) 0 = 1
            · have hs1_eq1 : s1.getD (compQ.getD k 0) 0 = 1 :=
                (hside_y ⟨compQ.getD k 0, (hinv.q_mem_U k hk2).1⟩ hv1 hy).1.mpr
                  (by rw [hside_cur k ⟨hk1, hk2⟩, hi]; rfl)
              simp only [hy, hs1_eq1]
            · have hs1_eq0 : s1.getD (compQ.getD k 0) 0 = 0 :=
                (hside_ny ⟨compQ.getD k 0, (hinv.q_mem_U k hk2).1⟩ hy).1
              simp only [hy, hs1_eq0, false_and, ite_false, Nat.zero_ne_one]
          · rw [if_neg hi]
            have hzero : (∑ k ∈ Finset.Ico curStart qTail,
                if s1.getD (compQ.getD k 0) 0 = 1 ∧ WMask.getD (compQ.getD k 0) 0 = 1
                then env.2.2.2.2.1.getD (compQ.getD k 0) 0 else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
              have hv1 : vis.getD (compQ.getD k 0) 0 = 1 :=
                (hinv.vis_iff _ (hinv.q_mem_U k hk2).1).mpr ⟨k, hk2, rfl⟩
              have hs1_ne1 : s1.getD (compQ.getD k 0) 0 ≠ 1 := by
                by_cases hy : YMask.getD (compQ.getD k 0) 0 = 1
                · intro hEq
                  have htr := (hside_y ⟨compQ.getD k 0, (hinv.q_mem_U k hk2).1⟩ hv1 hy).1.mp hEq
                  rw [hside_cur k ⟨hk1, hk2⟩] at htr
                  exact hi (of_decide_eq_true htr)
                · have h0 : s1.getD (compQ.getD k 0) 0 = 0 :=
                    (hside_ny ⟨compQ.getD k 0, (hinv.q_mem_U k hk2).1⟩ hy).1
                  omega
              rw [if_neg (fun h => hs1_ne1 h.1)]
            omega
        have hacc_le' : 8 * M' * (if inS1 = 1 then accMass + curMass else accMass) ≤ 2 * d.piTotal := by
          by_cases hi : inS1 = 1
          · rw [if_pos hi]
            have h1' := hin_spec.mp hi
            rw [Nat.mul_add]; omega
          · rw [if_neg hi]; exact hinv.accMass_le
        refine ⟨rfl, rfl, rfl, ⟨hinv.vis_len, hinv.compQ_len, hinv.s1_len, hinv.s2_len,
          hinv.vis_01, hinv.s1_01, hinv.s2_01, hinv.inS1_01, hinv.heavyFlag_01,
          hinv.scanV_le, by omega, hinv.qHead_le, hinv.qTail_le,
          hinv.q_mem_U, hinv.q_inj, hinv.vis_iff, hinv.scan_done,
          hinv.edge_ptr, hcomp_closed', fun _ hk => by omega,
          ⟨side, hside_y, hside_v0, hside_ny, fun _ hk => by omega, hside_done, hside_scan⟩,
          by simp, hacc_eq', hacc_le', fun h => by omega, ?_, hinv.heavy_spec, ?_⟩⟩
        · intro hsm k hk
          by_cases hi : inS1 = 1
          · rw [if_pos hi] at hsm
            by_cases hkc : k < curStart
            · exact hinv.s2_empty_if_small (by
                have hadd : 8 * M' * (accMass + curMass) = 8 * M' * accMass + 8 * M' * curMass :=
                  Nat.mul_add _ _ _
                omega) k hkc
            · have hv1 : vis.getD (compQ.getD k 0) 0 = 1 :=
                (hinv.vis_iff _ (hinv.q_mem_U k hk).1).mpr ⟨k, hk, rfl⟩
              by_cases hy : YMask.getD (compQ.getD k 0) 0 = 1
              · have hs2_01 := hinv.s2_01 _ (hinv.q_mem_U k hk).1
                have hs2_ne1 : s2.getD (compQ.getD k 0) 0 ≠ 1 := by
                  intro hEq
                  have hfl := (hside_y ⟨compQ.getD k 0, (hinv.q_mem_U k hk).1⟩ hv1 hy).2.mp hEq
                  rw [hside_cur k ⟨by omega, hk⟩, hi] at hfl
                  exact absurd hfl (by decide)
                omega
              · exact (hside_ny ⟨compQ.getD k 0, (hinv.q_mem_U k hk).1⟩ hy).2
          · rw [if_neg hi] at hsm
            exact absurd (hin_spec.mpr hsm) hi
        · right
          rcases hinv.pot_ge with h1' | hpot
          · omega
          · omega
    -- Branch 3: `qHead = qTail = curStart`, scan next vertex `scanV`
    · rw [if_neg h2]
      have hcs_eq : curStart = qTail := by have := hinv.curStart_le; omega
      have h3 : scanV < d.n := by
        unfold compBFSFlag at hflag; dsimp only at hflag
        by_contra hge
        rw [if_pos (Or.inr ⟨hqh_eq, by omega, hcs_eq⟩)] at hflag
        omega
      rw [if_pos h3]
      by_cases h4 : UMask.getD scanV 0 = 1 ∧ vis.getD scanV 0 = 0
      -- Branch 3a: start a new component rooted at `scanV`!
      · rw [if_pos h4]; dsimp only
        have hsv_not_q : ∀ k < qTail, compQ.getD k 0 ≠ scanV := by
          intro k hk hEq
          have hv1 : vis.getD scanV 0 = 1 := (hinv.vis_iff scanV h3).mpr ⟨k, hk, hEq⟩
          omega
        have hqt1_le : qTail + 1 ≤ d.n := by
          let S : Finset (Fin d.n) := (Finset.range qTail).image fun k =>
            if hk : k < qTail then ⟨compQ.getD k 0, (hinv.q_mem_U k hk).1⟩ else ⟨0, by omega⟩
          have hcard : S.card = qTail := by
            rw [Finset.card_image_of_injOn, Finset.card_range]
            intro a ha b hb hab
            have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
            simp only [dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
            exact hinv.q_inj a ha' b hb' hab
          have hsv_nmem : (⟨scanV, h3⟩ : Fin d.n) ∉ S := by
            intro hmem
            obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hmem
            have hk' := Finset.mem_range.mp hk
            simp only [dif_pos hk', Fin.ext_iff] at hkEq
            exact hsv_not_q k hk' hkEq
          have hle := Finset.card_le_card (Finset.subset_univ (insert (⟨scanV, h3⟩ : Fin d.n) S))
          rw [Finset.card_insert_of_notMem hsv_nmem, hcard, Finset.card_univ, Fintype.card_fin] at hle
          omega
        set inS1' := if 8 * M' * accMass ≤ d.piTotal then 1 else 0
        set vis' := vis.set scanV 1
        set compQ' := compQ.set qTail scanV
        set s1' := if YMask.getD scanV 0 = 1 ∧ inS1' = 1 then s1.set scanV 1 else s1
        set s2' := if YMask.getD scanV 0 = 1 ∧ inS1' = 0 then s2.set scanV 1 else s2
        set curMass' := if YMask.getD scanV 0 = 1 ∧ WMask.getD scanV 0 = 1
          then env.2.2.2.2.1.getD scanV 0 else 0
        have hvis'_eq : ∀ v < d.n, vis'.getD v 0 = if v = scanV then 1 else vis.getD v 0 := by
          intro v _
          by_cases hvw : v = scanV
          · subst hvw; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by rw [hinv.vis_len]; omega)
          · rw [if_neg hvw]; exact getD_set_ne _ _ _ _ _ (Ne.symm hvw)
        have hcq'_eq : ∀ k < qTail + 1, compQ'.getD k 0 = if k = qTail then scanV else compQ.getD k 0 := by
          intro k _
          by_cases hk : k = qTail
          · subst hk; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by rw [hinv.compQ_len]; omega)
          · rw [if_neg hk]; exact getD_set_ne _ _ _ _ _ (Ne.symm hk)
        have hs1'_eq : ∀ v < d.n, s1'.getD v 0 =
            if v = scanV ∧ YMask.getD scanV 0 = 1 ∧ inS1' = 1 then 1 else s1.getD v 0 := by
          intro v _
          dsimp only [s1']
          by_cases hc : YMask.getD scanV 0 = 1 ∧ inS1' = 1
          · rw [if_pos hc]
            by_cases hvw : v = scanV
            · subst hvw; rw [if_pos ⟨rfl, hc⟩]; exact getD_set_self _ _ _ _ (by rw [hinv.s1_len]; omega)
            · rw [if_neg (by tauto)]; exact getD_set_ne _ _ _ _ _ (Ne.symm hvw)
          · rw [if_neg hc, if_neg (by tauto)]
        have hs2'_eq : ∀ v < d.n, s2'.getD v 0 =
            if v = scanV ∧ YMask.getD scanV 0 = 1 ∧ inS1' = 0 then 1 else s2.getD v 0 := by
          intro v _
          dsimp only [s2']
          by_cases hc : YMask.getD scanV 0 = 1 ∧ inS1' = 0
          · rw [if_pos hc]
            by_cases hvw : v = scanV
            · subst hvw; rw [if_pos ⟨rfl, hc⟩]; exact getD_set_self _ _ _ _ (by rw [hinv.s2_len]; omega)
            · rw [if_neg (by tauto)]; exact getD_set_ne _ _ _ _ _ (Ne.symm hvw)
          · rw [if_neg hc, if_neg (by tauto)]
        have hq_mem_U' : ∀ k < qTail + 1, compQ'.getD k 0 < d.n ∧ UMask.getD (compQ'.getD k 0) 0 = 1 := by
          intro k hk; rw [hcq'_eq k hk]; split_ifs
          · exact ⟨h3, h4.1⟩
          · exact hinv.q_mem_U k (by omega)
        have hq_inj' : ∀ k₁ < qTail + 1, ∀ k₂ < qTail + 1,
            compQ'.getD k₁ 0 = compQ'.getD k₂ 0 → k₁ = k₂ := by
          intro k₁ hk₁ k₂ hk₂ hEq
          rw [hcq'_eq k₁ hk₁, hcq'_eq k₂ hk₂] at hEq
          split_ifs at hEq with h1' h2' h2'
          · omega
          · exact absurd hEq.symm (hsv_not_q k₂ (by omega))
          · exact absurd hEq (hsv_not_q k₁ (by omega))
          · exact hinv.q_inj k₁ (by omega) k₂ (by omega) hEq
        refine ⟨rfl, rfl, rfl, ⟨by simp [vis', hinv.vis_len], by simp [compQ', hinv.compQ_len],
          by dsimp only [s1']; split_ifs <;> simp [hinv.s1_len],
          by dsimp only [s2']; split_ifs <;> simp [hinv.s2_len],
          fun v hv => by rw [hvis'_eq v hv]; split_ifs <;> [exact le_rfl; exact hinv.vis_01 v hv],
          fun v hv => by rw [hs1'_eq v hv]; split_ifs <;> [exact le_rfl; exact hinv.s1_01 v hv],
          fun v hv => by rw [hs2'_eq v hv]; split_ifs <;> [exact le_rfl; exact hinv.s2_01 v hv],
          by dsimp only [inS1']; split_ifs <;> omega, hinv.heavyFlag_01,
          by omega, by omega, by omega, hqt1_le,
          hq_mem_U', hq_inj', ?_, ?_, ?_, ?_, fun _ hk => by omega, ?_, ?_, ?_,
          hinv.accMass_le, ?_, ?_, fun h => by omega, ?_⟩⟩
        · intro v hv
          rw [hvis'_eq v hv]
          by_cases hvw : v = scanV
          · subst hvw; simp only [ite_true, true_iff]
            exact ⟨qTail, by omega, by rw [hcq'_eq qTail (by omega), if_pos rfl]⟩
          · rw [if_neg hvw, hinv.vis_iff v hv]
            constructor
            · rintro ⟨k, hk, hEq⟩
              exact ⟨k, by omega, by rw [hcq'_eq k (by omega), if_neg (by omega)]; exact hEq⟩
            · rintro ⟨k, hk, hEq⟩
              rw [hcq'_eq k hk] at hEq
              by_cases hkq : k = qTail
              · rw [if_pos hkq] at hEq; exact absurd hEq.symm hvw
              · rw [if_neg hkq] at hEq; exact ⟨k, by omega, hEq⟩
        · intro v hv hvU
          rw [hvis'_eq v (by omega)]
          by_cases hvw : v = scanV
          · rw [if_pos hvw]
          · rw [if_neg hvw]; exact hinv.scan_done v (by omega) hvU
        · intro _
          rw [hqh_eq, hcq'_eq qTail (by omega), if_pos rfl]
          exact ⟨le_rfl, henv.csr.off_mono ⟨scanV, h3⟩, rfl⟩
        · intro k hk w' hadj' hw'U
          have hck : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k (by omega), if_neg (by omega)]
          have hadj0 : (fsTruncG d Γ).Adj ⟨compQ.getD k 0, (hinv.q_mem_U k hk).1⟩ w' := by
            convert hadj' using 1; exact Fin.ext hck.symm
          obtain ⟨j, hj, hjEq⟩ := hinv.comp_closed k (by omega) w' hadj0 hw'U
          exact ⟨j, by omega, by rw [hcq'_eq j (by omega), if_neg (by omega)]; exact hjEq⟩
        · refine ⟨Function.update side ⟨scanV, h3⟩ (decide (inS1' = 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv1 hvY
            by_cases hvw : v = ⟨scanV, h3⟩
            · subst hvw
              have hvYs : YMask.getD scanV 0 = 1 := hvY
              have hs1v : s1'.getD scanV 0 = if inS1' = 1 then 1 else s1.getD scanV 0 := by
                rw [hs1'_eq scanV h3]; by_cases hi : inS1' = 1
                · rw [if_pos ⟨rfl, hvYs, hi⟩, if_pos hi]
                · rw [if_neg (by tauto), if_neg hi]
              have hs2v : s2'.getD scanV 0 = if inS1' = 0 then 1 else s2.getD scanV 0 := by
                rw [hs2'_eq scanV h3]; by_cases hi : inS1' = 0
                · rw [if_pos ⟨rfl, hvYs, hi⟩, if_pos hi]
                · rw [if_neg (by tauto), if_neg hi]
              have h0 := hside_v0 ⟨scanV, h3⟩ h4.2
              have hin01 : inS1' ≤ 1 := by dsimp only [inS1']; split_ifs <;> omega
              change (s1'.getD scanV 0 = 1 ↔ Function.update side ⟨scanV, h3⟩ (decide (inS1' = 1)) ⟨scanV, h3⟩ = true) ∧
                (s2'.getD scanV 0 = 1 ↔ Function.update side ⟨scanV, h3⟩ (decide (inS1' = 1)) ⟨scanV, h3⟩ = false)
              rw [Function.update_self, hs1v, hs2v]
              have h01 : s1.getD scanV 0 = 0 := h0.1
              have h02 : s2.getD scanV 0 = 0 := h0.2
              by_cases hi : inS1' = 1
              · rw [if_pos hi, if_neg (by omega), hi, h02]; decide
              · have hi0 : inS1' = 0 := by omega
                rw [if_neg hi, if_pos hi0, hi0, h01]; decide
            · have hvw' : v.val ≠ scanV := fun h => hvw (Fin.ext h)
              rw [hvis'_eq v.val v.isLt, if_neg hvw'] at hv1
              rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt, if_neg (by tauto), if_neg (by tauto),
                Function.update_of_ne hvw]
              exact hside_y v hv1 hvY
          · intro v hv0
            rw [hvis'_eq v.val v.isLt] at hv0
            by_cases hvw : v.val = scanV
            · rw [if_pos hvw] at hv0; omega
            · rw [if_neg hvw] at hv0
              rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt, if_neg (by tauto), if_neg (by tauto)]
              exact hside_v0 v hv0
          · intro v hvNY
            by_cases hvw : v.val = scanV
            · have hsNY : YMask.getD scanV 0 ≠ 1 := by rwa [← hvw]
              rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt,
                if_neg (fun h => hsNY h.2.1), if_neg (fun h => hsNY h.2.1)]
              exact hside_ny v hvNY
            · rw [hs1'_eq v.val v.isLt, hs2'_eq v.val v.isLt, if_neg (by tauto), if_neg (by tauto)]
              exact hside_ny v hvNY
          · intro k hk
            have hkq : k = qTail := by omega
            have hck_v : compQ'.getD k 0 = scanV := by rw [hcq'_eq k hk.2, if_pos hkq]
            have hck : (⟨compQ'.getD k 0, (hq_mem_U' k hk.2).1⟩ : Fin d.n) = ⟨scanV, h3⟩ := Fin.ext hck_v
            rw [hck, Function.update_self]
          · intro k hk w' hadj' hw'U
            have hk' : k < qTail := by omega
            have hck_v : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k (by omega), if_neg (by omega)]
            have hck : (⟨compQ'.getD k 0, (hq_mem_U' k (by omega)).1⟩ : Fin d.n) =
                ⟨compQ.getD k 0, (hinv.q_mem_U k hk').1⟩ := Fin.ext hck_v
            rw [hck] at hadj' ⊢
            obtain ⟨hv1, hseq⟩ := hside_done k hk w' hadj' hw'U
            have hne1 : (⟨compQ.getD k 0, (hinv.q_mem_U k hk').1⟩ : Fin d.n) ≠ ⟨scanV, h3⟩ :=
              fun h => hsv_not_q k hk' (congrArg Fin.val h)
            have hne2 : w' ≠ ⟨scanV, h3⟩ := by
              intro h; subst h; have h4v := h4.2; change vis.getD scanV 0 = 1 at hv1; omega
            rw [hvis'_eq w'.val w'.isLt, if_neg (fun h => hne2 (Fin.ext h)),
              Function.update_of_ne hne1, Function.update_of_ne hne2]
            exact ⟨hv1, hseq⟩
          · intro _ idx hlo hhi
            rw [hqh_eq, hcq'_eq qTail (by omega), if_pos rfl] at hlo; omega
        · -- `curMass_eq`
          rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, Nat.zero_add,
            hcq'_eq qTail (by omega), if_pos rfl]
        · -- `accMass_eq`
          rw [← hcs_eq, hinv.accMass_eq]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkc : k < curStart := Finset.mem_range.mp hk
          have hkq : k < qTail := by omega
          have hck : compQ'.getD k 0 = compQ.getD k 0 := by rw [hcq'_eq k (by omega), if_neg (by omega)]
          have hs1k : s1'.getD (compQ.getD k 0) 0 = s1.getD (compQ.getD k 0) 0 := by
            rw [hs1'_eq _ (hinv.q_mem_U k hkq).1, if_neg (by have := hsv_not_q k hkq; tauto)]
          simp only [hck, hs1k]
        · intro _; dsimp only [inS1']; split_ifs with h <;> simp [h]
        · intro hsm k hk
          rw [hcq'_eq k (by omega), if_neg (by omega),
            hs2'_eq _ (hinv.q_mem_U k hk).1, if_neg (by have := hsv_not_q k hk; tauto)]
          exact hinv.s2_empty_if_small hsm k (by omega)
        · right
          rcases hinv.pot_ge with h1' | hpot
          · omega
          · have hsc_eq : compBFSScanned env.2.1 compQ' qHead (qTail + 1) (env.2.1.getD scanV 0) =
                compBFSScanned env.2.1 compQ qHead qTail curE := by
              unfold compBFSScanned
              rw [hqh_eq, if_pos (Nat.lt_succ_self qTail), if_neg (Nat.lt_irrefl qTail),
                hcq'_eq qTail (Nat.lt_succ_self qTail), if_pos rfl, Nat.sub_self, Nat.add_zero, Nat.add_zero]
              exact Finset.sum_congr rfl fun k hk => by
                have := Finset.mem_range.mp hk
                rw [hcq'_eq k (by omega), if_neg (by omega)]
            rw [hsc_eq]; omega
      -- Branch 3b: `scanV` skipped (not in `U` or already visited)
      · rw [if_neg h4]; dsimp only
        refine ⟨rfl, rfl, rfl, ⟨hinv.vis_len, hinv.compQ_len, hinv.s1_len, hinv.s2_len,
          hinv.vis_01, hinv.s1_01, hinv.s2_01, hinv.inS1_01, hinv.heavyFlag_01,
          by omega, hinv.curStart_le, hinv.qHead_le, hinv.qTail_le,
          hinv.q_mem_U, hinv.q_inj, hinv.vis_iff, ?_, hinv.edge_ptr, hinv.comp_closed,
          hinv.bfs_parent, hinv.side_exists, hinv.curMass_eq, hinv.accMass_eq,
          hinv.accMass_le, hinv.inS1_spec, hinv.s2_empty_if_small, hinv.heavy_spec, ?_⟩⟩
        · intro v hv hvU
          by_cases hvs : v = scanV
          · subst hvs
            have := hinv.vis_01 v h3
            by_contra hne; exact h4 ⟨hvU, by omega⟩
          · exact hinv.scan_done v (by omega) hvU
        · right
          rcases hinv.pot_ge with h1' | hpot
          · omega
          · omega

/-- Full exact specification of `compBFS`:
- If `heavyFlag = 1`: `heavyStart < heavyEnd ≤ d.n`, `compQ[heavyStart..heavyEnd)` are distinct
  vertices in `U`, every nonempty prefix `compPrefixSet d.n compQ heavyStart t` (`1 ≤ t ≤ heavyEnd - heavyStart`)
  has cardinality `t` and is connected in `fsTruncG d Γ`, and `d.piTotal < 8 * M' * mass(comp ∩ Y ∩ W)`.
- If `heavyFlag = 0`: `s1, s2` are disjoint binary masks partitioning `Y ∩ U`, no `fsTruncG d Γ`-edge
  within `U` crosses between the components of `s1` and `s2` (witnessed by a constant-on-`U`-edges
  coloring `side : Fin d.n → Bool`), and `mass(s1 ∩ W) ≤ 2 * piTotal / (8 * M')`; in particular,
  if `3 * piTotal < 8 * M' * mass(Y ∩ U ∩ W)`, then BOTH `s1 ∩ W` and `s2 ∩ W` have mass `> piTotal / (8 * M')`. -/
private theorem compBFS_spec {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    (M' : ℕ) (UMask YMask WMask : List ℕ) :
    let out := compBFS (env, (M', UMask, YMask, WMask))
    let heavyFlag := out.1.1; let heavyStart := out.1.2.1; let heavyEnd := out.1.2.2
    let compQ := out.2.1; let s1 := out.2.2.1; let s2 := out.2.2.2
    heavyFlag ≤ 1 ∧ compQ.length = d.n ∧ s1.length = d.n ∧ s2.length = d.n ∧
    (∀ v < d.n, s1.getD v 0 ≤ 1 ∧ s2.getD v 0 ≤ 1) ∧
    (heavyFlag = 1 →
      heavyStart < heavyEnd ∧ heavyEnd ≤ d.n ∧
      (∀ k, heavyStart ≤ k → k < heavyEnd → compQ.getD k 0 < d.n ∧ UMask.getD (compQ.getD k 0) 0 = 1) ∧
      (∀ k₁, heavyStart ≤ k₁ → k₁ < heavyEnd → ∀ k₂, heavyStart ≤ k₂ → k₂ < heavyEnd →
        compQ.getD k₁ 0 = compQ.getD k₂ 0 → k₁ = k₂) ∧
      (∀ k, heavyStart < k → k < heavyEnd →
        ∃ p, heavyStart ≤ p ∧ p < k ∧
          ∃ (hp : compQ.getD p 0 < d.n) (hk : compQ.getD k 0 < d.n),
            (fsTruncG d Γ).Adj ⟨compQ.getD p 0, hp⟩ ⟨compQ.getD k 0, hk⟩) ∧
      d.piTotal < 8 * M' * (∑ v ∈ compPrefixSet d.n compQ heavyStart (heavyEnd - heavyStart),
        if YMask.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1 then d.piNum v else 0)) ∧
    (heavyFlag = 0 →
      (∃ side : Fin d.n → Bool,
        (∀ v : Fin d.n, UMask.getD v.val 0 = 1 → YMask.getD v.val 0 = 1 →
          (s1.getD v.val 0 = 1 ↔ side v = true) ∧ (s2.getD v.val 0 = 1 ↔ side v = false)) ∧
        (∀ v : Fin d.n, UMask.getD v.val 0 ≠ 1 → s1.getD v.val 0 = 0 ∧ s2.getD v.val 0 = 0) ∧
        (∀ v : Fin d.n, YMask.getD v.val 0 ≠ 1 → s1.getD v.val 0 = 0 ∧ s2.getD v.val 0 = 0) ∧
        (∀ u w : Fin d.n, (fsTruncG d Γ).Adj u w →
          UMask.getD u.val 0 = 1 → UMask.getD w.val 0 = 1 → side u = side w)) ∧
      8 * M' * (∑ v : Fin d.n, if s1.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1 then d.piNum v else 0) ≤
        2 * d.piTotal ∧
      (3 * d.piTotal < 8 * M' * (∑ v : Fin d.n,
          if UMask.getD v.val 0 = 1 ∧ YMask.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
          then d.piNum v else 0) →
        d.piTotal < 8 * M' * (∑ v : Fin d.n,
          if s1.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1 then d.piNum v else 0) ∧
        d.piTotal < 8 * M' * (∑ v : Fin d.n,
          if s2.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1 then d.piNum v else 0))) := by
  have hrun : ∀ k (s : CompBFSState),
      s.1.1.1 = k →
      s.1.2.2.2 = (d.n, M', d.piTotal) →
      s.2.1 = (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2.2) →
      s.2.2.1 = (UMask, YMask, WMask) →
      CompBFSInv d Γ env M' UMask YMask WMask
        s.1.1.1 s.1.1.2.1 s.1.1.2.2.1 s.1.1.2.2.2 s.1.2.1.1 s.1.2.1.2.1
        s.1.2.1.2.2.1 s.1.2.1.2.2.2 s.1.2.2.1.1 s.1.2.2.1.2.1
        s.1.2.2.1.2.2.1 s.1.2.2.1.2.2.2.1 s.1.2.2.1.2.2.2.2
        s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 →
      let fin := Countdown.run compBFSFlag compBFSStep k s
      compBFSFlag fin = 1 ∧
      CompBFSInv d Γ env M' UMask YMask WMask
        fin.1.1.1 fin.1.1.2.1 fin.1.1.2.2.1 fin.1.1.2.2.2 fin.1.2.1.1 fin.1.2.1.2.1
        fin.1.2.1.2.2.1 fin.1.2.1.2.2.2 fin.1.2.2.1.1 fin.1.2.2.1.2.1
        fin.1.2.2.1.2.2.1 fin.1.2.2.1.2.2.2.1 fin.1.2.2.1.2.2.2.2
        fin.2.2.2.1 fin.2.2.2.2.1 fin.2.2.2.2.2.1 fin.2.2.2.2.2.2 := by
    intro k
    induction k with
    | zero =>
      intro s hrem hmeta hgarr hmask hinv
      simp only [Countdown.run]
      have hflag1 : compBFSFlag s = 1 := by
        by_contra hne
        have hf0 : compBFSFlag s = 0 := by
          unfold compBFSFlag at hne ⊢; dsimp only at hne ⊢; split_ifs at hne ⊢ <;> omega
        have hhf0 : s.1.2.2.1.2.2.1 = 0 := by
          unfold compBFSFlag at hf0; dsimp only at hf0
          by_contra h1; have := hinv.heavyFlag_01; have : s.1.2.2.1.2.2.1 = 1 := by omega
          simp [this] at hf0
        have hsc := compBFSScanned_le_m henv.csr hinv.qHead_le hinv.qTail_le
          (fun j hj => (hinv.q_mem_U j hj).1) hinv.q_inj hinv.edge_ptr
        rcases hinv.pot_ge with h1 | h2
        · omega
        · have := hinv.scanV_le; have := hinv.qHead_le; have := hinv.curStart_le; have := hinv.qTail_le
          omega
      exact ⟨hflag1, hinv⟩
    | succ k ih =>
      intro s hrem hmeta hgarr hmask hinv
      simp only [Countdown.run]
      by_cases hf : compBFSFlag s = 0
      · rw [if_pos hf]
        obtain ⟨hm', hg', hmk', hinv'⟩ := compBFSInv_step hd hbi henv hmeta hgarr hmask hf hinv
        have hrem' : (compBFSStep s).1.1.1 = k := by
          unfold compBFSStep; dsimp only; split_ifs <;> dsimp only <;> omega
        exact ih (compBFSStep s) hrem' hm' hg' hmk' hinv'
      · rw [if_neg hf]
        have hf1 : compBFSFlag s = 1 := by
          unfold compBFSFlag at hf ⊢; dsimp only at hf ⊢; split_ifs at hf ⊢ <;> omega
        exact ⟨hf1, hinv⟩
  -- Initial invariant
  set init : CompBFSState :=
    (((3 * d.n + d.m + 2, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0, 0), (d.n, M', d.piTotal)),
     ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2.2),
      (UMask, YMask, WMask),
      (List.replicate d.n 0, List.replicate d.n 0, List.replicate d.n 0, List.replicate d.n 0)))
  have hinit : CompBFSInv d Γ env M' UMask YMask WMask
      (3 * d.n + d.m + 2) 0 0 0 0 0 0 0 0 1 0 0 0
      (List.replicate d.n 0) (List.replicate d.n 0) (List.replicate d.n 0) (List.replicate d.n 0) := by
    refine ⟨by simp, by simp, by simp, by simp,
      fun v _ => by simp, fun v _ => by simp, fun v _ => by simp,
      le_rfl, Nat.zero_le 1, Nat.zero_le _, le_rfl, le_rfl, Nat.zero_le _,
      fun _ h => by omega, fun _ h => by omega,
      fun v _ => by simp, fun _ h => by omega, fun h => by omega,
      fun _ h => by omega, fun _ h => by omega,
      ⟨fun _ => true, fun v hv => by simp at hv, fun v _ => by simp, fun v _ => by simp,
        fun _ h => by omega, fun _ h => by omega, fun h => by omega⟩,
      by simp, by simp, by simp, fun h => by omega, fun _ _ h => by omega,
      fun h => by omega, Or.inr (by simp [compBFSScanned])⟩
  have hfin_eq : compBFS (env, (M', UMask, YMask, WMask)) =
      let fin := Countdown.run compBFSFlag compBFSStep (3 * d.n + d.m + 2) init
      ((fin.1.2.2.1.2.2.1, fin.1.2.2.1.2.2.2.1, fin.1.2.2.1.2.2.2.2),
       (fin.2.2.2.2.1, fin.2.2.2.2.2.1, fin.2.2.2.2.2.2)) := by
    unfold compBFS Countdown.output compBFSRem; dsimp only
    rw [henv.n_eq, henv.m_eq, henv.piTotal_eq]
  rw [hfin_eq]
  obtain ⟨hflag1, hinv⟩ := hrun (3 * d.n + d.m + 2) init rfl rfl rfl rfl hinit
  set fin := Countdown.run compBFSFlag compBFSStep (3 * d.n + d.m + 2) init
  dsimp only
  refine ⟨hinv.heavyFlag_01, hinv.compQ_len, hinv.s1_len, hinv.s2_len,
    fun v hv => ⟨hinv.s1_01 v hv, hinv.s2_01 v hv⟩, ?_, ?_⟩
  · -- Case `heavyFlag = 1`
    intro hhf1
    obtain ⟨hhs_lt, hhe_le, hpar, hmass⟩ := hinv.heavy_spec hhf1
    refine ⟨hhs_lt, hhe_le.trans hinv.qTail_le,
      fun k hk1 hk2 => hinv.q_mem_U k (lt_of_lt_of_le hk2 hhe_le),
      fun k₁ hk₁1 hk₁2 k₂ hk₂1 hk₂2 hEq =>
        hinv.q_inj k₁ (lt_of_lt_of_le hk₁2 hhe_le) k₂ (lt_of_lt_of_le hk₂2 hhe_le) hEq,
      fun k hk1 hk2 => by
        obtain ⟨p, hp1, hp2, hp_lt, hk_lt, hpAdj⟩ := hpar k ⟨hk1, hk2⟩
        exact ⟨p, hp1, hp2, (hinv.q_mem_U p hp_lt).1, (hinv.q_mem_U k hk_lt).1, hpAdj⟩,
      ?_⟩
    -- Relate `Finset.Ico heavyStart heavyEnd` sum to `compPrefixSet` sum via injection
    have hn_pos : 0 < d.n := by have := hinv.qTail_le; omega
    let f : ℕ → Fin d.n := fun k =>
      if hk : k < fin.1.1.2.2.2 then ⟨fin.2.2.2.2.1.getD k 0, (hinv.q_mem_U k hk).1⟩
      else ⟨0, hn_pos⟩
    have himg : (Finset.Ico fin.1.2.2.1.2.2.2.1 fin.1.2.2.1.2.2.2.2).image f =
        compPrefixSet d.n fin.2.2.2.2.1 fin.1.2.2.1.2.2.2.1
          (fin.1.2.2.1.2.2.2.2 - fin.1.2.2.1.2.2.2.1) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_Ico, compPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, ⟨hk1, hk2⟩, hfk⟩
        have hkq : k < fin.1.1.2.2.2 := lt_of_lt_of_le hk2 hhe_le
        simp only [f, dif_pos hkq, Fin.ext_iff] at hfk
        exact ⟨k - fin.1.2.2.1.2.2.2.1, by omega, by rw [Nat.add_sub_of_le hk1]; exact hfk⟩
      · rintro ⟨j, hj, hjEq⟩
        refine ⟨fin.1.2.2.1.2.2.2.1 + j, ⟨by omega, by omega⟩, ?_⟩
        simp only [f, dif_pos (by omega : fin.1.2.2.1.2.2.2.1 + j < fin.1.1.2.2.2)]
        exact Fin.ext hjEq
    have hsum_eq : (∑ k ∈ Finset.Ico fin.1.2.2.1.2.2.2.1 fin.1.2.2.1.2.2.2.2,
        if YMask.getD (fin.2.2.2.2.1.getD k 0) 0 = 1 ∧ WMask.getD (fin.2.2.2.2.1.getD k 0) 0 = 1
        then env.2.2.2.2.1.getD (fin.2.2.2.2.1.getD k 0) 0 else 0) =
      ∑ v ∈ compPrefixSet d.n fin.2.2.2.2.1 fin.1.2.2.1.2.2.2.1
          (fin.1.2.2.1.2.2.2.2 - fin.1.2.2.1.2.2.2.1),
        if YMask.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1 then d.piNum v else 0 := by
      rw [← himg, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkq : k < fin.1.1.2.2.2 := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hhe_le
        simp only [f, dif_pos hkq]
        have hpi := henv.piNum_eq ⟨fin.2.2.2.2.1.getD k 0, (hinv.q_mem_U k hkq).1⟩
        rw [hpi]
      · intro a ha b hb hab
        have ha' : a < fin.1.1.2.2.2 := lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 hhe_le
        have hb' : b < fin.1.1.2.2.2 := lt_of_lt_of_le (Finset.mem_Ico.mp hb).2 hhe_le
        simp only [f, dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
        exact hinv.q_inj a ha' b hb' hab
    rwa [← hsum_eq]
  · -- Case `heavyFlag = 0`
    intro hhf0
    have hmeta_fin : fin.1.2.2.2.1 = d.n := by
      have hpres : ∀ t (s : CompBFSState),
          (Countdown.run compBFSFlag compBFSStep t s).1.2.2.2.1 = s.1.2.2.2.1 := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro s; simp only [Countdown.run]; split_ifs
          · rw [ih]; unfold compBFSStep; dsimp only; split_ifs <;> rfl
          · rfl
      exact hpres _ init
    have hdone : fin.1.1.2.2.1 = fin.1.1.2.2.2 ∧ d.n ≤ fin.1.1.2.1 ∧
        fin.1.2.1.2.2.1 = fin.1.1.2.2.2 := by
      unfold compBFSFlag at hflag1; dsimp only at hflag1
      by_cases hcond : fin.1.2.2.1.2.2.1 = 1 ∨
          (fin.1.1.2.2.1 = fin.1.1.2.2.2 ∧ fin.1.2.2.2.1 ≤ fin.1.1.2.1 ∧ fin.1.2.1.2.2.1 = fin.1.1.2.2.2)
      · rcases hcond with h1 | h2
        · omega
        · rwa [hmeta_fin] at h2
      · rw [if_neg hcond] at hflag1; omega
    obtain ⟨hqh_eq, hsc_ge, hcs_eq⟩ := hdone
    have hvis_U : ∀ v : Fin d.n, fin.2.2.2.1.getD v.val 0 = 1 ↔ UMask.getD v.val 0 = 1 := by
      intro v
      constructor
      · intro hv1
        obtain ⟨k, hk, hkEq⟩ := (hinv.vis_iff v.val v.isLt).mp hv1
        rw [← hkEq]; exact (hinv.q_mem_U k hk).2
      · intro hvU
        exact hinv.scan_done v.val (lt_of_lt_of_le v.isLt hsc_ge) hvU
    obtain ⟨side, hside_y, hside_v0, hside_ny, _, hside_done, _⟩ := hinv.side_exists
    -- Match `accMass` to `∑ v : Fin d.n, if s1[v] = 1 ∧ W[v] = 1 then piNum v else 0`
    have hs1_sum_eq : fin.1.2.2.1.1 =
        ∑ v : Fin d.n, if fin.2.2.2.2.2.1.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
          then d.piNum v else 0 := by
      rw [hinv.accMass_eq, hcs_eq]
      by_cases hn0 : d.n = 0
      · have hqt0 : fin.1.1.2.2.2 = 0 := by have := hinv.qTail_le; omega
        rw [hqt0]; simp only [Finset.range_zero, Finset.sum_empty]
        symm; exact Finset.sum_eq_zero fun v _ => absurd v.isLt (by omega)
      · have hn_pos : 0 < d.n := by omega
        let f : ℕ → Fin d.n := fun k =>
          if hk : k < fin.1.1.2.2.2 then ⟨fin.2.2.2.2.1.getD k 0, (hinv.q_mem_U k hk).1⟩
          else ⟨0, hn_pos⟩
        have h1 : (∑ k ∈ Finset.range fin.1.1.2.2.2,
            if fin.2.2.2.2.2.1.getD (fin.2.2.2.2.1.getD k 0) 0 = 1 ∧
                WMask.getD (fin.2.2.2.2.1.getD k 0) 0 = 1
            then env.2.2.2.2.1.getD (fin.2.2.2.2.1.getD k 0) 0 else 0) =
          ∑ v ∈ (Finset.range fin.1.1.2.2.2).image f,
            if fin.2.2.2.2.2.1.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1 then d.piNum v else 0 := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hkq := Finset.mem_range.mp hk
            simp only [f, dif_pos hkq]
            rw [henv.piNum_eq ⟨fin.2.2.2.2.1.getD k 0, (hinv.q_mem_U k hkq).1⟩]
          · intro a ha b hb hab
            have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
            simp only [f, dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
            exact hinv.q_inj a ha' b hb' hab
        rw [h1]
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv_nmem => ?_
        have hv0 : fin.2.2.2.1.getD v.val 0 = 0 := by
          have hv01 := hinv.vis_01 v.val v.isLt
          by_contra hne
          obtain ⟨k, hk, hkEq⟩ := (hinv.vis_iff v.val v.isLt).mp (by omega)
          exact hv_nmem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by
            simp only [f, dif_pos hk]; exact Fin.ext hkEq⟩)
        have hs1_0 := (hside_v0 v hv0).1
        rw [if_neg (by omega)]
    refine ⟨⟨side, ?_, ?_, hside_ny, ?_⟩, ?_, ?_⟩
    · intro v hvU hvY
      exact hside_y v ((hvis_U v).mpr hvU) hvY
    · intro v hvNU
      have hv0 : fin.2.2.2.1.getD v.val 0 = 0 := by
        have hv01 := hinv.vis_01 v.val v.isLt
        by_contra hne; exact hvNU ((hvis_U v).mp (by omega))
      exact hside_v0 v hv0
    · intro u w hadj huU hwU
      obtain ⟨k, hk, hkEq⟩ := (hinv.vis_iff u.val u.isLt).mp ((hvis_U u).mpr huU)
      have hadj' : (fsTruncG d Γ).Adj ⟨fin.2.2.2.2.1.getD k 0, (hinv.q_mem_U k hk).1⟩ w := by
        convert hadj using 1; exact Fin.ext hkEq
      have hres := (hside_done k (by omega) w hadj' hwU).2
      convert hres using 2; exact Fin.ext hkEq.symm
    · rw [← hs1_sum_eq]; exact hinv.accMass_le
    · intro h3a
      -- `∑ (U ∧ Y ∧ W) = ∑ (s1 ∧ W) + ∑ (s2 ∧ W)`
      have hpart : (∑ v : Fin d.n,
            if UMask.getD v.val 0 = 1 ∧ YMask.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
            then d.piNum v else 0) =
          (∑ v : Fin d.n, if fin.2.2.2.2.2.1.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
            then d.piNum v else 0) +
          (∑ v : Fin d.n, if fin.2.2.2.2.2.2.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
            then d.piNum v else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : UMask.getD v.val 0 = 1
        · by_cases hy : YMask.getD v.val 0 = 1
          · obtain ⟨hs1_iff, hs2_iff⟩ := hside_y v ((hvis_U v).mpr hu) hy
            cases hsv : side v
            · have hs1n : fin.2.2.2.2.2.1.getD v.val 0 ≠ 1 := by intro h; have := hs1_iff.mp h; rw [hsv] at this; exact Bool.noConfusion this
              have hs2y : fin.2.2.2.2.2.2.getD v.val 0 = 1 := hs2_iff.mpr hsv
              by_cases hw : WMask.getD v.val 0 = 1
              · rw [if_pos ⟨hu, hy, hw⟩, if_neg (fun h => hs1n h.1), if_pos ⟨hs2y, hw⟩, Nat.zero_add]
              · rw [if_neg (fun h => hw h.2.2), if_neg (fun h => hw h.2), if_neg (fun h => hw h.2)]
            · have hs1y : fin.2.2.2.2.2.1.getD v.val 0 = 1 := hs1_iff.mpr hsv
              have hs2n : fin.2.2.2.2.2.2.getD v.val 0 ≠ 1 := by intro h; have := hs2_iff.mp h; rw [hsv] at this; exact Bool.noConfusion this
              by_cases hw : WMask.getD v.val 0 = 1
              · rw [if_pos ⟨hu, hy, hw⟩, if_pos ⟨hs1y, hw⟩, if_neg (fun h => hs2n h.1), Nat.add_zero]
              · rw [if_neg (fun h => hw h.2.2), if_neg (fun h => hw h.2), if_neg (fun h => hw h.2)]
          · obtain ⟨h10, h20⟩ := hside_ny v hy
            rw [if_neg (fun h => hy h.2.1), if_neg (by omega), if_neg (by omega)]
        · have hv0 : fin.2.2.2.1.getD v.val 0 = 0 := by
            have := hinv.vis_01 v.val v.isLt
            by_contra hne; exact hu ((hvis_U v).mp (by omega))
          obtain ⟨h10, h20⟩ := hside_v0 v hv0
          rw [if_neg (fun h => hu h.1), if_neg (by omega), if_neg (by omega)]
      have hs1_gt : d.piTotal < 8 * M' *
          (∑ v : Fin d.n, if fin.2.2.2.2.2.1.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
            then d.piNum v else 0) := by
        by_contra hle; push Not at hle
        rw [← hs1_sum_eq] at hle
        have hs2_zero : (∑ v : Fin d.n,
            if fin.2.2.2.2.2.2.getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
            then d.piNum v else 0) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hu : UMask.getD v.val 0 = 1
          · obtain ⟨k, hk, hkEq⟩ := (hinv.vis_iff v.val v.isLt).mp ((hvis_U v).mpr hu)
            have h0 := hinv.s2_empty_if_small hle k (by omega)
            rw [hkEq] at h0; rw [if_neg (by omega)]
          · have hv0 : fin.2.2.2.1.getD v.val 0 = 0 := by
              have := hinv.vis_01 v.val v.isLt
              by_contra hne; exact hu ((hvis_U v).mp (by omega))
            have h0 := (hside_v0 v hv0).2; rw [if_neg (by omega)]
        rw [hpart, hs2_zero, Nat.add_zero, ← hs1_sum_eq] at h3a
        omega
      refine ⟨hs1_gt, ?_⟩
      rw [hpart, Nat.mul_add, ← hs1_sum_eq] at h3a
      have hacc_le := hinv.accMass_le
      omega

/-- Every nonempty prefix `P_t = compPrefixSet d.n compQ start t` (`1 ≤ t ≤ len`) of a BFS queue
segment satisfying the parent property is nonempty, has `card = t`, and induces a connected
subgraph of `fsTruncG d Γ`. -/
private theorem compBFS_prefix_connected {d : FarSetsRoundData} {Γ : SimpleGraph (Fin d.n)}
    {compQ : List ℕ} {start len : ℕ}
    (hlt : ∀ k, start ≤ k → k < start + len → compQ.getD k 0 < d.n)
    (hinj : ∀ k₁, start ≤ k₁ → k₁ < start + len → ∀ k₂, start ≤ k₂ → k₂ < start + len →
      compQ.getD k₁ 0 = compQ.getD k₂ 0 → k₁ = k₂)
    (hpar : ∀ k, start < k → k < start + len →
      ∃ p, start ≤ p ∧ p < k ∧
        ∃ (hp : compQ.getD p 0 < d.n) (hk : compQ.getD k 0 < d.n),
          (fsTruncG d Γ).Adj ⟨compQ.getD p 0, hp⟩ ⟨compQ.getD k 0, hk⟩)
    {t : ℕ} (ht1 : 1 ≤ t) (ht_le : t ≤ len) :
    (compPrefixSet d.n compQ start t).Nonempty ∧
    ((fsTruncG d Γ).induce {w : Fin d.n | w ∈ compPrefixSet d.n compQ start t}).Connected := by
  let P := compPrefixSet d.n compQ start t
  have hmem : ∀ j (hj : j < t), (⟨compQ.getD (start + j) 0, hlt (start + j) (by omega) (by omega)⟩ : Fin d.n) ∈ P := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj, rfl⟩⟩
  have hroot_mem : (⟨compQ.getD start 0, hlt start le_rfl (by omega)⟩ : Fin d.n) ∈ P := by
    simpa using hmem 0 (by omega)
  refine ⟨⟨_, hroot_mem⟩, ?_⟩
  let r0 : {w : Fin d.n // w ∈ P} := ⟨⟨compQ.getD start 0, hlt start le_rfl (by omega)⟩, hroot_mem⟩
  have hreach_root : ∀ j (hj : j < t),
      ((fsTruncG d Γ).induce {w : Fin d.n | w ∈ P}).Reachable r0
        ⟨⟨compQ.getD (start + j) 0, hlt (start + j) (by omega) (by omega)⟩, hmem j hj⟩ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; exact SimpleGraph.Reachable.refl r0
      · obtain ⟨p, hp1, hp2, hp_lt, hk_lt, hadj⟩ := hpar (start + j) (by omega) (by omega)
        have hjp : p - start < j := by omega
        have hp_eq : start + (p - start) = p := by omega
        have hp_reach := ih (p - start) hjp (by omega)
        have hadj_ind : ((fsTruncG d Γ).induce {w : Fin d.n | w ∈ P}).Adj
            ⟨⟨compQ.getD (start + (p - start)) 0, hlt _ (by omega) (by omega)⟩, hmem (p - start) (by omega)⟩
            ⟨⟨compQ.getD (start + j) 0, hlt _ (by omega) (by omega)⟩, hmem j hj⟩ := by
          change (fsTruncG d Γ).Adj ⟨compQ.getD (start + (p - start)) 0, _⟩ ⟨compQ.getD (start + j) 0, _⟩
          convert hadj using 1
          exact Fin.ext (congrArg (fun x => compQ.getD x 0) hp_eq)
        exact hp_reach.trans hadj_ind.reachable
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨r0⟩
  have hto_root : ∀ x : {w : Fin d.n // w ∈ P},
      ((fsTruncG d Γ).induce {w : Fin d.n | w ∈ P}).Reachable r0 x := by
    intro ⟨v, hv⟩
    obtain ⟨j, hj, hjEq⟩ := (Finset.mem_filter.mp hv).2
    have hEq : (⟨⟨compQ.getD (start + j) 0, hlt _ (by omega) (by omega)⟩, hmem j hj⟩ :
        {w : Fin d.n // w ∈ P}) = ⟨v, hv⟩ := Subtype.ext (Fin.ext hjEq)
    rw [← hEq]; exact hreach_root j hj
  exact (hto_root a).symm.trans (hto_root b)

/-- When `U = truncBall Γ d.ellReal (1/48) Y (1/96)` and `side` is constant on `fsTruncG d Γ`-edges
inside `U`, the `side = true` and `side = false` subsets of `Y` satisfy `FarInTrunc Γ ℓ (1/48) (1/48)`. -/
private theorem compBFS_farInTrunc {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} {UMask YMask s1 s2 : List ℕ}
    {Y : Finset (Fin d.n)}
    (hY_iff : ∀ v : Fin d.n, YMask.getD v.val 0 = 1 ↔ v ∈ Y)
    (hU_iff : ∀ v : Fin d.n, UMask.getD v.val 0 = 1 ↔ v ∈ truncBall Γ d.ellReal (1 / 48) Y (1 / 96))
    {side : Fin d.n → Bool}
    (hs_part : ∀ v : Fin d.n, UMask.getD v.val 0 = 1 → YMask.getD v.val 0 = 1 →
      (s1.getD v.val 0 = 1 ↔ side v = true) ∧ (s2.getD v.val 0 = 1 ↔ side v = false))
    (hs_nU : ∀ v : Fin d.n, UMask.getD v.val 0 ≠ 1 → s1.getD v.val 0 = 0 ∧ s2.getD v.val 0 = 0)
    (hs_nY : ∀ v : Fin d.n, YMask.getD v.val 0 ≠ 1 → s1.getD v.val 0 = 0 ∧ s2.getD v.val 0 = 0)
    (hs_adj : ∀ u w : Fin d.n, (fsTruncG d Γ).Adj u w →
      UMask.getD u.val 0 = 1 → UMask.getD w.val 0 = 1 → side u = side w) :
    FarInTrunc Γ d.ellReal (1 / 48) (1 / 48)
      (Finset.univ.filter fun v => s1.getD v.val 0 = 1)
      (Finset.univ.filter fun v => s2.getD v.val 0 = 1) := by
  classical
  have hℓ : ∀ v : Fin d.n, 0 ≤ d.ellReal v := fun v =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro u hu w hw huw
  have hu1 : s1.getD u.val 0 = 1 := (Finset.mem_filter.mp hu).2
  have hw1 : s2.getD w.val 0 = 1 := (Finset.mem_filter.mp hw).2
  have huU : UMask.getD u.val 0 = 1 := by by_contra h; have := (hs_nU u h).1; omega
  have hwU : UMask.getD w.val 0 = 1 := by by_contra h; have := (hs_nU w h).2; omega
  have huY : u ∈ Y := (hY_iff u).mp (by by_contra h; have := (hs_nY u h).1; omega)
  have hwY : w ∈ Y := (hY_iff w).mp (by by_contra h; have := (hs_nY w h).2; omega)
  have hsu : side u = true := (hs_part u huU ((hY_iff u).mpr huY)).1.mp hu1
  have hsw : side w = false := (hs_part w hwU ((hY_iff w).mpr hwY)).2.mp hw1
  by_contra hle; push Not at hle
  obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ huw
  have hp_in_U : ∀ z ∈ p.1.support, UMask.getD z.val 0 = 1 := by
    intro z hz
    rw [hU_iff]
    let htake := p.1.takeUntil z hz
    let hdrop := p.1.dropUntil z hz
    have hspec := p.1.take_spec hz
    have hlen : vertexPathLen d.ellReal htake + vertexPathLen d.ellReal hdrop =
        vertexPathLen d.ellReal p.1 := by
      dsimp only [htake, hdrop]; rw [← vertexPathLen_append, hspec]
    rcases le_total (vertexPathLen d.ellReal htake) (vertexPathLen d.ellReal hdrop) with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨u, huY, ⟨htake⟩, (vertexDist_le_walkLen _ hℓ htake).trans (by linarith)⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨w, hwY, ⟨hdrop.reverse⟩, (vertexDist_le_walkLen _ hℓ hdrop.reverse).trans
          (by rw [vertexPathLen_reverse]; linarith)⟩⟩
  have hwalk_side : ∀ {a b : Fin d.n} (q : (fsTruncG d Γ).Walk a b),
      (∀ z ∈ q.support, UMask.getD z.val 0 = 1) → side a = side b := by
    intro a b q
    induction q with
    | nil => intro _; rfl
    | @cons x y _ hxy q' ihq =>
      intro hsub
      have hx : UMask.getD x.val 0 = 1 := hsub x (SimpleGraph.Walk.start_mem_support _)
      have hy : UMask.getD y.val 0 = 1 := hsub y (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x q'.start_mem_support)
      exact (hs_adj x y hxy hx hy).trans (ihq fun z hz => hsub z (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x hz))
  have hEq := hwalk_side p.1 hp_in_U
  rw [hsu, hsw] at hEq
  exact Bool.noConfusion hEq

/-! ## Section 4: Compiled Persistent `FarSets(M')` (`farSetsRegion`) -/

/-! ### 4.1 General Countdown Charge Helper & `O(n)` Mask Regions -/

private theorem fsCountdown_charge_le_inv {A : Type} (P : A → Prop) (flag : A → ℕ) (step : A → A)
    (cost : A → ℕ) (C : ℕ)
    (hP_step : ∀ s, P s → flag s = 0 → P (step s))
    (hC : ∀ s, P s → flag s = 0 → cost s ≤ C)
    (k : ℕ) (s : A) (hs : P s) :
    Countdown.charge flag step cost k s ≤ k * (C + 2) + 1 := by
  induction k generalizing s with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    simp only [Countdown.charge]
    split_ifs with h0
    · have h1 := ih (step s) (hP_step s hs h0)
      have h2 := hC s hs h0
      calc cost s + 2 + Countdown.charge flag step cost k (step s)
          ≤ C + 2 + (k * (C + 2) + 1) := by omega
        _ = (k + 1) * (C + 2) + 1 := by ring
    · omega

private instance fsCountdownMoreDec {S : Type} (r f : S → ℕ) :
    DecidablePred (Countdown.more r f) :=
  fun s => by unfold Countdown.more; infer_instance

/-- Linear pass-through wrapper for `fsMaskMassFn` returning `(mass, (mask, piNum))`. -/
private noncomputable def fsMaskMassKeepReg :
    VerifiedRegion (fun p : ℕ × List ℕ × List ℕ => (fsMaskMassFn p, p.2)) :=
  ((verified_moving_action (fun p : ℕ × List ℕ × List ℕ =>
      (((p.1, 0, 0), (p.2.1, p.2.2)) : FSMassState)))
    |>.thenDo fsMassLoopReg
    |>.thenDo (verified_moving_action (fun s : FSMassState => (s.1.2.2, s.2)))).congr (fun p => by
    have hpres : ∀ t (s : FSMassState),
        (Countdown.run fsMassFlag fsMassStep t s).2 = s.2 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih => intro s; simp only [Countdown.run, fsMassFlag, if_true]; exact ih (fsMassStep s)
    unfold fsMaskMassFn Countdown.output fsMassRem; dsimp only
    rw [hpres])

private theorem fsMaskMassKeepReg_cost (p : ℕ × List ℕ × List ℕ) :
    fsMaskMassKeepReg.plan.cost p ≤ 3 * p.1 + 3 := by
  dsimp only [fsMaskMassKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  have h : fsMassLoopReg.plan.cost ((p.1, 0, 0), (p.2.1, p.2.2)) ≤ 3 * p.1 + 1 :=
    countdown_charge_le_const_one fsMassFlag fsMassStep p.1 _
  omega

/-- Linear pass-through wrapper for `msDijkstra` returning `(env, dist)`. -/
private noncomputable def msDijkstraKeepReg :
    VerifiedRegion (fun x : MSDijkIn => (x.1, msDijkstra x)) :=
  ((verified_moving_action (fun x : MSDijkIn => ((x.1.1.1, x.1.1.2.2.1 + 1), x)))
      |>.thenDo (fsReplicateReg.first MSDijkIn)
      |>.thenDo (verified_moving_action (fun z : List ℕ × MSDijkIn =>
        (z.2.1.1.1 + z.2.1.1.2.1 + 2, (z.1, z.2))))
      |>.thenDo (zerosRegion.first (List ℕ × MSDijkIn))
      |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × MSDijkIn) =>
        (z.2.2.1.1.1 + z.2.2.1.1.2.1 + 2, (z.1, z.2.1, z.2.2))))
      |>.thenDo (zerosRegion.first (List ℕ × List ℕ × MSDijkIn))
      |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × List ℕ × MSDijkIn) =>
        let x := z.2.2.2
        let n := x.1.1.1; let infVal := x.1.1.2.2.1 + 1
        ((((n, 0, 0, infVal), (x.2.2, z.2.2.1, z.2.1, z.1)) : DijkSeedState),
          (x.1, x.2.1))))
      |>.thenDo (dijkSeedLoopReg.first (FSGraphEnv × ℕ))
      |>.thenDo (verified_moving_action (fun z : DijkSeedState × (FSGraphEnv × ℕ) =>
        (z.2.1.1.1 + z.2.1.1.2.1 + 2, (z.1.1.2.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2, z.2))))
      |>.thenDo (ceilLogRegion.first (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ)))
      |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ)) =>
        (z.2.2.2.2.2.1.1.1, z)))
      |>.thenDo (zerosRegion.first (ℕ × (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ))))
      |>.thenDo (verified_moving_action
        (fun z : List ℕ × (ℕ × (ℕ × List ℕ × List ℕ × List ℕ × (FSGraphEnv × ℕ))) =>
          let settled0 := z.1; let lg := z.2.1
          let hSz0 := z.2.2.1; let dist0 := z.2.2.2.1
          let hKey0 := z.2.2.2.2.1; let hVal0 := z.2.2.2.2.2.1
          let env := z.2.2.2.2.2.2.1; let useTrunc := z.2.2.2.2.2.2.2
          let n := env.1.1; let m := env.1.2.1; let infVal := env.1.2.2.1 + 1
          let rem0 := 2 * (n + m + 1) * (lg + 5)
          (((((rem0, 0, hSz0, 1), (0, 0, 0, 0), (infVal, useTrunc)),
            ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2),
             (dist0, settled0, hKey0, hVal0))) : DijkState),
           (env.1, env.2.2.2.2.1))))
      |>.thenDo (dijkLoopReg.first ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : DijkState × ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
          let fin := z.1; let env1 := z.2.1; let piNum := z.2.2
          let env' : FSGraphEnv :=
            (env1, (fin.2.1.1, fin.2.1.2.1, fin.2.1.2.2.1, piNum,
              fin.2.1.2.2.2.1, fin.2.1.2.2.2.2))
          (env', fin.2.2.1)))).congr (fun x => by
    have hpres : ∀ t (s : DijkState),
        (Countdown.run dijkFlag dijkStep t s).2.1 = s.2.1 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro s; simp only [Countdown.run]; split_ifs
        · rw [ih]; unfold dijkStep; dsimp only; split_ifs <;> rfl
        · rfl
    unfold msDijkstra Countdown.output dijkRem; dsimp only
    rw [hpres])

private theorem msDijkstraKeepReg_cost (x : MSDijkIn) :
    let n := x.1.1.1; let m := x.1.1.2.1
    msDijkstraKeepReg.plan.cost x ≤ 7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 60 := by
  dsimp only [msDijkstraKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  set n := x.1.1.1; set m := x.1.1.2.1; set infVal := x.1.1.2.2.1 + 1
  have hrep := fsReplicateReg_cost (n, infVal)
  have hseed : dijkSeedLoopReg.plan.cost
      ((n, 0, 0, infVal), (x.2.2, List.replicate n infVal,
        List.replicate (n + m + 2) 0, List.replicate (n + m + 2) 0)) ≤ 3 * n + 1 :=
    countdown_charge_le_const_one dijkSeedFlag dijkSeedStep n _
  have hclog : ceilLogRegion.plan.cost (n + m + 2) = 2 * (n + m + 2).log2 + 6 := rfl
  have hlog_le : (n + m + 2).log2 ≤ Nat.clog 2 (n + m + 2) := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 _
  have hloop : ∀ s : DijkState, dijkLoopReg.plan.cost s ≤ 3 * s.1.1.1 + 1 := fun s =>
    countdown_charge_le_const_one dijkFlag dijkStep s.1.1.1 s
  set seeded := Countdown.output dijkSeedRem dijkSeedFlag dijkSeedStep
    ((n, 0, 0, infVal), (x.2.2, List.replicate n infVal,
      List.replicate (n + m + 2) 0, List.replicate (n + m + 2) 0))
  have hloop0 := hloop (((2 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 5), 0, seeded.1.2.2.1, 1),
    (0, 0, 0, 0), (infVal, x.2.1)),
    ((x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2),
     (seeded.2.2.1, List.replicate n 0, seeded.2.2.2.1, seeded.2.2.2.2)))
  dsimp only [seeded] at hloop0 ⊢
  have hlg_small : 2 * (n + m + 2).log2 ≤ (n + m + 1) * Nat.clog 2 (n + m + 2) + 2 := by
    by_cases h0 : n + m = 0
    · have hnm2 : n + m + 2 = 2 := by omega
      have hlog2 : (2 : ℕ).log2 = 1 := rfl
      rw [hnm2, hlog2]; omega
    · have : 2 ≤ n + m + 1 := by omega
      nlinarith
  nlinarith

/-- Linear pass-through wrapper for `compBFS` returning `((env, UMask, YMask, WMask), compBFS x)`. -/
private noncomputable def compBFSKeepReg :
    VerifiedRegion (fun x : CompBFSIn => ((x.1, x.2.2), compBFS x)) :=
  ((verified_moving_action (fun x : CompBFSIn => (x.1.1.1, x)))
    |>.thenDo (zerosRegion.first CompBFSIn)
    |>.thenDo (verified_moving_action (fun z : List ℕ × CompBFSIn => (z.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × CompBFSIn))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × CompBFSIn) => (z.2.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × CompBFSIn))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × List ℕ × CompBFSIn) => (z.2.2.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × List ℕ × CompBFSIn))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × List ℕ × List ℕ × CompBFSIn) =>
        let s2 := z.1; let s1 := z.2.1; let compQ := z.2.2.1; let vis := z.2.2.2.1
        let x := z.2.2.2.2
        let env := x.1; let M' := x.2.1
        let UMask := x.2.2.1; let YMask := x.2.2.2.1; let WMask := x.2.2.2.2
        let n := env.1.1; let m := env.1.2.1; let piTot := env.1.2.2.2.1
        (((((3 * n + m + 2, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0, 0), (n, M', piTot)),
          ((env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2.2),
           (UMask, YMask, WMask), (vis, compQ, s1, s2))) : CompBFSState),
         (env.1, env.2.2.2.2.2.1))))
    |>.thenDo (compBFSLoopReg.first ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : CompBFSState × ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ) =>
        let fin := z.1; let env1 := z.2.1; let ellNum := z.2.2
        let env' : FSGraphEnv :=
          (env1, (fin.2.1.1, fin.2.1.2.1, fin.2.1.2.2.1, fin.2.1.2.2.2.1,
            ellNum, fin.2.1.2.2.2.2))
        ((env', fin.2.2.1),
         ((fin.1.2.2.1.2.2.1, fin.1.2.2.1.2.2.2.1, fin.1.2.2.1.2.2.2.2),
          (fin.2.2.2.2.1, fin.2.2.2.2.2.1, fin.2.2.2.2.2.2)))))).congr (fun x => by
    have hpres : ∀ t (s : CompBFSState),
        (Countdown.run compBFSFlag compBFSStep t s).2.1 = s.2.1 ∧
        (Countdown.run compBFSFlag compBFSStep t s).2.2.1 = s.2.2.1 := by
      intro t; induction t with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ t ih =>
        intro s; simp only [Countdown.run]; split_ifs
        · obtain ⟨h1, h2⟩ := ih (compBFSStep s)
          rw [h1, h2]; unfold compBFSStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    unfold compBFS Countdown.output compBFSRem; dsimp only
    rw [(hpres _ _).1, (hpres _ _).2])

private theorem compBFSKeepReg_cost (x : CompBFSIn) :
    compBFSKeepReg.plan.cost x ≤ 34 * x.1.1.1 + 4 * x.1.1.2.1 + 40 := by
  dsimp only [compBFSKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  set n := x.1.1.1; set m := x.1.1.2.1
  have hloop : ∀ s : CompBFSState, compBFSLoopReg.plan.cost s ≤ 3 * s.1.1.1 + 1 := fun s =>
    countdown_charge_le_const_one compBFSFlag compBFSStep s.1.1.1 s
  have h0 := hloop (((3 * n + m + 2, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0, 0), n, x.2.1, x.1.1.2.2.2.1),
    (x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.2), (x.2.2.1, x.2.2.2.1, x.2.2.2.2),
    List.replicate n 0, List.replicate n 0, List.replicate n 0, List.replicate n 0)
  dsimp only at h0
  omega

/-- `fsDistMask ((n, mult, rhs), dist)`: mask of vertices `v < n` with `mult * dist[v] ≤ rhs`. -/
private def fsDistMaskWord (p : (ℕ × ℕ × ℕ) × List ℕ) (v : ℕ) : ℕ :=
  if p.1.2.1 * p.2.getD v 0 ≤ p.1.2.2 then 1 else 0
private def fsDistMaskWork (p : (ℕ × ℕ × ℕ) × List ℕ) : ℕ := 3 * p.1.1 + 4
private instance : Growth fsDistMaskWork := by unfold fsDistMaskWork; infer_instance
private noncomputable def fsDistMaskFillReg :
    VerifiedRegion (fun p : (ℕ × ℕ × ℕ) × List ℕ => (p, (List.range p.1.1).map (fsDistMaskWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : (ℕ × ℕ × ℕ) × List ℕ => p.1.1) fsDistMaskWord,
    fsDistMaskWork, fill_cost (fun p : (ℕ × ℕ × ℕ) × List ℕ => p.1.1) fsDistMaskWord)

private def fsDistMask (p : (ℕ × ℕ × ℕ) × List ℕ) : List ℕ :=
  (List.range p.1.1).map (fsDistMaskWord p)

private noncomputable def fsDistMaskReg : VerifiedRegion fsDistMask :=
  (fsDistMaskFillReg.thenDo (verified_action (fun z : ((ℕ × ℕ × ℕ) × List ℕ) × List ℕ => z.2))).congr
    (fun _ => rfl)

private theorem fsDistMaskReg_cost (p : (ℕ × ℕ × ℕ) × List ℕ) :
    fsDistMaskReg.plan.cost p ≤ 3 * p.1.1 + 5 := by
  dsimp only [fsDistMaskReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change fsDistMaskWork p + 1 ≤ 3 * p.1.1 + 5
  unfold fsDistMaskWork; omega

private theorem fsDistMask_len (p : (ℕ × ℕ × ℕ) × List ℕ) : (fsDistMask p).length = p.1.1 := by
  simp [fsDistMask]

private theorem fsDistMask_getD (n mult rhs : ℕ) (dist : List ℕ) (v : ℕ) (hv : v < n) :
    (fsDistMask ((n, mult, rhs), dist)).getD v 0 =
      if mult * dist.getD v 0 ≤ rhs then 1 else 0 := by
  unfold fsDistMask
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  rfl

/-- `fsMaskOp ((n, op), (m1, m2))`: pointwise binary mask op
(`op = 0`: intersection `m1 ∧ m2`; `op = 1`: difference `m1 \ m2`; `op = 2`: union `m1 ∨ m2`). -/
private def fsMaskOpWord (p : (ℕ × ℕ) × (List ℕ × List ℕ)) (v : ℕ) : ℕ :=
  let op := p.1.2
  let a := p.2.1.getD v 0
  let b := p.2.2.getD v 0
  if op = 0 then (if a = 1 ∧ b = 1 then 1 else 0)
  else if op = 1 then (if a = 1 ∧ b = 0 then 1 else 0)
  else (if a = 1 ∨ b = 1 then 1 else 0)
private def fsMaskOpWork (p : (ℕ × ℕ) × (List ℕ × List ℕ)) : ℕ := 3 * p.1.1 + 4
private instance : Growth fsMaskOpWork := by unfold fsMaskOpWork; infer_instance
private noncomputable def fsMaskOpFillReg :
    VerifiedRegion (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      (p, (List.range p.1.1).map (fsMaskOpWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1.1) fsMaskOpWord,
    fsMaskOpWork, fill_cost (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => p.1.1) fsMaskOpWord)

private def fsMaskOp (p : (ℕ × ℕ) × (List ℕ × List ℕ)) : List ℕ :=
  (List.range p.1.1).map (fsMaskOpWord p)

private noncomputable def fsMaskOpReg : VerifiedRegion fsMaskOp :=
  (fsMaskOpFillReg.thenDo
    (verified_action (fun z : ((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ => z.2))).congr (fun _ => rfl)

private theorem fsMaskOpReg_cost (p : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    fsMaskOpReg.plan.cost p ≤ 3 * p.1.1 + 5 := by
  dsimp only [fsMaskOpReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change fsMaskOpWork p + 1 ≤ 3 * p.1.1 + 5
  unfold fsMaskOpWork; omega

private theorem fsMaskOp_len (p : (ℕ × ℕ) × (List ℕ × List ℕ)) : (fsMaskOp p).length = p.1.1 := by
  simp [fsMaskOp]

private theorem fsMaskOp_getD_inter (n : ℕ) (m1 m2 : List ℕ) (v : ℕ) (hv : v < n) :
    (fsMaskOp ((n, 0), (m1, m2))).getD v 0 = if m1.getD v 0 = 1 ∧ m2.getD v 0 = 1 then 1 else 0 := by
  unfold fsMaskOp
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  simp [fsMaskOpWord]

private theorem fsMaskOp_getD_diff (n : ℕ) (m1 m2 : List ℕ) (v : ℕ) (hv : v < n) :
    (fsMaskOp ((n, 1), (m1, m2))).getD v 0 = if m1.getD v 0 = 1 ∧ m2.getD v 0 = 0 then 1 else 0 := by
  unfold fsMaskOp
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  simp [fsMaskOpWord]

private theorem fsMaskOp_getD_union (n : ℕ) (m1 m2 : List ℕ) (v : ℕ) (hv : v < n) :
    (fsMaskOp ((n, 2), (m1, m2))).getD v 0 = if m1.getD v 0 = 1 ∨ m2.getD v 0 = 1 then 1 else 0 := by
  unfold fsMaskOp
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  simp [fsMaskOpWord]

/-- Singleton binary mask `fsSingleMask (n, q) = (List.replicate n 0).set q 1`. -/
private def fsSingleMask (p : ℕ × ℕ) : List ℕ := (List.replicate p.1 0).set p.2 1

private noncomputable def fsSingleMaskReg : VerifiedRegion fsSingleMask :=
  ((verified_moving_action (fun p : ℕ × ℕ => (p.1, p.2)))
    |>.thenDo (zerosRegion.first ℕ)
    |>.thenDo (verified_moving_action (fun z : List ℕ × ℕ => z.1.set z.2 1))).congr (fun _ => rfl)

private theorem fsSingleMaskReg_cost (p : ℕ × ℕ) :
    fsSingleMaskReg.plan.cost p ≤ 6 * p.1 + 7 := by
  dsimp only [fsSingleMaskReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  omega

private theorem fsSingleMask_getD (n q v : ℕ) (hq : q < n) :
    (fsSingleMask (n, q)).getD v 0 = if v = q then 1 else 0 := by
  unfold fsSingleMask
  by_cases hvq : v = q
  · subst hvq; rw [if_pos rfl]; exact getD_set_self _ _ _ _ (by simp [hq])
  · rw [if_neg hvq, getD_set_ne _ _ _ _ _ (Ne.symm hvq)]; simp

/-- Prefix mask builder `fsPrefixMask ((n, start, len), compQ)`: marks `{compQ[start + k] | k < len}`. -/
private abbrev FSPrefState := (ℕ × ℕ) × (List ℕ × List ℕ) -- `((rem, idx), (compQ, mask))`
private def fsPrefRem (s : FSPrefState) : ℕ := s.1.1
private def fsPrefFlag (_ : FSPrefState) : ℕ := 0
private def fsPrefStep (s : FSPrefState) : FSPrefState :=
  let v := s.2.1.getD s.1.2 0
  ((s.1.1 - 1, s.1.2 + 1), (s.2.1, s.2.2.set v 1))
private noncomputable def fsPrefStepReg : VerifiedRegion fsPrefStep := verified_action(fsPrefStep)
private noncomputable def fsPrefProbe : CheckedProbe (Countdown.more fsPrefRem fsPrefFlag) :=
  compile_checked_probe(Countdown.more fsPrefRem fsPrefFlag)
private def fsPrefBound : IterationBound (Kernel.call fsPrefStep fsPrefStepReg.plan.cost) where
  cap := fsLinEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
    SizeOK m s.2.1 ∧ SizeOK (m + 2) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h22.widen (by omega)⟩
  step := by
    intro m k s y j ⟨hm, hrem, hidx, hcq, hmsk⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hr := SizeOK.nat_iff.mp hrem; have hi := SizeOK.nat_iff.mp hidx
    unfold fsPrefStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hcq,
      SizeOK.rowSet hmsk (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ ⟨hm, hrem, hidx, hcq, hmsk⟩
    change SizeOK (5 * m + 4 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), hidx.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hcq.widen (by omega), hmsk.widen (by omega)⟩⟩
private instance : Growth fsPrefRem := by unfold fsPrefRem; infer_instance
private noncomputable def fsPrefLoopReg :
    VerifiedRegion (Countdown.output fsPrefRem fsPrefFlag fsPrefStep) :=
  VerifiedRegion.countdown fsPrefRem fsPrefFlag fsPrefStep fsPrefStepReg fsPrefProbe
    (fun _ _ => rfl) fsPrefBound

private def fsPrefixMask (p : (ℕ × ℕ × ℕ) × List ℕ) : List ℕ :=
  (Countdown.output fsPrefRem fsPrefFlag fsPrefStep
    ((p.1.2.2, p.1.2.1), (p.2, List.replicate p.1.1 0))).2.2

private noncomputable def fsPrefixMaskReg : VerifiedRegion fsPrefixMask :=
  ((verified_moving_action (fun p : (ℕ × ℕ × ℕ) × List ℕ => (p.1.1, p)))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × ((ℕ × ℕ × ℕ) × List ℕ) =>
      (((z.2.1.2.2, z.2.1.2.1), (z.2.2, z.1)) : FSPrefState)))
    |>.thenDo fsPrefLoopReg
    |>.thenDo (verified_moving_action (fun fin : FSPrefState => fin.2.2))).congr (fun _ => rfl)

/-- Linear pass-through wrapper for `fsPrefixMask` returning `(compQ, mask)`. -/
private noncomputable def fsPrefixMaskKeepReg :
    VerifiedRegion (fun p : (ℕ × ℕ × ℕ) × List ℕ => (p.2, fsPrefixMask p)) :=
  ((verified_moving_action (fun p : (ℕ × ℕ × ℕ) × List ℕ => (p.1.1, p)))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × ((ℕ × ℕ × ℕ) × List ℕ) =>
      (((z.2.1.2.2, z.2.1.2.1), (z.2.2, z.1)) : FSPrefState)))
    |>.thenDo fsPrefLoopReg
    |>.thenDo (verified_moving_action (fun fin : FSPrefState => fin.2))).congr (fun p => by
    have hpres : ∀ t (s : FSPrefState),
        (Countdown.run fsPrefFlag fsPrefStep t s).2.1 = s.2.1 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih => intro s; simp only [Countdown.run, fsPrefFlag, if_true]; exact ih (fsPrefStep s)
    unfold fsPrefixMask Countdown.output fsPrefRem; dsimp only
    exact Prod.ext (hpres _ _) rfl)

private theorem fsPrefixMaskReg_cost (p : (ℕ × ℕ × ℕ) × List ℕ) :
    fsPrefixMaskReg.plan.cost p ≤ 6 * p.1.1 + 3 * p.1.2.2 + 9 := by
  dsimp only [fsPrefixMaskReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have h : fsPrefLoopReg.plan.cost
      ((p.1.2.2, p.1.2.1), (p.2, List.replicate p.1.1 0)) ≤ 3 * p.1.2.2 + 1 :=
    countdown_charge_le_const_one fsPrefFlag fsPrefStep p.1.2.2
      ((p.1.2.2, p.1.2.1), (p.2, List.replicate p.1.1 0))
  omega

private theorem fsPrefixMaskKeepReg_cost (p : (ℕ × ℕ × ℕ) × List ℕ) :
    fsPrefixMaskKeepReg.plan.cost p ≤ 6 * p.1.1 + 3 * p.1.2.2 + 9 := by
  dsimp only [fsPrefixMaskKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have h : fsPrefLoopReg.plan.cost
      ((p.1.2.2, p.1.2.1), (p.2, List.replicate p.1.1 0)) ≤ 3 * p.1.2.2 + 1 :=
    countdown_charge_le_const_one fsPrefFlag fsPrefStep p.1.2.2
      ((p.1.2.2, p.1.2.1), (p.2, List.replicate p.1.1 0))
  omega

private theorem fsPrefixMask_spec (n start len : ℕ) (compQ : List ℕ)
    (hlt : ∀ k < len, compQ.getD (start + k) 0 < n) :
    (fsPrefixMask ((n, start, len), compQ)).length = n ∧
    ∀ v : Fin n, (fsPrefixMask ((n, start, len), compQ)).getD v.val 0 =
      if v ∈ compPrefixSet n compQ start len then 1 else 0 := by
  have hrun : ∀ t s0 (mask : List ℕ), mask.length = n →
      (∀ k < t, compQ.getD (s0 + k) 0 < n) →
      let out := (Countdown.run fsPrefFlag fsPrefStep t ((t, s0), (compQ, mask))).2.2
      out.length = n ∧
      ∀ v : Fin n, out.getD v.val 0 =
        if (∃ k < t, compQ.getD (s0 + k) 0 = v.val) then 1 else mask.getD v.val 0 := by
    intro t
    induction t with
    | zero =>
      intro s0 mask hlen _
      simp [Countdown.run, hlen]
    | succ t ih =>
      intro s0 mask hlen hlt'
      simp only [Countdown.run, fsPrefFlag, if_true]
      have hstep : fsPrefStep ((t + 1, s0), (compQ, mask)) =
          ((t, s0 + 1), (compQ, mask.set (compQ.getD s0 0) 1)) := by
        unfold fsPrefStep; simp
      rw [hstep]
      have hv0 : compQ.getD s0 0 < n := by simpa using hlt' 0 (Nat.zero_lt_succ t)
      have hsub : ∀ k < t, compQ.getD (s0 + 1 + k) 0 < n := fun k hk => by
        have := hlt' (k + 1) (by omega)
        rwa [Nat.add_assoc, Nat.add_comm 1 k]
      obtain ⟨hl', hg'⟩ := ih (s0 + 1) (mask.set (compQ.getD s0 0) 1) (by simp [hlen]) hsub
      refine ⟨hl', fun v => ?_⟩
      rw [hg' v]
      by_cases h1 : ∃ k < t, compQ.getD (s0 + 1 + k) 0 = v.val
      · rw [if_pos h1, if_pos]
        obtain ⟨k, hk, hEq⟩ := h1
        exact ⟨k + 1, by omega, by
          have hadd : s0 + (k + 1) = s0 + 1 + k := by omega
          rwa [hadd]⟩
      · rw [if_neg h1]
        by_cases h0 : compQ.getD s0 0 = v.val
        · rw [if_pos ⟨0, Nat.zero_lt_succ t, by simpa using h0⟩, h0]
          exact getD_set_self _ _ _ _ (by omega)
        · rw [if_neg, getD_set_ne _ _ _ _ _ h0]
          rintro ⟨k, hk, hEq⟩
          cases k with
          | zero => exact h0 (by simpa using hEq)
          | succ k => exact h1 ⟨k, by omega, by rwa [Nat.add_assoc, Nat.add_comm 1 k]⟩
  unfold fsPrefixMask Countdown.output fsPrefRem; dsimp only
  obtain ⟨hl, hg⟩ := hrun len start (List.replicate n 0) (by simp) hlt
  refine ⟨hl, fun v => ?_⟩
  rw [hg v]
  simp only [compPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hrep0 : (List.replicate n 0).getD v.val 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate]
  rw [hrep0]

/-- Helper: `truncBall` equivalence for `fsDistMask` on `msDijkstra (env, (1, SMask))`. -/
private theorem fsDistMask_truncBall_iff {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {SMask : List ℕ} {S : Finset (Fin d.n)}
    (hS : ∀ v : Fin d.n, SMask.getD v.val 0 = 1 ↔ v ∈ S)
    (mult rhs : ℕ) (hmult : 0 < mult) (hrhs_le : rhs ≤ mult * d.ellDen) (v : Fin d.n) :
    (fsDistMask ((d.n, mult, rhs), msDijkstra (env, (1, SMask)))).getD v.val 0 = 1 ↔
      v ∈ truncBall Γ d.ellReal (1 / 48) S ((rhs : ℝ) / (2 * (mult : ℝ) * (d.ellDen : ℝ))) := by
  classical
  have heD_pos : (0 : ℝ) < (d.ellDen : ℝ) := by exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen)
  have hm_pos : (0 : ℝ) < (mult : ℝ) := by exact_mod_cast hmult
  have ht0 : (0 : ℝ) ≤ (rhs : ℝ) / (2 * (mult : ℝ) * (d.ellDen : ℝ)) := by positivity
  have ht_le : (rhs : ℝ) / (2 * (mult : ℝ) * (d.ellDen : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hR : (rhs : ℝ) ≤ (mult : ℝ) * (d.ellDen : ℝ) := by exact_mod_cast hrhs_le
    nlinarith
  obtain ⟨_, _, hspec⟩ := msDijkstra_spec hd hbi henv 1 SMask
  have hsp := hspec v ((rhs : ℝ) / (2 * (mult : ℝ) * (d.ellDen : ℝ))) ht0 ht_le
  unfold dijkActiveGraph at hsp
  rw [if_neg (by decide : ¬ (1 = 0))] at hsp
  have hS_eq : Finset.univ.filter (fun s : Fin d.n => SMask.getD s.val 0 = 1) = S := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS s]
  rw [hS_eq] at hsp
  rw [fsDistMask_getD d.n mult rhs _ v.val v.isLt]
  have h1 : (if mult * (msDijkstra (env, (1, SMask))).getD v.val 0 ≤ rhs then 1 else 0) = 1 ↔
      mult * (msDijkstra (env, (1, SMask))).getD v.val 0 ≤ rhs := by
    by_cases hc : mult * (msDijkstra (env, (1, SMask))).getD v.val 0 ≤ rhs
    · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
    · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
  rw [h1]
  unfold truncBall
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hreal : mult * (msDijkstra (env, (1, SMask))).getD v.val 0 ≤ rhs ↔
      ((msDijkstra (env, (1, SMask))).getD v.val 0 : ℝ) / (2 * (d.ellDen : ℝ)) ≤
        (rhs : ℝ) / (2 * (mult : ℝ) * (d.ellDen : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    constructor
    · intro h
      have hR : ((mult * (msDijkstra (env, (1, SMask))).getD v.val 0 : ℕ) : ℝ) ≤ (rhs : ℝ) := by
        exact_mod_cast h
      push_cast at hR
      nlinarith
    · intro h
      have hR : ((mult * (msDijkstra (env, (1, SMask))).getD v.val 0 : ℕ) : ℝ) ≤ (rhs : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast hR
  rw [hreal]
  exact hsp

/-- Helper: `fsMaskMassFn` equals `∑ v ∈ A, d.piNum v` when `mask` indicates `A`. -/
private theorem fsMaskMass_finset_eq {d : FarSetsRoundData} {env : FSGraphEnv}
    (henv : FSGraphEnvSpec d env) (mask : List ℕ) (A : Finset (Fin d.n))
    (hA : ∀ v : Fin d.n, mask.getD v.val 0 = 1 ↔ v ∈ A) :
    fsMaskMassFn (d.n, mask, env.2.2.2.2.1) = ∑ v ∈ A, d.piNum v := by
  rw [fsMaskMassFn_eq, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun v : Fin d.n => mask.getD v.val 0 = 1) = A := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA v]
  rw [hfilt]
  exact Finset.sum_congr rfl fun v _ => henv.piNum_eq v

/-- Helper: `d.toMeasure.measure A` equals `(∑ v ∈ A, d.piNum v : ℝ) / (d.piTotal : ℝ)`. -/
private theorem fsMeasure_eq_div {d : FarSetsRoundData} (hd : d.Valid) (A : Finset (Fin d.n)) :
    (d.toMeasure hd).measure A = (∑ v ∈ A, (d.piNum v : ℝ)) / (d.piTotal : ℝ) := by
  unfold ProbMeasure.measure FarSetsRoundData.toMeasure
  simp only [Finset.sum_div]

/-! ### 4.2 Compiled `O((n + m) (log(n + m))^2)` Prefix Binary Search (`prefixBSearchRegion`) -/

/-- State for `prefixBSearch`:
`(((rem, lo, hi), (M', heavyStart)), (env, (compQ, WMask)))`. -/
private abbrev PBSearchState :=
  ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ))

private def pbSearchRem (s : PBSearchState) : ℕ := s.1.1.1

private def pbSearchFlag (s : PBSearchState) : ℕ :=
  if s.1.1.2.2 ≤ s.1.1.2.1 + 1 then 1 else 0

private def pbSearchStep (s : PBSearchState) : PBSearchState :=
  let rem := s.1.1.1; let lo := s.1.1.2.1; let hi := s.1.1.2.2
  let M' := s.1.2.1; let heavyStart := s.1.2.2
  let env := s.2.1; let compQ := s.2.2.1; let WMask := s.2.2.2
  let n := env.1.1; let ellDen := env.1.2.2.1; let piTot := env.1.2.2.2.1
  let piNum := env.2.2.2.2.1
  let mid := (lo + hi) / 2
  let prefMask := fsPrefixMask ((n, heavyStart, mid), compQ)
  let dist := msDijkstra (env, (1, prefMask))
  let ballMask := fsDistMask ((n, 6, ellDen), dist)
  let bwMask := fsMaskOp ((n, 0), (ballMask, WMask))
  let bmass := fsMaskMassFn (n, bwMask, piNum)
  let lo' := if piTot < 8 * M' * bmass then lo else mid
  let hi' := if piTot < 8 * M' * bmass then mid else hi
  (((rem - 1, lo', hi'), (M', heavyStart)), (env, (compQ, WMask)))

private noncomputable def pbSearchStepReg : VerifiedRegion pbSearchStep :=
  ((verified_moving_action (fun s : PBSearchState =>
      (((s.2.1.1.1, s.1.2.2, (s.1.1.2.1 + s.1.1.2.2) / 2), s.2.2.1),
       (s.1, (s.2.1, s.2.2.2)))))
    |>.thenDo (fsPrefixMaskKeepReg.first (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (FSGraphEnv × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (FSGraphEnv × List ℕ)) =>
        ((z.2.2.1, (1, z.1.2)), (z.2.1, (z.1.1, z.2.2.2)))))
    |>.thenDo (msDijkstraKeepReg.first (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (FSGraphEnv × List ℕ) × (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ)) =>
        (((z.1.1.1.1, 6, z.1.1.1.2.2.1), z.1.2), (z.2.1, (z.1.1, z.2.2)))))
    |>.thenDo (fsDistMaskReg.first PBSearchState)
    |>.thenDo (verified_moving_action (fun z : List ℕ × PBSearchState =>
      (((z.2.2.1.1.1, 0), (z.1, z.2.2.2.2)), (z.2.1, (z.2.2.1, z.2.2.2.1)))))
    |>.thenDo (fsMaskOpFillReg.first (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (FSGraphEnv × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
          (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (FSGraphEnv × List ℕ)) =>
        let env := z.2.2.1; let compQ := z.2.2.2; let WMask := z.1.1.2.2; let bwMask := z.1.2
        ((env.1.1, bwMask, env.2.2.2.2.1),
         (z.2.1, ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
           (compQ, WMask))))))
    |>.thenDo (fsMaskMassKeepReg.first
      (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) ×
        (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × (List ℕ × List ℕ)) ×
          (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) ×
            (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
              (List ℕ × List ℕ))) =>
        let bmass := z.1.1; let piNum := z.1.2.2
        let sc := z.2.1; let e := z.2.2.1; let cw := z.2.2.2
        let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
        let rem := sc.1.1; let lo := sc.1.2.1; let hi := sc.1.2.2
        let M' := sc.2.1; let piTot := e.1.2.2.2.1
        let mid := (lo + hi) / 2
        let lo' := if piTot < 8 * M' * bmass then lo else mid
        let hi' := if piTot < 8 * M' * bmass then mid else hi
        ((((rem - 1, lo', hi'), sc.2), (env, cw)) : PBSearchState)))).congr (fun _ => rfl)

private theorem pbSearchStepReg_cost (s : PBSearchState) :
    let n := s.2.1.1.1; let m := s.2.1.1.2.1
    pbSearchStepReg.plan.cost s ≤
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 15 * n + 3 * ((s.1.1.2.1 + s.1.1.2.2) / 2) + 90 := by
  dsimp only [pbSearchStepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := s.2.1.1.1; set m := s.2.1.1.2.1
  have h1 := fsPrefixMaskKeepReg_cost ((n, s.1.2.2, (s.1.1.2.1 + s.1.1.2.2) / 2), s.2.2.1)
  have h2 := msDijkstraKeepReg_cost (s.2.1, (1, fsPrefixMask ((n, s.1.2.2, (s.1.1.2.1 + s.1.1.2.2) / 2), s.2.2.1)))
  have h3 := fsDistMaskReg_cost ((n, 6, s.2.1.1.2.2.1),
    msDijkstra (s.2.1, (1, fsPrefixMask ((n, s.1.2.2, (s.1.1.2.1 + s.1.1.2.2) / 2), s.2.2.1))))
  have h4 : fsMaskOpFillReg.plan.cost ((n, 0),
    (fsDistMask ((n, 6, s.2.1.1.2.2.1),
      msDijkstra (s.2.1, (1, fsPrefixMask ((n, s.1.2.2, (s.1.1.2.1 + s.1.1.2.2) / 2), s.2.2.1)))),
     s.2.2.2)) = 3 * n + 4 := rfl
  have h5 := fsMaskMassKeepReg_cost (n,
    (List.range n).map (fsMaskOpWord ((n, 0),
      (fsDistMask ((n, 6, s.2.1.1.2.2.1),
        msDijkstra (s.2.1, (1, fsPrefixMask ((n, s.1.2.2, (s.1.1.2.1 + s.1.1.2.2) / 2), s.2.2.1)))),
       s.2.2.2))),
    s.2.1.2.2.2.2.1)
  dsimp only [n, m] at h1 h2 h3 h5 ⊢
  rw [h4]
  omega

private noncomputable def pbSearchProbe : CheckedProbe (Countdown.more pbSearchRem pbSearchFlag) :=
  compile_checked_probe(Countdown.more pbSearchRem pbSearchFlag)

private def pbSearchBound : IterationBound (Kernel.call pbSearchStep pbSearchStepReg.plan.cost) where
  cap := fsLinEnv
  inv m k s :=
    0 < m ∧ SizeOK m s.1.1.1 ∧ SizeOK m s.1.1.2.1 ∧ SizeOK m s.1.1.2.2 ∧
    SizeOK m s.1.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h111, h112⟩ := SizeOK.pair_iff.mp h11
    obtain ⟨h1121, h1122⟩ := SizeOK.pair_iff.mp h112
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h111; omega
    exact ⟨hm, h111, h1121, h1122, h12, h2⟩
  step := by
    intro m k s y j ⟨hm, hrem, hlo, hhi, h12, h2⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hr := SizeOK.nat_iff.mp hrem
    have hlov := SizeOK.nat_iff.mp hlo
    have hhiv := SizeOK.nat_iff.mp hhi
    unfold pbSearchStep; dsimp only
    have hmid : (s.1.1.2.1 + s.1.1.2.2) / 2 < m := by omega
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), ?_, ?_, h12, h2⟩
    · split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
    · split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
  fits := by
    intro m k s _ ⟨_, hrem, hlo, hhi, h12, h2⟩
    change SizeOK (5 * m + 4 * k) s
    have hw : m ≤ 5 * m + 4 * k := by omega
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hrem.widen hw, SizeOK.pair_iff.mpr ⟨hlo.widen hw, hhi.widen hw⟩⟩,
         h12.widen hw⟩,
       h2.widen hw⟩

private instance : Growth pbSearchRem := by unfold pbSearchRem; infer_instance

private noncomputable def pbSearchLoopReg :
    VerifiedRegion (Countdown.output pbSearchRem pbSearchFlag pbSearchStep) :=
  VerifiedRegion.countdown pbSearchRem pbSearchFlag pbSearchStep pbSearchStepReg pbSearchProbe
    (fun s _ => by unfold pbSearchRem pbSearchStep; rfl) pbSearchBound

/-- Input to `prefixBSearch`: `(env, ((M', heavyStart, heavyEnd), (compQ, WMask)))`. -/
private abbrev PBSearchIn := FSGraphEnv × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ))

/-- Output of `prefixBSearch`: `(hi, q)` where `Xnew = P_hi`, `q = compQ[heavyStart + hi - 1]`. -/
private def prefixBSearch (x : PBSearchIn) : ℕ × ℕ :=
  let env := x.1; let M' := x.2.1.1; let hStart := x.2.1.2.1; let hEnd := x.2.1.2.2
  let compQ := x.2.2.1; let WMask := x.2.2.2
  let rem0 := Nat.clog 2 (env.1.1 + 1) + 1
  let len0 := min env.1.1 (hEnd - hStart)
  let init : PBSearchState := (((rem0, 0, len0), (M', hStart)), (env, (compQ, WMask)))
  let fin := Countdown.output pbSearchRem pbSearchFlag pbSearchStep init
  let hi := fin.1.1.2.2
  (hi, compQ.getD (hStart + hi - 1) 0)

private noncomputable def prefixBSearchRegion : VerifiedRegion prefixBSearch :=
  ((verified_moving_action (fun x : PBSearchIn => (x.1.1.1 + 1, x)))
    |>.thenDo (ceilLogRegion.first PBSearchIn)
    |>.thenDo (verified_moving_action (fun z : ℕ × PBSearchIn =>
      let lg := z.1; let x := z.2
      let len0 := if x.1.1.1 ≤ x.2.1.2.2 - x.2.1.2.1 then x.1.1.1 else x.2.1.2.2 - x.2.1.2.1
      ((((lg + 1, 0, len0), (x.2.1.1, x.2.1.2.1)),
        (x.1, (x.2.2.1, x.2.2.2))) : PBSearchState)))
    |>.thenDo pbSearchLoopReg
    |>.thenDo (verified_moving_action (fun fin : PBSearchState =>
      (fin.1.1.2.2, fin.2.2.1.getD (fin.1.2.2 + fin.1.1.2.2 - 1) 0)))).congr (fun x => by
    dsimp only [prefixBSearch]
    have hmin : (if x.1.1.1 ≤ x.2.1.2.2 - x.2.1.2.1 then x.1.1.1 else x.2.1.2.2 - x.2.1.2.1) =
        min x.1.1.1 (x.2.1.2.2 - x.2.1.2.1) := rfl
    have hpres : ∀ t (s : PBSearchState),
        (Countdown.run pbSearchFlag pbSearchStep t s).1.2.2 = s.1.2.2 ∧
        (Countdown.run pbSearchFlag pbSearchStep t s).2.2.1 = s.2.2.1 := by
      intro t
      induction t with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ t ih =>
        intro s; simp only [Countdown.run]; split_ifs
        · exact ih (pbSearchStep s)
        · exact ⟨rfl, rfl⟩
    unfold Countdown.output pbSearchRem; dsimp only
    rw [hmin, (hpres _ _).1, (hpres _ _).2])

private theorem prefixBSearchRegion_cost (x : PBSearchIn) :
    let n := x.1.1.1; let m := x.1.1.2.1
    prefixBSearchRegion.plan.cost x ≤
      (Nat.clog 2 (n + 1) + 1) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 92) +
        2 * Nat.clog 2 (n + 1) + 12 := by
  dsimp only [prefixBSearchRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := x.1.1.1; set m := x.1.1.2.1
  have hcl : ceilLogRegion.plan.cost (n + 1) = 2 * (n + 1).log2 + 6 := rfl
  have hlg_le : (n + 1).log2 ≤ Nat.clog 2 (n + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 _
  set C := 7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 90
  let P : PBSearchState → Prop := fun s => s.2.1 = x.1 ∧ s.1.1.2.1 ≤ n ∧ s.1.1.2.2 ≤ n
  have hP_step : ∀ s, P s → pbSearchFlag s = 0 → P (pbSearchStep s) := by
    intro s ⟨he, hlo, hhi⟩ _
    refine ⟨he, ?_, ?_⟩ <;> (unfold pbSearchStep; dsimp only; split_ifs <;> omega)
  have hC : ∀ s, P s → pbSearchFlag s = 0 → pbSearchStepReg.plan.cost s ≤ C := by
    intro s ⟨he, hlo, hhi⟩ _
    have hc := pbSearchStepReg_cost s
    dsimp only at hc
    rw [he] at hc
    have hmid : (s.1.1.2.1 + s.1.1.2.2) / 2 ≤ n := by omega
    change pbSearchStepReg.plan.cost s ≤ 7 * (x.1.1.1 + x.1.1.2.1 + 1) * (Nat.clog 2 (x.1.1.1 + x.1.1.2.1 + 2) + 8) + 18 * x.1.1.1 + 90
    omega
  set len0 := if n ≤ x.2.1.2.2 - x.2.1.2.1 then n else x.2.1.2.2 - x.2.1.2.1
  have hlen0 : len0 ≤ n := by dsimp only [len0]; split_ifs <;> omega
  set init : PBSearchState :=
    (((Nat.clog 2 (n + 1) + 1, 0, len0), (x.2.1.1, x.2.1.2.1)),
     (x.1, (x.2.2.1, x.2.2.2)))
  have hloop := fsCountdown_charge_le_inv P pbSearchFlag pbSearchStep pbSearchStepReg.plan.cost C
    hP_step hC (Nat.clog 2 (n + 1) + 1) init ⟨rfl, Nat.zero_le _, hlen0⟩
  change (((1 + ceilLogRegion.plan.cost (n + 1)) + 1) +
    Countdown.charge pbSearchFlag pbSearchStep pbSearchStepReg.plan.cost
      (Nat.clog 2 (n + 1) + 1) init) + 1 ≤ _
  rw [hcl]
  have hC2 : C + 2 = 7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 92 := rfl
  rw [hC2] at hloop
  omega

/-- Exact specification of `prefixBSearch`. -/
private theorem prefixBSearch_spec {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    (M' hStart hEnd : ℕ) (compQ WMask : List ℕ) (W : Finset (Fin d.n))
    (hW : ∀ v : Fin d.n, WMask.getD v.val 0 = 1 ↔ v ∈ W)
    (hStart_lt : hStart < hEnd) (hEnd_le : hEnd ≤ d.n)
    (hq_lt : ∀ k, hStart ≤ k → k < hEnd → compQ.getD k 0 < d.n)
    (hq_inj : ∀ k₁, hStart ≤ k₁ → k₁ < hEnd → ∀ k₂, hStart ≤ k₂ → k₂ < hEnd →
      compQ.getD k₁ 0 = compQ.getD k₂ 0 → k₁ = k₂)
    (hheavy : d.piTotal < 8 * M' *
      ∑ v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart (hEnd - hStart)) (1 / 12) ∩ W,
        d.piNum v) :
    let out := prefixBSearch (env, ((M', hStart, hEnd), (compQ, WMask)))
    let hi := out.1; let q := out.2
    1 ≤ hi ∧ hi ≤ hEnd - hStart ∧ q = compQ.getD (hStart + hi - 1) 0 ∧ q < d.n ∧
    d.piTotal < 8 * M' *
      ∑ v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart hi) (1 / 12) ∩ W,
        d.piNum v ∧
    (2 ≤ hi → 8 * M' *
      ∑ v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart (hi - 1)) (1 / 12) ∩ W,
        d.piNum v ≤ d.piTotal) := by
  classical
  have h12 : (d.ellDen : ℝ) / (2 * (6 : ℝ) * (d.ellDen : ℝ)) = 1 / 12 := by
    have heD_ne : (d.ellDen : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen))
    field_simp [heD_ne]; ring
  let Inv : ℕ → PBSearchState → Prop := fun rem s =>
    s.1.1.1 = rem ∧ s.1.2 = (M', hStart) ∧ s.2 = (env, (compQ, WMask)) ∧
    s.1.1.2.1 < s.1.1.2.2 ∧ s.1.1.2.2 ≤ hEnd - hStart ∧
    s.1.1.2.2 - s.1.1.2.1 ≤ 2 ^ rem ∧
    (s.1.1.2.1 = 0 ∨ 8 * M' *
      ∑ v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart s.1.1.2.1) (1 / 12) ∩ W,
        d.piNum v ≤ d.piTotal) ∧
    d.piTotal < 8 * M' *
      ∑ v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart s.1.1.2.2) (1 / 12) ∩ W,
        d.piNum v
  have hstep : ∀ k s, Inv (k + 1) s → pbSearchFlag s = 0 → Inv k (pbSearchStep s) := by
    intro k s ⟨hrem, h12s, h2s, hlo_lt, hhi_le, hgap, hlo_inv, hhi_inv⟩ hfl
    rcases s with ⟨⟨⟨rem, lo, hi⟩, p12⟩, p2⟩
    dsimp only at hrem h12s h2s hlo_lt hhi_le hgap hlo_inv hhi_inv hfl
    subst hrem h12s h2s
    have hlo1_lt : lo + 1 < hi := by
      unfold pbSearchFlag at hfl; dsimp only at hfl
      by_contra hle; rw [if_pos (by omega)] at hfl; omega
    set mid := (lo + hi) / 2
    have hmid_gt : lo < mid := by omega
    have hmid_lt : mid < hi := by omega
    have hmid_le : mid ≤ hEnd - hStart := by omega
    unfold pbSearchStep; dsimp only
    rw [henv.n_eq, henv.ellDen_eq, henv.piTotal_eq]
    -- Show `bmass = ∑ v ∈ truncBall Γ d.ellReal (1/48) (compPrefixSet ... mid) (1/12) ∩ W, d.piNum v`
    have hpref_spec : ∀ v : Fin d.n,
        (fsPrefixMask ((d.n, hStart, mid), compQ)).getD v.val 0 = 1 ↔
          v ∈ compPrefixSet d.n compQ hStart mid := by
      intro v
      have hspec := (fsPrefixMask_spec d.n hStart mid compQ (fun j hj => hq_lt (hStart + j) (by omega) (by omega))).2 v
      rw [hspec]; split_ifs with h <;> simp [h]
    have hball_spec : ∀ v : Fin d.n,
        (fsDistMask ((d.n, 6, d.ellDen),
          msDijkstra (env, (1, fsPrefixMask ((d.n, hStart, mid), compQ))))).getD v.val 0 = 1 ↔
          v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart mid) (1 / 12) := by
      intro v
      have h := fsDistMask_truncBall_iff hd hbi henv hpref_spec 6 d.ellDen (by omega) (by omega) v
      have hcast : ((6 : ℕ) : ℝ) = 6 := by norm_num
      rw [hcast, h12] at h
      exact h
    have hbw_spec : ∀ v : Fin d.n,
        (fsMaskOp ((d.n, 0),
          (fsDistMask ((d.n, 6, d.ellDen),
            msDijkstra (env, (1, fsPrefixMask ((d.n, hStart, mid), compQ)))), WMask))).getD v.val 0 = 1 ↔
          v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart mid) (1 / 12) ∩ W := by
      intro v
      rw [fsMaskOp_getD_inter d.n _ _ v.val v.isLt, Finset.mem_inter, ← hball_spec v, ← hW v]
      by_cases hc :
          (fsDistMask ((d.n, 6, d.ellDen),
            msDijkstra (env, (1, fsPrefixMask ((d.n, hStart, mid), compQ))))).getD v.val 0 = 1 ∧
          WMask.getD v.val 0 = 1
      · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
      · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
    have hbmass_eq :
        fsMaskMassFn (d.n,
          fsMaskOp ((d.n, 0),
            (fsDistMask ((d.n, 6, d.ellDen),
              msDijkstra (env, (1, fsPrefixMask ((d.n, hStart, mid), compQ)))), WMask)),
          env.2.2.2.2.1) =
        ∑ v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart mid) (1 / 12) ∩ W,
          d.piNum v :=
      fsMaskMass_finset_eq henv _ _ hbw_spec
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    by_cases hheav : d.piTotal < 8 * M' *
        fsMaskMassFn (d.n,
          fsMaskOp ((d.n, 0),
            (fsDistMask ((d.n, 6, d.ellDen),
              msDijkstra (env, (1, fsPrefixMask ((d.n, hStart, mid), compQ)))), WMask)),
          env.2.2.2.2.1)
    · rw [if_pos hheav, if_pos hheav]
      dsimp only [Inv]
      refine ⟨by omega, rfl, rfl, hmid_gt, hmid_le, by omega, hlo_inv, by rwa [← hbmass_eq]⟩
    · rw [if_neg hheav, if_neg hheav]
      dsimp only [Inv]
      refine ⟨by omega, rfl, rfl, hmid_lt, hhi_le, by omega,
        Or.inr (by rw [← hbmass_eq]; omega), hhi_inv⟩
  have hrun : ∀ k s, Inv k s →
      let fin := Countdown.run pbSearchFlag pbSearchStep k s
      pbSearchFlag fin = 1 ∧ Inv fin.1.1.1 fin := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simp only [Countdown.run]
      have hgap := hs.2.2.2.2.2.1
      rw [pow_zero] at hgap
      have hfl : pbSearchFlag s = 1 := by unfold pbSearchFlag; rw [if_pos (by omega)]
      exact ⟨hfl, hs.1 ▸ hs⟩
    | succ k ih =>
      intro s hs
      simp only [Countdown.run]
      by_cases hfl : pbSearchFlag s = 0
      · rw [if_pos hfl]
        exact ih (pbSearchStep s) (hstep k s hs hfl)
      · rw [if_neg hfl]
        have hf1 : pbSearchFlag s = 1 := by
          unfold pbSearchFlag at hfl ⊢; split_ifs at hfl ⊢ <;> omega
        exact ⟨hf1, hs.1 ▸ hs⟩
  set rem0 := Nat.clog 2 (d.n + 1) + 1
  set init : PBSearchState := (((rem0, 0, hEnd - hStart), (M', hStart)), (env, (compQ, WMask)))
  have hpow0 : hEnd - hStart ≤ 2 ^ rem0 := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (d.n + 1)
    have h2 : 2 ^ Nat.clog 2 (d.n + 1) ≤ 2 ^ rem0 :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    omega
  have hinit : Inv rem0 init := by
    dsimp only [Inv, init]
    exact ⟨rfl, rfl, rfl, by omega, le_rfl, by omega, Or.inl rfl, hheavy⟩
  obtain ⟨hfl1, hfin⟩ := hrun rem0 init hinit
  have hfin_eq : prefixBSearch (env, ((M', hStart, hEnd), (compQ, WMask))) =
      let fin := Countdown.run pbSearchFlag pbSearchStep rem0 init
      (fin.1.1.2.2, compQ.getD (hStart + fin.1.1.2.2 - 1) 0) := by
    unfold prefixBSearch Countdown.output pbSearchRem; dsimp only
    rw [henv.n_eq, Nat.min_eq_right (by omega : hEnd - hStart ≤ d.n)]
  rw [hfin_eq]
  set fin := Countdown.run pbSearchFlag pbSearchStep rem0 init
  dsimp only
  obtain ⟨_, _, _, hlo_lt, hhi_le, _, hlo_inv, hhi_inv⟩ := hfin
  have hhi_eq : fin.1.1.2.2 = fin.1.1.2.1 + 1 := by
    unfold pbSearchFlag at hfl1
    by_cases hc : fin.1.1.2.2 ≤ fin.1.1.2.1 + 1
    · omega
    · rw [if_neg hc] at hfl1; omega
  refine ⟨by omega, hhi_le, rfl, hq_lt (hStart + fin.1.1.2.2 - 1) (by omega) (by omega), hhi_inv, ?_⟩
  intro hge2
  rcases hlo_inv with hlo0 | hlo_le
  · omega
  · have hsub : fin.1.1.2.2 - 1 = fin.1.1.2.1 := by omega
    rwa [hsub]

/-! ### 4.3 Linear Clone, `prefixBSearchKeep`, `peelSeed`, and `peelPair` -/

/-- `O(n)` linear mask cloner: `(n, mask) ↦ (mask, copy)` where `copy[v] = mask.getD v 0` for `v < n`. -/
private def fsCloneWord (p : ℕ × List ℕ) (v : ℕ) : ℕ := p.2.getD v 0
private def fsCloneWork (p : ℕ × List ℕ) : ℕ := 3 * p.1 + 4
private instance : Growth fsCloneWork := by unfold fsCloneWork; infer_instance
private noncomputable def fsCloneFillReg :
    VerifiedRegion (fun p : ℕ × List ℕ => (p, (List.range p.1).map (fsCloneWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : ℕ × List ℕ => p.1) fsCloneWord,
    fsCloneWork, fill_cost (fun p : ℕ × List ℕ => p.1) fsCloneWord)

private def fsCloneMask (p : ℕ × List ℕ) : List ℕ :=
  (List.range p.1).map (fsCloneWord p)

private noncomputable def fsCloneMaskKeepReg :
    VerifiedRegion (fun p : ℕ × List ℕ => (p.2, fsCloneMask p)) :=
  (fsCloneFillReg.thenDo (verified_moving_action
    (fun z : (ℕ × List ℕ) × List ℕ => (z.1.2, z.2)))).congr (fun _ => rfl)

private theorem fsCloneMaskKeepReg_cost (p : ℕ × List ℕ) :
    fsCloneMaskKeepReg.plan.cost p ≤ 3 * p.1 + 5 := by
  dsimp only [fsCloneMaskKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change fsCloneWork p + 1 ≤ 3 * p.1 + 5
  unfold fsCloneWork; omega

private theorem fsCloneMask_getD (n : ℕ) (mask : List ℕ) (v : ℕ) (hv : v < n) :
    (fsCloneMask (n, mask)).getD v 0 = mask.getD v 0 := by
  unfold fsCloneMask
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  rfl

private theorem fsCloneMask_len (n : ℕ) (mask : List ℕ) : (fsCloneMask (n, mask)).length = n := by
  simp [fsCloneMask]

/-- Linear pass-through wrapper for `prefixBSearch` returning `((env, compQ, WMask), (hi, q))`. -/
private noncomputable def prefixBSearchKeepReg :
    VerifiedRegion (fun x : PBSearchIn => ((x.1, x.2.2.1, x.2.2.2), prefixBSearch x)) :=
  ((verified_moving_action (fun x : PBSearchIn => (x.1.1.1 + 1, x)))
    |>.thenDo (ceilLogRegion.first PBSearchIn)
    |>.thenDo (verified_moving_action (fun z : ℕ × PBSearchIn =>
      let lg := z.1; let x := z.2
      let len0 := if x.1.1.1 ≤ x.2.1.2.2 - x.2.1.2.1 then x.1.1.1 else x.2.1.2.2 - x.2.1.2.1
      ((((lg + 1, 0, len0), (x.2.1.1, x.2.1.2.1)),
        (x.1, (x.2.2.1, x.2.2.2))) : PBSearchState)))
    |>.thenDo pbSearchLoopReg
    |>.thenDo (verified_moving_action (fun fin : PBSearchState =>
      ((fin.2.1, fin.2.2.1, fin.2.2.2),
       (fin.1.1.2.2, fin.2.2.1.getD (fin.1.2.2 + fin.1.1.2.2 - 1) 0))))).congr (fun x => by
    have hmin : (if x.1.1.1 ≤ x.2.1.2.2 - x.2.1.2.1 then x.1.1.1 else x.2.1.2.2 - x.2.1.2.1) =
        min x.1.1.1 (x.2.1.2.2 - x.2.1.2.1) := rfl
    have hpres : ∀ t (s : PBSearchState),
        (Countdown.run pbSearchFlag pbSearchStep t s).1.2 = s.1.2 ∧
        (Countdown.run pbSearchFlag pbSearchStep t s).2 = s.2 := by
      intro t; induction t with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ t ih =>
        intro s; simp only [Countdown.run]; split_ifs
        · exact ih (pbSearchStep s)
        · exact ⟨rfl, rfl⟩
    unfold prefixBSearch Countdown.output pbSearchRem; dsimp only
    rw [hmin]
    set init0 : PBSearchState :=
      (((Nat.clog 2 (x.1.1.1 + 1) + 1, 0, min x.1.1.1 (x.2.1.2.2 - x.2.1.2.1)), (x.2.1.1, x.2.1.2.1)),
       (x.1, (x.2.2.1, x.2.2.2)))
    obtain ⟨h1, h2⟩ := hpres (Nat.clog 2 (x.1.1.1 + 1) + 1) init0
    have h21 : (Countdown.run pbSearchFlag pbSearchStep (Nat.clog 2 (x.1.1.1 + 1) + 1) init0).2.1 = x.1 :=
      congrArg Prod.fst h2
    have h221 : (Countdown.run pbSearchFlag pbSearchStep (Nat.clog 2 (x.1.1.1 + 1) + 1) init0).2.2.1 = x.2.2.1 :=
      congrArg (fun p => p.2.1) h2
    have h222 : (Countdown.run pbSearchFlag pbSearchStep (Nat.clog 2 (x.1.1.1 + 1) + 1) init0).2.2.2 = x.2.2.2 :=
      congrArg (fun p => p.2.2) h2
    have h12 : (Countdown.run pbSearchFlag pbSearchStep (Nat.clog 2 (x.1.1.1 + 1) + 1) init0).1.2.2 = x.2.1.2.1 :=
      congrArg Prod.snd h1
    rw [h21, h221, h222, h12])

private theorem prefixBSearchKeepReg_cost (x : PBSearchIn) :
    let n := x.1.1.1; let m := x.1.1.2.1
    prefixBSearchKeepReg.plan.cost x ≤
      (Nat.clog 2 (n + 1) + 1) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 92) +
        2 * Nat.clog 2 (n + 1) + 12 := by
  exact prefixBSearchRegion_cost x

/-- Bucket accumulation countdown for `peelSeed`:
State `((rem, v, J, ellDen), (distS, WMask, piNum, bkt))`. -/
private abbrev PeelBktState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
private def peelBktRem (s : PeelBktState) : ℕ := s.1.1
private def peelBktFlag (_ : PeelBktState) : ℕ := 0
private def peelBktStep (s : PeelBktState) : PeelBktState :=
  let rem := s.1.1; let v := s.1.2.1; let J := s.1.2.2.1; let ellDen := s.1.2.2.2
  let distS := s.2.1; let WMask := s.2.2.1; let piNum := s.2.2.2.1; let bkt := s.2.2.2.2
  if WMask.getD v 0 = 1 then
    let k := (48 * J * distS.getD v 0 + ellDen - 1) / ellDen
    let bkt' := if k ≤ J then bkt.set k (bkt.getD k 0 + piNum.getD v 0) else bkt
    ((rem - 1, v + 1, J, ellDen), (distS, WMask, piNum, bkt'))
  else
    ((rem - 1, v + 1, J, ellDen), (distS, WMask, piNum, bkt))

private noncomputable def peelBktStepReg : VerifiedRegion peelBktStep := verified_action(peelBktStep)
private noncomputable def peelBktProbe : CheckedProbe (Countdown.more peelBktRem peelBktFlag) :=
  compile_checked_probe(Countdown.more peelBktRem peelBktFlag)
private def peelBktBound : IterationBound (Kernel.call peelBktStep peelBktStepReg.plan.cost) where
  cap := fsBilinEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
    SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
    SizeOK (m * (k + 1) + m) s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    have hm2 : m * (0 + 1) + m = m + m := by ring
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221, h1222,
      h21, h221, h2221, h2222.widen (by omega)⟩
  step := by
    intro m k s y j ⟨hm, hrem, hv, hJ, heD, hdist, hW, hpi, hbkt⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hr := SizeOK.nat_iff.mp hrem; have hvv := SizeOK.nat_iff.mp hv
    have hmk_step : m * (k + 1 + 1) + m = m * (k + 1) + m + m := by ring
    have hmk_le : m * (k + 1) + m ≤ m * (k + 1 + 1) + m := by omega
    unfold peelBktStep; dsimp only
    by_cases hw : s.2.2.1.getD s.1.2.1 0 = 1
    · rw [if_pos hw]; dsimp only
      set kk := (48 * s.1.2.2.1 * s.2.1.getD s.1.2.1 0 + s.1.2.2.2 - 1) / s.1.2.2.2
      have hbkt' : SizeOK (m * (k + 1 + 1) + m)
          (if kk ≤ s.1.2.2.1 then s.2.2.2.2.set kk (s.2.2.2.2.getD kk 0 + s.2.2.2.1.getD s.1.2.1 0)
           else s.2.2.2.2) := by
        split_ifs
        · have hb : s.2.2.2.2.getD kk 0 < m * (k + 1) + m :=
            sizeOK_getD_lt hbkt (by omega) kk
          have hp : s.2.2.2.1.getD s.1.2.1 0 < m := sizeOK_getD_lt hpi hm s.1.2.1
          exact SizeOK.rowSet (hbkt.widen hmk_le) (SizeOK.nat_iff.mpr (by omega))
        · exact hbkt.widen hmk_le
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hJ, heD,
        hdist, hW, hpi, hbkt'⟩
    · rw [if_neg hw]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hJ, heD,
        hdist, hW, hpi, hbkt.widen hmk_le⟩
  fits := by
    intro m k s _ ⟨hm, hrem, hv, hJ, heD, hdist, hW, hpi, hbkt⟩
    change SizeOK (5 * m * (k + 1) + 4 * k) s
    have hmk_ge : m * (k + 1) ≥ m := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
    have h1 : m + k ≤ 5 * m * (k + 1) + 4 * k := by
      have : m ≤ 5 * m * (k + 1) := by
        calc m ≤ m * (k + 1) := hmk_ge
          _ ≤ 5 * (m * (k + 1)) := by omega
          _ = 5 * m * (k + 1) := by ring
      omega
    have h3 : m * (k + 1) + m ≤ 5 * m * (k + 1) + 4 * k := by
      have : 2 * (m * (k + 1)) ≤ 5 * m * (k + 1) := by
        calc 2 * (m * (k + 1)) ≤ 5 * (m * (k + 1)) := by omega
          _ = 5 * m * (k + 1) := by ring
      omega
    have h4 : m ≤ 5 * m * (k + 1) + 4 * k := by omega
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen h1, SizeOK.pair_iff.mpr ⟨hv.widen h1,
        SizeOK.pair_iff.mpr ⟨hJ.widen h4, heD.widen h4⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hdist.widen h4, SizeOK.pair_iff.mpr ⟨hW.widen h4,
        SizeOK.pair_iff.mpr ⟨hpi.widen h4, hbkt.widen h3⟩⟩⟩⟩

private instance : Growth peelBktRem := by unfold peelBktRem; infer_instance
private noncomputable def peelBktLoopReg :
    VerifiedRegion (Countdown.output peelBktRem peelBktFlag peelBktStep) :=
  VerifiedRegion.countdown peelBktRem peelBktFlag peelBktStep peelBktStepReg peelBktProbe
    (fun s _ => by unfold peelBktRem peelBktStep; dsimp only; split_ifs <;> rfl) peelBktBound

/-- Annulus doubling scan countdown for `peelSeed`:
State `((rem, j, pref, found, jStar), bkt)`. -/
private abbrev PeelScanState := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ
private def peelScanRem (s : PeelScanState) : ℕ := s.1.1
private def peelScanFlag (_ : PeelScanState) : ℕ := 0
private def peelScanStep (s : PeelScanState) : PeelScanState :=
  let rem := s.1.1; let j := s.1.2.1; let pref := s.1.2.2.1
  let found := s.1.2.2.2.1; let jStar := s.1.2.2.2.2; let bkt := s.2
  let next := pref + bkt.getD (j + 1) 0
  if found = 0 ∧ next ≤ 2 * pref then
    ((rem - 1, j + 1, next, 1, j), bkt)
  else
    ((rem - 1, j + 1, next, found, jStar), bkt)

private noncomputable def peelScanStepReg : VerifiedRegion peelScanStep := verified_action(peelScanStep)
private noncomputable def peelScanProbe : CheckedProbe (Countdown.more peelScanRem peelScanFlag) :=
  compile_checked_probe(Countdown.more peelScanRem peelScanFlag)
private def peelScanBound : IterationBound (Kernel.call peelScanStep peelScanStepReg.plan.cost) where
  cap := fsBilinEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
    SizeOK (m * (k + 1) + m) s.1.2.2.1 ∧ SizeOK (m + 2) s.1.2.2.2.1 ∧
    SizeOK (m + k) s.1.2.2.2.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    have hm2 : m * (0 + 1) + m = m + m := by ring
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221.widen (by omega), h12222.widen (by omega), h2⟩
  step := by
    intro m k s y j ⟨hm, hrem, hj, hpref, hf, hjs, hbkt⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hr := SizeOK.nat_iff.mp hrem; have hjv := SizeOK.nat_iff.mp hj
    have hpv := SizeOK.nat_iff.mp hpref; have hjsv := SizeOK.nat_iff.mp hjs
    have hb : s.2.getD (s.1.2.1 + 1) 0 < m := sizeOK_getD_lt hbkt hm (s.1.2.1 + 1)
    have hmk_step : m * (k + 1 + 1) + m = m * (k + 1) + m + m := by ring
    unfold peelScanStep; dsimp only
    split_ifs
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hbkt⟩
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hf, hjs.widen (by omega), hbkt⟩
  fits := by
    intro m k s _ ⟨hm, hrem, hj, hpref, hf, hjs, hbkt⟩
    change SizeOK (5 * m * (k + 1) + 4 * k) s
    have hmk_ge : m * (k + 1) ≥ m := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
    have h1 : m + k ≤ 5 * m * (k + 1) + 4 * k := by
      have : m ≤ 5 * m * (k + 1) := by
        calc m ≤ m * (k + 1) := hmk_ge
          _ ≤ 5 * (m * (k + 1)) := by omega
          _ = 5 * m * (k + 1) := by ring
      omega
    have h2 : m + 2 ≤ 5 * m * (k + 1) + 4 * k := by
      have : 5 * m * (k + 1) ≥ 5 * m := by
        calc 5 * m = 5 * m * 1 := (Nat.mul_one _).symm
          _ ≤ 5 * m * (k + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le k))
      omega
    have h3 : m * (k + 1) + m ≤ 5 * m * (k + 1) + 4 * k := by
      have : 2 * (m * (k + 1)) ≤ 5 * m * (k + 1) := by
        calc 2 * (m * (k + 1)) ≤ 5 * (m * (k + 1)) := by omega
          _ = 5 * m * (k + 1) := by ring
      omega
    have h4 : m ≤ 5 * m * (k + 1) + 4 * k := by omega
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen h1, SizeOK.pair_iff.mpr ⟨hj.widen h1,
        SizeOK.pair_iff.mpr ⟨hpref.widen h3, SizeOK.pair_iff.mpr ⟨hf.widen h2, hjs.widen h1⟩⟩⟩⟩,
       hbkt.widen h4⟩

private instance : Growth peelScanRem := by unfold peelScanRem; infer_instance
private noncomputable def peelScanLoopReg :
    VerifiedRegion (Countdown.output peelScanRem peelScanFlag peelScanStep) :=
  VerifiedRegion.countdown peelScanRem peelScanFlag peelScanStep peelScanStepReg peelScanProbe
    (fun s _ => by unfold peelScanRem peelScanStep; dsimp only; split_ifs <;> rfl) peelScanBound

/-- Pointwise `A'` and `W'` updates for `peelSeed`. -/
private def peelAWord (p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) (v : ℕ) : ℕ :=
  -- `((n, mult, rhs), (AMask, WMask, distS))`
  if p.2.1.getD v 0 = 1 ∨ (p.2.2.1.getD v 0 = 1 ∧ p.1.2.1 * p.2.2.2.getD v 0 ≤ p.1.2.2) then 1 else 0
private def peelAWork (p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) : ℕ := 3 * p.1.1 + 4
private instance : Growth peelAWork := by unfold peelAWork; infer_instance
private noncomputable def peelAFillReg :
    VerifiedRegion (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) =>
      (p, (List.range p.1.1).map (peelAWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) => p.1.1) peelAWord,
    peelAWork, fill_cost (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) => p.1.1) peelAWord)

private def peelWWord (p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) (v : ℕ) : ℕ :=
  -- `((n, mult, rhs), (WMask, distS))`
  if p.2.1.getD v 0 = 1 ∧ ¬ (p.1.2.1 * p.2.2.getD v 0 ≤ p.1.2.2) then 1 else 0
private def peelWWork (p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) : ℕ := 3 * p.1.1 + 4
private instance : Growth peelWWork := by unfold peelWWork; infer_instance
private noncomputable def peelWFillReg :
    VerifiedRegion (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) =>
      (p, (List.range p.1.1).map (peelWWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) => p.1.1) peelWWord,
    peelWWork, fill_cost (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) => p.1.1) peelWWord)

/-- Input to `peelSeed`: `(env, (J, (SMask, AMask, WMask)))`. -/
private abbrev PeelSeedIn := FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ))

/-- `peelSeed` performs exact integer annulus doubling on seed `S ⊆ W` and returns `(env, (A', W'))`. -/
private def peelSeed (x : PeelSeedIn) : FSGraphEnv × (List ℕ × List ℕ) :=
  let env := x.1; let J := x.2.1
  let SMask := x.2.2.1; let AMask := x.2.2.2.1; let WMask := x.2.2.2.2
  let n := env.1.1; let ellDen := env.1.2.2.1; let piNum := env.2.2.2.2.1
  let distS := msDijkstra (env, (1, SMask))
  let bktFin := (Countdown.output peelBktRem peelBktFlag peelBktStep
    ((n, 0, J, ellDen), (distS, WMask, piNum, List.replicate (J + 1) 0))).2.2.2.2
  let jStar := (Countdown.output peelScanRem peelScanFlag peelScanStep
    ((J, 0, bktFin.getD 0 0, 0, 0), bktFin)).1.2.2.2.2
  let A' := (List.range n).map (peelAWord ((n, 48 * J, jStar * ellDen), (AMask, WMask, distS)))
  let W' := (List.range n).map (peelWWord ((n, 48 * J, (jStar + 1) * ellDen), (WMask, distS)))
  (env, (A', W'))

private noncomputable def peelSeedKeepReg : VerifiedRegion peelSeed :=
  ((verified_moving_action (fun x : PeelSeedIn =>
      ((x.1, (1, x.2.2.1)), (x.2.1, (x.2.2.2.1, x.2.2.2.2)))))
    |>.thenDo (msDijkstraKeepReg.first (ℕ × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (FSGraphEnv × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        (z.2.1 + 1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first ((FSGraphEnv × List ℕ) × (ℕ × (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((FSGraphEnv × List ℕ) × (ℕ × (List ℕ × List ℕ))) =>
        let bkt0 := z.1; let env := z.2.1.1; let distS := z.2.1.2
        let J := z.2.2.1; let AMask := z.2.2.2.1; let WMask := z.2.2.2.2
        let n := env.1.1; let ellDen := env.1.2.2.1
        ((((n, 0, J, ellDen), (distS, WMask, env.2.2.2.2.1, bkt0)) : PeelBktState),
         ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
          AMask))))
    |>.thenDo (peelBktLoopReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : PeelBktState ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) × List ℕ) =>
        let fin := z.1; let e := z.2.1; let AMask := z.2.2
        let J := fin.1.2.2.1; let distS := fin.2.1; let WMask := fin.2.2.1
        let piNum := fin.2.2.2.1; let bkt := fin.2.2.2.2
        let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
        ((((J, 0, bkt.getD 0 0, 0, 0), bkt) : PeelScanState),
         (env, (J, (AMask, WMask, distS))))))
    |>.thenDo (peelScanLoopReg.first (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : PeelScanState × (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ))) =>
        let jStar := z.1.1.2.2.2.2; let env := z.2.1; let J := z.2.2.1
        let AMask := z.2.2.2.1; let WMask := z.2.2.2.2.1; let distS := z.2.2.2.2.2
        let n := env.1.1; let ellDen := env.1.2.2.1
        (((n, 48 * J, jStar * ellDen), (AMask, WMask, distS)), (env, (J, jStar)))))
    |>.thenDo (peelAFillReg.first (FSGraphEnv × (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × List ℕ) × (FSGraphEnv × (ℕ × ℕ)) =>
        let WMask := z.1.1.2.2.1; let distS := z.1.1.2.2.2; let A' := z.1.2
        let env := z.2.1; let J := z.2.2.1; let jStar := z.2.2.2
        let n := env.1.1; let ellDen := env.1.2.2.1
        (((n, 48 * J, (jStar + 1) * ellDen), (WMask, distS)), (env, A'))))
    |>.thenDo (peelWFillReg.first (FSGraphEnv × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) × (FSGraphEnv × List ℕ) =>
        (z.2.1, (z.2.2, z.1.2))))).congr (fun x => by
    have hstep_pres : ∀ s : PeelBktState,
        (peelBktStep s).1.2.2.1 = s.1.2.2.1 ∧ (peelBktStep s).2.1 = s.2.1 ∧
        (peelBktStep s).2.2.1 = s.2.2.1 ∧ (peelBktStep s).2.2.2.1 = s.2.2.2.1 := fun s => by
      unfold peelBktStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hpres : ∀ t (s : PeelBktState),
        (Countdown.run peelBktFlag peelBktStep t s).1.2.2.1 = s.1.2.2.1 ∧
        (Countdown.run peelBktFlag peelBktStep t s).2.1 = s.2.1 ∧
        (Countdown.run peelBktFlag peelBktStep t s).2.2.1 = s.2.2.1 ∧
        (Countdown.run peelBktFlag peelBktStep t s).2.2.2.1 = s.2.2.2.1 := by
      intro t; induction t with
      | zero => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
      | succ t ih =>
        intro s; simp only [Countdown.run, peelBktFlag, if_true]
        obtain ⟨a1, a2, a3, a4⟩ := ih (peelBktStep s)
        obtain ⟨b1, b2, b3, b4⟩ := hstep_pres s
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
    unfold peelSeed Countdown.output peelBktRem peelScanRem; dsimp only
    obtain ⟨h1, h2, h3, h4⟩ := hpres x.1.1.1
      ((x.1.1.1, 0, x.2.1, x.1.1.2.2.1),
       (msDijkstra (x.1, (1, x.2.2.1)), x.2.2.2.2, x.1.2.2.2.2.1, List.replicate (x.2.1 + 1) 0))
    rw [h1, h2, h3, h4])

private theorem peelSeedKeepReg_cost (x : PeelSeedIn) :
    let n := x.1.1.1; let m := x.1.1.2.1; let J := x.2.1
    peelSeedKeepReg.plan.cost x ≤
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 9 * n + 9 * J + 95 := by
  dsimp only [peelSeedKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  set n := x.1.1.1; set m := x.1.1.2.1; set J := x.2.1
  have h1 := msDijkstraKeepReg_cost (x.1, (1, x.2.2.1))
  have h2 : peelBktLoopReg.plan.cost
      ((n, 0, J, x.1.1.2.2.1), (msDijkstra (x.1, (1, x.2.2.1)), x.2.2.2.2,
        x.1.2.2.2.2.1, List.replicate (J + 1) 0)) ≤ 3 * n + 1 :=
    countdown_charge_le_const_one peelBktFlag peelBktStep n _
  have hstepJ : ∀ s : PeelBktState, (peelBktStep s).1.2.2.1 = s.1.2.2.1 := fun s => by
    unfold peelBktStep; dsimp only; split_ifs <;> rfl
  have hpresJ : ∀ t (s : PeelBktState),
      (Countdown.run peelBktFlag peelBktStep t s).1.2.2.1 = s.1.2.2.1 := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro s; simp only [Countdown.run, peelBktFlag, if_true]
      exact (ih (peelBktStep s)).trans (hstepJ s)
  set bktSt := Countdown.output peelBktRem peelBktFlag peelBktStep
    ((n, 0, J, x.1.1.2.2.1), (msDijkstra (x.1, (1, x.2.2.1)), x.2.2.2.2,
      x.1.2.2.2.2.1, List.replicate (J + 1) 0))
  have h30 : peelScanLoopReg.plan.cost
      ((bktSt.1.2.2.1, 0, bktSt.2.2.2.2.getD 0 0, 0, 0), bktSt.2.2.2.2) ≤ 3 * bktSt.1.2.2.1 + 1 :=
    countdown_charge_le_const_one peelScanFlag peelScanStep bktSt.1.2.2.1 _
  have hbJ : bktSt.1.2.2.1 = J := hpresJ n _
  have h4 : ∀ p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ), peelAFillReg.plan.cost p = 3 * p.1.1 + 4 :=
    fun _ => rfl
  have h5 : ∀ p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ), peelWFillReg.plan.cost p = 3 * p.1.1 + 4 :=
    fun _ => rfl
  rw [h4, h5]
  dsimp only [bktSt, n, m, J] at h1 h2 h30 hbJ ⊢
  omega

/-- Exact ceiling-division bucket equivalence for `peelSeed`. -/
private theorem peel_ceilDiv_le_iff (a d j : ℕ) (hd : 0 < d) :
    (a + d - 1) / d ≤ j ↔ a ≤ j * d := by
  have h1 : (a + d - 1) / d ≤ j ↔ a + d - 1 < (j + 1) * d := by
    constructor
    · intro h
      have hdiv := Nat.div_add_mod (a + d - 1) d
      have hmod := Nat.mod_lt (a + d - 1) hd
      have hmul : d * ((a + d - 1) / d) ≤ d * j := Nat.mul_le_mul_left d h
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d j] at *
      omega
    · intro h
      have hlt : (a + d - 1) / d < j + 1 := (Nat.div_lt_iff_lt_mul hd).mpr h
      omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega

/-- Helper: exact bucket accumulation output of `peelBktLoop`. -/
private theorem peelBkt_run_eq {n J ellDen : ℕ} (distS WMask piNum : List ℕ) (W : Finset (Fin n))
    (hW : ∀ v : Fin n, WMask.getD v.val 0 = 1 ↔ v ∈ W)
    (piFn : Fin n → ℕ) (hpi : ∀ v : Fin n, piNum.getD v.val 0 = piFn v) :
    let bktIdx : Fin n → ℕ := fun v => (48 * J * distS.getD v.val 0 + ellDen - 1) / ellDen
    let bktFin := (Countdown.output peelBktRem peelBktFlag peelBktStep
      ((n, 0, J, ellDen), (distS, WMask, piNum, List.replicate (J + 1) 0))).2.2.2.2
    ∀ k ≤ J, bktFin.getD k 0 =
      ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ W ∧ bktIdx v = k), piFn v := by
  classical
  intro bktIdx bktFin
  have hbkt_run : ∀ t v0 (bkt : List ℕ), v0 + t = n → bkt.length = J + 1 →
      let out := (Countdown.run peelBktFlag peelBktStep t
        ((t, v0, J, ellDen), (distS, WMask, piNum, bkt))).2.2.2.2
      out.length = J + 1 ∧
      ∀ k ≤ J, out.getD k 0 = bkt.getD k 0 +
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => v0 ≤ v.val ∧ v ∈ W ∧ bktIdx v = k), piFn v := by
    intro t
    induction t with
    | zero =>
      intro v0 bkt hv0 hlen
      simp only [Countdown.run]
      refine ⟨hlen, fun k _ => ?_⟩
      have hemp : Finset.univ.filter (fun v : Fin n => v0 ≤ v.val ∧ v ∈ W ∧ bktIdx v = k) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; have := v.isLt; omega
      rw [hemp, Finset.sum_empty, Nat.add_zero]
    | succ t ih =>
      intro v0 bkt hv0 hlen
      simp only [Countdown.run, peelBktFlag, if_true]
      have hv0_lt : v0 < n := by omega
      let v0F : Fin n := ⟨v0, hv0_lt⟩
      set bkt' := if WMask.getD v0 0 = 1 ∧ bktIdx v0F ≤ J then
          bkt.set (bktIdx v0F) (bkt.getD (bktIdx v0F) 0 + piFn v0F) else bkt
      have hstep_eq : peelBktStep ((t + 1, v0, J, ellDen), (distS, WMask, piNum, bkt)) =
          ((t, v0 + 1, J, ellDen), (distS, WMask, piNum, bkt')) := by
        unfold peelBktStep; dsimp only [bkt', bktIdx, v0F]
        rw [Nat.add_sub_cancel, hpi v0F]
        by_cases hw : WMask.getD v0 0 = 1
        · rw [if_pos hw]
          by_cases hk : (48 * J * distS.getD v0 0 + ellDen - 1) / ellDen ≤ J
          · rw [if_pos hk, if_pos ⟨hw, hk⟩]
          · rw [if_neg hk, if_neg (by tauto)]
        · rw [if_neg hw, if_neg (by tauto)]
      rw [hstep_eq]
      have hlen' : bkt'.length = J + 1 := by dsimp only [bkt']; split_ifs <;> simp [hlen]
      obtain ⟨hl', hg'⟩ := ih (v0 + 1) bkt' (by omega) hlen'
      refine ⟨hl', fun k hk => ?_⟩
      rw [hg' k hk]
      have hsplit : Finset.univ.filter (fun v : Fin n => v0 ≤ v.val ∧ v ∈ W ∧ bktIdx v = k) =
          (if v0F ∈ W ∧ bktIdx v0F = k then {v0F} else ∅) ∪
          Finset.univ.filter (fun v : Fin n => v0 + 1 ≤ v.val ∧ v ∈ W ∧ bktIdx v = k) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hv : v = v0F
        · subst hv
          by_cases hc : v0F ∈ W ∧ bktIdx v0F = k
          · rw [if_pos hc]; simp only [Finset.mem_singleton, true_or, iff_true]; exact ⟨le_rfl, hc⟩
          · rw [if_neg hc]; simp only [Finset.notMem_empty, false_or]
            exact ⟨fun h => absurd h.2 hc, fun h => by dsimp only [v0F] at h; omega⟩
        · have hvne : v.val ≠ v0 := fun h => hv (Fin.ext h)
          by_cases hc : v0F ∈ W ∧ bktIdx v0F = k
          · rw [if_pos hc]; simp only [Finset.mem_singleton, hv, false_or]
            constructor <;> (intro h; exact ⟨by omega, h.2⟩)
          · rw [if_neg hc]; simp only [Finset.notMem_empty, false_or]
            constructor <;> (intro h; exact ⟨by omega, h.2⟩)
      have hdisj_s : Disjoint (if v0F ∈ W ∧ bktIdx v0F = k then ({v0F} : Finset (Fin n)) else ∅)
          (Finset.univ.filter (fun v : Fin n => v0 + 1 ≤ v.val ∧ v ∈ W ∧ bktIdx v = k)) := by
        by_cases hc : v0F ∈ W ∧ bktIdx v0F = k
        · rw [if_pos hc, Finset.disjoint_singleton_left, Finset.mem_filter]
          intro h; dsimp only [v0F] at h; omega
        · rw [if_neg hc]; exact Finset.disjoint_empty_left _
      rw [hsplit, Finset.sum_union hdisj_s]
      have hbkt'_k : bkt'.getD k 0 = bkt.getD k 0 +
          (if v0F ∈ W ∧ bktIdx v0F = k then piFn v0F else 0) := by
        dsimp only [bkt']
        by_cases hw : WMask.getD v0 0 = 1 ∧ bktIdx v0F ≤ J
        · rw [if_pos hw]
          have hv0W : v0F ∈ W := (hW v0F).mp hw.1
          by_cases hkEq : bktIdx v0F = k
          · rw [hkEq, getD_set_self _ _ _ _ (by omega), if_pos ⟨hv0W, rfl⟩]
          · rw [getD_set_ne _ _ _ _ _ hkEq, if_neg (fun h => hkEq h.2), Nat.add_zero]
        · rw [if_neg hw, if_neg, Nat.add_zero]
          rintro ⟨hv0W, hkEq⟩; exact hw ⟨(hW v0F).mpr hv0W, by omega⟩
      rw [hbkt'_k]
      by_cases hc : v0F ∈ W ∧ bktIdx v0F = k
      · rw [if_pos hc, if_pos hc, Finset.sum_singleton]; omega
      · rw [if_neg hc, if_neg hc, Finset.sum_empty]; omega
  intro k hk
  have h1 := (hbkt_run n 0 (List.replicate (J + 1) 0) (by omega) (by simp)).2 k hk
  have hrep0 : (List.replicate (J + 1) 0).getD k 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  dsimp only [bktFin, Countdown.output, peelBktRem]
  rw [h1, hrep0, Nat.zero_add]
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]

/-- Exact specification of `peelSeed`: preserves disjointness, `FarInTrunc (1 / (96 J))`,
`piTotal - mass(W') ≤ 2 * mass(A')`, `mass(W) ≤ 2 * mass(W')`, and strictly increases `mass(A)` by `≥ mass(S)`. -/
private theorem peelSeed_spec {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' J : ℕ} (hM' : 2 ≤ M') (hJ_eq : J = Nat.clog 2 (4 * M'))
    {SMask AMask WMask : List ℕ} {S A W : Finset (Fin d.n)}
    (hS : ∀ v : Fin d.n, SMask.getD v.val 0 = 1 ↔ v ∈ S)
    (hA : ∀ v : Fin d.n, AMask.getD v.val 0 = 1 ↔ v ∈ A)
    (hW : ∀ v : Fin d.n, WMask.getD v.val 0 = 1 ↔ v ∈ W)
    (hdisj : Disjoint A W)
    (hfar : FarInTrunc Γ d.ellReal (1 / 48) (1 / (96 * (J : ℝ))) A W)
    (hbal : d.piTotal - ∑ v ∈ W, d.piNum v ≤ 2 * ∑ v ∈ A, d.piNum v)
    (hSW : S ⊆ W)
    (hS_heavy : d.piTotal < 8 * M' * ∑ v ∈ S, d.piNum v)
    (hS_half : 2 * ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S (1 / 96), d.piNum v ≤
      ∑ v ∈ W, d.piNum v) :
    let out := peelSeed (env, (J, (SMask, AMask, WMask)))
    let A'Mask := out.2.1; let W'Mask := out.2.2
    let A' := Finset.univ.filter fun v : Fin d.n => A'Mask.getD v.val 0 = 1
    let W' := Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1
    out.1 = env ∧ A'Mask.length = d.n ∧ W'Mask.length = d.n ∧
    (∀ v < d.n, A'Mask.getD v 0 ≤ 1 ∧ W'Mask.getD v 0 ≤ 1) ∧
    A ⊆ A' ∧ W' ⊆ W ∧ Disjoint A' W' ∧
    FarInTrunc Γ d.ellReal (1 / 48) (1 / (96 * (J : ℝ))) A' W' ∧
    d.piTotal - ∑ v ∈ W', d.piNum v ≤ 2 * ∑ v ∈ A', d.piNum v ∧
    ∑ v ∈ W, d.piNum v ≤ 2 * ∑ v ∈ W', d.piNum v ∧
    (∑ v ∈ A, d.piNum v) + (∑ v ∈ S, d.piNum v) ≤ ∑ v ∈ A', d.piNum v := by
  classical
  have hℓ : ∀ v : Fin d.n, 0 ≤ d.ellReal v := fun v =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have heD_pos : 0 < d.ellDen := by have := hd.ellDen_pos; omega
  have heD_Rpos : (0 : ℝ) < (d.ellDen : ℝ) := by exact_mod_cast heD_pos
  have hJ_ge1 : 1 ≤ J := by
    have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * M')
    rw [← hJ_eq] at hpow
    by_contra h0; have : J = 0 := by omega
    rw [this, pow_zero] at hpow; omega
  have hJ_Rpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hpowJ : 4 * M' ≤ 2 ^ J := by rw [hJ_eq]; exact Nat.le_pow_clog (by norm_num : 1 < 2) (4 * M')
  set r : ℝ := 1 / (96 * (J : ℝ))
  have hr_eq : ∀ j : ℕ, ((j * d.ellDen : ℕ) : ℝ) / (2 * ((48 * J : ℕ) : ℝ) * (d.ellDen : ℝ)) =
      (j : ℝ) * r := by
    intro j; push_cast; dsimp only [r]
    field_simp [ne_of_gt heD_Rpos, ne_of_gt hJ_Rpos]; ring
  set distS := msDijkstra (env, (1, SMask))
  have hball_j : ∀ j ≤ J, ∀ v : Fin d.n,
      48 * J * distS.getD v.val 0 ≤ j * d.ellDen ↔
        v ∈ truncBall Γ d.ellReal (1 / 48) S ((j : ℝ) * r) := by
    intro j hj v
    have h1 := fsDistMask_truncBall_iff hd hbi henv hS (48 * J) (j * d.ellDen) (by omega)
      (Nat.mul_le_mul_right d.ellDen (by omega : j ≤ 48 * J)) v
    rw [hr_eq j, fsDistMask_getD d.n (48 * J) (j * d.ellDen) distS v.val v.isLt] at h1
    by_cases hc : 48 * J * distS.getD v.val 0 ≤ j * d.ellDen
    · rw [if_pos hc] at h1; exact ⟨fun _ => h1.mp rfl, fun _ => hc⟩
    · rw [if_neg hc] at h1; exact ⟨fun h => absurd h hc, fun h => by have := h1.mpr h; omega⟩
  let bktIdx : Fin d.n → ℕ := fun v => (48 * J * distS.getD v.val 0 + d.ellDen - 1) / d.ellDen
  set bktFin := (Countdown.output peelBktRem peelBktFlag peelBktStep
    ((d.n, 0, J, d.ellDen), (distS, WMask, env.2.2.2.2.1, List.replicate (J + 1) 0))).2.2.2.2
  have hbkt_eq : ∀ k ≤ J, bktFin.getD k 0 =
      ∑ v ∈ Finset.univ.filter (fun v : Fin d.n => v ∈ W ∧ bktIdx v = k), d.piNum v :=
    peelBkt_run_eq distS WMask env.2.2.2.2.1 W hW d.piNum henv.piNum_eq
  -- Prefix sum of `bktFin` up to `j ≤ J` equals exact mass of `W ∩ B'(S, j * r)`!
  let prefOf : ℕ → ℕ := fun j => ∑ k ∈ Finset.range (j + 1), bktFin.getD k 0
  have hpref_eq : ∀ j ≤ J,
      prefOf j = ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S ((j : ℝ) * r), d.piNum v := by
    intro j hj
    dsimp only [prefOf]
    have h1 : (∑ k ∈ Finset.range (j + 1), bktFin.getD k 0) =
        ∑ k ∈ Finset.range (j + 1),
          ∑ v ∈ Finset.univ.filter (fun v : Fin d.n => v ∈ W ∧ bktIdx v = k), d.piNum v :=
      Finset.sum_congr rfl fun k hk => hbkt_eq k (by rw [Finset.mem_range] at hk; omega)
    rw [h1, ← Finset.sum_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_inter, ← hball_j j hj v]
      constructor
      · rintro ⟨k, hk, hvW, hbk⟩
        exact ⟨hvW, (peel_ceilDiv_le_iff _ _ j heD_pos).mp (by dsimp only [bktIdx] at hbk; omega)⟩
      · rintro ⟨hvW, hle⟩
        exact ⟨bktIdx v, Nat.lt_succ_of_le ((peel_ceilDiv_le_iff _ _ j heD_pos).mpr hle), hvW, rfl⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.2.symm.trans (Finset.mem_filter.mp hv2).2.2)
  -- 2. Scan loop specification
  have hscan_run : ∀ t j0 found0 jStar0, j0 + t = J →
      (found0 = 1 → jStar0 < j0 ∧ prefOf (jStar0 + 1) ≤ 2 * prefOf jStar0) →
      (found0 = 0 → ∀ k < j0, 2 * prefOf k < prefOf (k + 1)) →
      found0 ≤ 1 →
      let fin := Countdown.run peelScanFlag peelScanStep t ((t, j0, prefOf j0, found0, jStar0), bktFin)
      (fin.1.2.2.2.1 = 1 → fin.1.2.2.2.2 < J ∧ prefOf (fin.1.2.2.2.2 + 1) ≤ 2 * prefOf fin.1.2.2.2.2) ∧
      (fin.1.2.2.2.1 = 0 → ∀ k < J, 2 * prefOf k < prefOf (k + 1)) ∧
      fin.1.2.2.2.1 ≤ 1 := by
    intro t
    induction t with
    | zero =>
      intro j0 f0 js0 hj0 h1 h0 hf01
      simp only [Countdown.run]
      have hjEq : j0 = J := by omega
      subst hjEq; exact ⟨h1, h0, hf01⟩
    | succ t ih =>
      intro j0 f0 js0 hj0 h1 h0 hf01
      simp only [Countdown.run, peelScanFlag, if_true]
      have hnext : prefOf j0 + bktFin.getD (j0 + 1) 0 = prefOf (j0 + 1) :=
        (Finset.sum_range_succ (fun k => bktFin.getD k 0) (j0 + 1)).symm
      unfold peelScanStep; dsimp only
      rw [hnext]
      by_cases hc : f0 = 0 ∧ prefOf (j0 + 1) ≤ 2 * prefOf j0
      · rw [if_pos hc]
        exact ih (j0 + 1) 1 j0 (by omega) (fun _ => ⟨by omega, hc.2⟩) (fun h => by omega) le_rfl
      · rw [if_neg hc]
        refine ih (j0 + 1) f0 js0 (by omega) (fun hf1 => ?_) (fun hf0 k hk => ?_) hf01
        · obtain ⟨hjs, hle⟩ := h1 hf1; exact ⟨by omega, hle⟩
        · by_cases hkj : k = j0
          · subst hkj; by_contra hle; exact hc ⟨hf0, by omega⟩
          · exact h0 hf0 k (by omega)
  set scanFin := Countdown.run peelScanFlag peelScanStep J ((J, 0, bktFin.getD 0 0, 0, 0), bktFin)
  have hb0 : bktFin.getD 0 0 = prefOf 0 := by simp [prefOf]
  have hscan_res := by
    have h := hscan_run J 0 0 0 (by omega) (fun h => by omega) (fun _ _ h => by omega) (Nat.zero_le 1)
    rw [← hb0] at h; exact h
  -- Prove `found = 1` by doubling contradiction!
  have hfound1 : scanFin.1.2.2.2.1 = 1 := by
    by_contra hne
    have hle1 : scanFin.1.2.2.2.1 ≤ 1 := hscan_res.2.2
    have hf0 : scanFin.1.2.2.2.1 = 0 := by omega
    have hdb := hscan_res.2.1 hf0
    have hpow_pref : ∀ k ≤ J, 2 ^ k * prefOf 0 ≤ prefOf k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hdb k (by omega)
        rw [pow_succ']
        calc 2 * 2 ^ k * prefOf 0 = 2 * (2 ^ k * prefOf 0) := by ring
          _ ≤ 2 * prefOf k := Nat.mul_le_mul_left 2 h1
          _ ≤ prefOf (k + 1) := by omega
    have hJ_le := hpow_pref J le_rfl
    have hpref0_ge : ∑ v ∈ S, d.piNum v ≤ prefOf 0 := by
      rw [hpref_eq 0 (Nat.zero_le J)]
      refine Finset.sum_le_sum_of_subset fun v hvS => ?_
      refine Finset.mem_inter.mpr ⟨hSW hvS, ?_⟩
      simp only [Nat.cast_zero, zero_mul]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨v, hvS, SimpleGraph.Reachable.refl v, by rw [vertexDist_self _ hℓ v]⟩⟩
    have hprefJ_eq : prefOf J = ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S (1 / 96), d.piNum v := by
      rw [hpref_eq J le_rfl]
      have hJr : (J : ℝ) * r = 1 / 96 := by dsimp only [r]; field_simp [ne_of_gt hJ_Rpos]
      rw [hJr]
    have hW_le_tot : ∑ v ∈ W, d.piNum v ≤ d.piTotal := by
      unfold FarSetsRoundData.piTotal
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h1 : 8 * M' * ∑ v ∈ S, d.piNum v ≤ 2 * prefOf J := by
      calc 8 * M' * ∑ v ∈ S, d.piNum v
          = 2 * (4 * M' * ∑ v ∈ S, d.piNum v) := by ring
        _ ≤ 2 * (2 ^ J * prefOf 0) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hpowJ hpref0_ge)
        _ ≤ 2 * prefOf J := Nat.mul_le_mul_left 2 hJ_le
    rw [hprefJ_eq] at h1
    omega
  obtain ⟨hjStar_lt, hjStar_le⟩ := hscan_res.1 hfound1
  set jStar := scanFin.1.2.2.2.2
  -- Connect output masks `A'Mask, W'Mask` to sets `A', W'`
  have hout_eq : peelSeed (env, (J, (SMask, AMask, WMask))) =
      (env,
       ((List.range d.n).map (peelAWord ((d.n, 48 * J, jStar * d.ellDen), (AMask, WMask, distS))),
        (List.range d.n).map (peelWWord ((d.n, 48 * J, (jStar + 1) * d.ellDen), (WMask, distS))))) := by
    unfold peelSeed Countdown.output peelScanRem; dsimp only
    rw [henv.n_eq, henv.ellDen_eq]; rfl
  rw [hout_eq]
  dsimp only
  set A'Mask := (List.range d.n).map (peelAWord ((d.n, 48 * J, jStar * d.ellDen), (AMask, WMask, distS)))
  set W'Mask := (List.range d.n).map (peelWWord ((d.n, 48 * J, (jStar + 1) * d.ellDen), (WMask, distS)))
  set A' := Finset.univ.filter fun v : Fin d.n => A'Mask.getD v.val 0 = 1
  set W' := Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1
  have hA'_eq : A' = A ∪ (W ∩ truncBall Γ d.ellReal (1 / 48) S ((jStar : ℝ) * r)) := by
    ext v
    simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter]
    rw [List.getD_eq_getElem _ _ (by simp [A'Mask, v.isLt]), List.getElem_map, List.getElem_range]
    unfold peelAWord; dsimp only
    rw [← hA v, ← hW v, ← hball_j jStar (by omega) v]
    by_cases hc : AMask.getD v.val 0 = 1 ∨
        (WMask.getD v.val 0 = 1 ∧ 48 * J * distS.getD v.val 0 ≤ jStar * d.ellDen)
    · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
    · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
  have hW'_eq : W' = W \ truncBall Γ d.ellReal (1 / 48) S (((jStar + 1 : ℕ) : ℝ) * r) := by
    ext v
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rw [List.getD_eq_getElem _ _ (by simp [W'Mask, v.isLt]), List.getElem_map, List.getElem_range]
    unfold peelWWord; dsimp only
    rw [← hW v, ← hball_j (jStar + 1) (by omega) v]
    by_cases hc : WMask.getD v.val 0 = 1 ∧ ¬ (48 * J * distS.getD v.val 0 ≤ (jStar + 1) * d.ellDen)
    · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
    · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
  have hA'W'_disj : Disjoint A' W' := by
    rw [hA'_eq, hW'_eq, Finset.disjoint_left]
    intro v hvA hvW
    obtain ⟨hvW1, hvNotB⟩ := Finset.mem_sdiff.mp hvW
    rcases Finset.mem_union.mp hvA with hvA0 | hvWB
    · exact Finset.disjoint_left.mp hdisj hvA0 hvW1
    · have hB := (Finset.mem_inter.mp hvWB).2
      have hmono : truncBall Γ d.ellReal (1 / 48) S ((jStar : ℝ) * r) ⊆
          truncBall Γ d.ellReal (1 / 48) S (((jStar + 1 : ℕ) : ℝ) * r) := by
        intro u hu
        obtain ⟨s, hs, hreach, hdu⟩ := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hs, hreach, hdu.trans ?_⟩⟩
        have hr0 : (0 : ℝ) ≤ r := by dsimp only [r]; positivity
        push_cast; nlinarith
      exact hvNotB (hmono hB)
  have hA'W'_far : FarInTrunc Γ d.ellReal (1 / 48) r A' W' := by
    rw [hA'_eq, hW'_eq]
    intro u hu w hw huw
    obtain ⟨hwW, hwNotB⟩ := Finset.mem_sdiff.mp hw
    rcases Finset.mem_union.mp hu with huA | huWB
    · exact hfar u huA w hwW huw
    · by_contra hle; push Not at hle
      obtain ⟨s, hs, hsu, hdsu⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp huWB).2).2
      have htri := vertexDist_triangle (truncGraph Γ d.ellReal (1 / 48)) hℓ hsu huw
      have hmem : w ∈ truncBall Γ d.ellReal (1 / 48) S (((jStar + 1 : ℕ) : ℝ) * r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hs, hsu.trans huw, by push_cast; linarith⟩⟩
      exact hwNotB hmem
  have hA'_sum : ∑ v ∈ A', d.piNum v = (∑ v ∈ A, d.piNum v) + prefOf jStar := by
    rw [hA'_eq, Finset.sum_union (Disjoint.mono_right Finset.inter_subset_left hdisj),
      hpref_eq jStar (by omega)]
  have hW'_sum : ∑ v ∈ W, d.piNum v = (∑ v ∈ W', d.piNum v) + prefOf (jStar + 1) := by
    rw [hW'_eq, hpref_eq (jStar + 1) (by omega), ← Finset.sum_union]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    · rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hprefJ_ge : prefOf (jStar + 1) ≤ prefOf J := by
    dsimp only [prefOf]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hprefJ_eq : prefOf J = ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S (1 / 96), d.piNum v := by
    rw [hpref_eq J le_rfl]
    have hJr : (J : ℝ) * r = 1 / 96 := by dsimp only [r]; field_simp [ne_of_gt hJ_Rpos]
    rw [hJr]
  have hS_le_pref : ∑ v ∈ S, d.piNum v ≤ prefOf jStar := by
    rw [hpref_eq jStar (by omega)]
    refine Finset.sum_le_sum_of_subset fun v hvS => ?_
    refine Finset.mem_inter.mpr ⟨hSW hvS, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v, hvS, SimpleGraph.Reachable.refl v, by
        rw [vertexDist_self _ hℓ v]; dsimp only [r]; positivity⟩⟩
  refine ⟨rfl, by simp [A'Mask], by simp [W'Mask], ?_,
    by rw [hA'_eq]; exact Finset.subset_union_left,
    by rw [hW'_eq]; exact Finset.sdiff_subset,
    hA'W'_disj, hA'W'_far, ?_, ?_, ?_⟩
  · intro v hv
    constructor
    · rw [List.getD_eq_getElem _ _ (by simp [A'Mask, hv]), List.getElem_map, List.getElem_range]
      unfold peelAWord; split_ifs <;> omega
    · rw [List.getD_eq_getElem _ _ (by simp [W'Mask, hv]), List.getElem_map, List.getElem_range]
      unfold peelWWord; split_ifs <;> omega
  · omega
  · rw [hprefJ_eq] at hprefJ_ge; omega
  · omega

/-- Seed selector for `peelPair`: returns `W ∩ (if m1 ≤ m2 then S1 else S2)`. -/
private def peelPickWord (p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) (v : ℕ) : ℕ :=
  if p.2.1.getD v 0 = 1 ∧ (if p.1.2.1 ≤ p.1.2.2 then p.2.2.1.getD v 0 else p.2.2.2.getD v 0) = 1
  then 1 else 0
private def peelPickWork (p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) : ℕ := 3 * p.1.1 + 4
private instance : Growth peelPickWork := by unfold peelPickWork; infer_instance
private noncomputable def peelPickFillReg :
    VerifiedRegion (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) =>
      (p, (List.range p.1.1).map (peelPickWord p))) :=
  verified_bounded(Algorithm.fillRows (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) => p.1.1) peelPickWord,
    peelPickWork, fill_cost (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) => p.1.1) peelPickWord)

/-- Input to `peelPair`: `(env, (J, (S1Mask, S2Mask, AMask, WMask)))`. -/
private abbrev PeelPairIn := FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ × List ℕ))

/-- `peelPair`: picks the lighter `(1/96)`-ball between `S1` and `S2` in `W` and runs `peelSeed`. -/
private def peelPair (x : PeelPairIn) : FSGraphEnv × (List ℕ × List ℕ) :=
  let env := x.1; let J := x.2.1
  let S1 := x.2.2.1; let S2 := x.2.2.2.1; let AMask := x.2.2.2.2.1; let WMask := x.2.2.2.2.2
  let n := env.1.1; let ellDen := env.1.2.2.1; let piNum := env.2.2.2.2.1
  let dist1 := msDijkstra (env, (1, fsCloneMask (n, S1)))
  let b1 := fsDistMask ((n, 48, ellDen), dist1)
  let m1 := fsMaskMassFn (n, fsMaskOp ((n, 0), (b1, WMask)), piNum)
  let dist2 := msDijkstra (env, (1, fsCloneMask (n, S2)))
  let b2 := fsDistMask ((n, 48, ellDen), dist2)
  let m2 := fsMaskMassFn (n, fsMaskOp ((n, 0), (b2, WMask)), piNum)
  let chosenS := (List.range n).map (peelPickWord ((n, m1, m2), (WMask, S1, S2)))
  peelSeed (env, (J, (chosenS, AMask, WMask)))

private noncomputable def peelPairKeepReg : VerifiedRegion peelPair :=
  ((verified_moving_action (fun x : PeelPairIn =>
      ((x.1.1.1, x.2.2.1), (x.1, (x.2.1, (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))))))
    |>.thenDo (fsCloneMaskKeepReg.first (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ))) =>
        ((z.2.1, (1, z.1.2)), (z.2.2.1, (z.1.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2)))))
    |>.thenDo (msDijkstraKeepReg.first (ℕ × (List ℕ × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (FSGraphEnv × List ℕ) × (ℕ × (List ℕ × List ℕ × List ℕ × List ℕ)) =>
        (((z.1.1.1.1, 48, z.1.1.1.2.2.1), z.1.2), (z.1.1, z.2))))
    |>.thenDo (fsDistMaskReg.first (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ × List ℕ))) =>
        (((z.2.1.1.1, 0), (z.1, z.2.2.2.2.2.2)),
         (z.2.1, (z.2.2.1, (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1))))))
    |>.thenDo (fsMaskOpFillReg.first (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
          (FSGraphEnv × (ℕ × (List ℕ × List ℕ × List ℕ))) =>
        let env := z.2.1; let bw1 := z.1.2; let WMask := z.1.1.2.2
        ((env.1.1, bw1, env.2.2.2.2.1),
         ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
          (z.2.2.1, (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, WMask))))))
    |>.thenDo (fsMaskMassKeepReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
        (ℕ × (List ℕ × List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × (List ℕ × List ℕ)) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
            (ℕ × (List ℕ × List ℕ × List ℕ × List ℕ))) =>
        let m1 := z.1.1; let piNum := z.1.2.2; let e := z.2.1
        let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
        let J := z.2.2.1; let S1 := z.2.2.2.1; let S2 := z.2.2.2.2.1
        let AMask := z.2.2.2.2.2.1; let WMask := z.2.2.2.2.2.2
        ((env.1.1, S2), (env, ((J, m1), (S1, AMask, WMask))))))
    |>.thenDo (fsCloneMaskKeepReg.first (FSGraphEnv × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (FSGraphEnv × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))) =>
        ((z.2.1, (1, z.1.2)), (z.2.2.1, (z.2.2.2.1, z.1.1, z.2.2.2.2.1, z.2.2.2.2.2)))))
    |>.thenDo (msDijkstraKeepReg.first ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (FSGraphEnv × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) =>
        (((z.1.1.1.1, 48, z.1.1.1.2.2.1), z.1.2), (z.1.1, z.2))))
    |>.thenDo (fsDistMaskReg.first (FSGraphEnv × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (FSGraphEnv × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))) =>
        (((z.2.1.1.1, 0), (z.1, z.2.2.2.2.2.2)),
         (z.2.1, (z.2.2.1, (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1))))))
    |>.thenDo (fsMaskOpFillReg.first (FSGraphEnv × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
          (FSGraphEnv × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ))) =>
        let env := z.2.1; let bw2 := z.1.2; let WMask := z.1.1.2.2
        ((env.1.1, bw2, env.2.2.2.2.1),
         ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
          (z.2.2.1, (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, WMask))))))
    |>.thenDo (fsMaskMassKeepReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
        ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × (List ℕ × List ℕ)) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
            ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))) =>
        let m2 := z.1.1; let piNum := z.1.2.2; let e := z.2.1
        let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
        let J := z.2.2.1.1; let m1 := z.2.2.1.2
        let S1 := z.2.2.2.1; let S2 := z.2.2.2.2.1
        let AMask := z.2.2.2.2.2.1; let WMask := z.2.2.2.2.2.2
        (((env.1.1, m1, m2), (WMask, S1, S2)), (env, (J, AMask)))))
    |>.thenDo (peelPickFillReg.first (FSGraphEnv × (ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × List ℕ) × (FSGraphEnv × (ℕ × List ℕ)) =>
        ((z.2.1, (z.2.2.1, (z.1.2, z.2.2.2, z.1.1.2.1))) : PeelSeedIn)))
    |>.thenDo peelSeedKeepReg).congr (fun _ => rfl)

private theorem peelPairKeepReg_cost (x : PeelPairIn) :
    let n := x.1.1.1; let m := x.1.1.2.1; let J := x.2.1
    peelPairKeepReg.plan.cost x ≤
      21 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 36 * n + 9 * J + 280 := by
  rcases x with ⟨⟨⟨n, m, ellDen, piTot, kN, kD⟩, ⟨off, adj, heads, piNum, ellNum, truncMask⟩⟩,
    ⟨J, ⟨S1, S2, AMask, WMask⟩⟩⟩
  set env : FSGraphEnv := ((n, m, ellDen, piTot, kN, kD), (off, adj, heads, piNum, ellNum, truncMask))
  dsimp only [peelPairKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hc1 := fsCloneMaskKeepReg_cost (n, S1)
  have hd1 := msDijkstraKeepReg_cost (env, (1, fsCloneMask (n, S1)))
  have hdm1 := fsDistMaskReg_cost ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S1))))
  have hop1 : fsMaskOpFillReg.plan.cost ((n, 0),
    (fsDistMask ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S1)))), WMask)) = 3 * n + 4 := rfl
  have hmm1 := fsMaskMassKeepReg_cost (n, (List.range n).map (fsMaskOpWord ((n, 0),
    (fsDistMask ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S1)))), WMask))), piNum)
  have hc2 := fsCloneMaskKeepReg_cost (n, S2)
  have hd2 := msDijkstraKeepReg_cost (env, (1, fsCloneMask (n, S2)))
  have hdm2 := fsDistMaskReg_cost ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S2))))
  have hop2 : fsMaskOpFillReg.plan.cost ((n, 0),
    (fsDistMask ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S2)))), WMask)) = 3 * n + 4 := rfl
  have hmm2 := fsMaskMassKeepReg_cost (n, (List.range n).map (fsMaskOpWord ((n, 0),
    (fsDistMask ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S2)))), WMask))), piNum)
  set m1 := fsMaskMassFn (n, (List.range n).map (fsMaskOpWord ((n, 0),
    (fsDistMask ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S1)))), WMask))), piNum)
  set m2 := fsMaskMassFn (n, (List.range n).map (fsMaskOpWord ((n, 0),
    (fsDistMask ((n, 48, ellDen), msDijkstra (env, (1, fsCloneMask (n, S2)))), WMask))), piNum)
  have hpk0 : peelPickFillReg.plan.cost ((n, m1, m2), (WMask, S1, S2)) = 3 * n + 4 := rfl
  have hps0 := peelSeedKeepReg_cost (env, (J, ((List.range n).map (peelPickWord ((n, m1, m2), (WMask, S1, S2))),
    AMask, WMask)))
  dsimp only [env, m1, m2] at hc1 hd1 hdm1 hop1 hmm1 hc2 hd2 hdm2 hop2 hmm2 hpk0 hps0 ⊢
  have h21 : 21 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) =
      3 * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8)) := by ring
  omega

/-- Exact specification of `peelPair`: given `FarInTrunc Γ ℓ (1/48) (1/48) S1 S2` with both
`S1 ∩ W` and `S2 ∩ W` having mass `> piTotal / (8 M')`, returns `(A', W')` preserving all peel
invariants and strictly increasing `8 * M' * mass(A')` by `> piTotal`. -/
private theorem peelPair_spec {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' J : ℕ} (hM' : 2 ≤ M') (hJ_eq : J = Nat.clog 2 (4 * M'))
    {S1Mask S2Mask AMask WMask : List ℕ} {S1 S2 A W : Finset (Fin d.n)}
    (hS1 : ∀ v : Fin d.n, S1Mask.getD v.val 0 = 1 ↔ v ∈ S1)
    (hS2 : ∀ v : Fin d.n, S2Mask.getD v.val 0 = 1 ↔ v ∈ S2)
    (hA : ∀ v : Fin d.n, AMask.getD v.val 0 = 1 ↔ v ∈ A)
    (hW : ∀ v : Fin d.n, WMask.getD v.val 0 = 1 ↔ v ∈ W)
    (hdisj : Disjoint A W)
    (hfar : FarInTrunc Γ d.ellReal (1 / 48) (1 / (96 * (J : ℝ))) A W)
    (hbal : d.piTotal - ∑ v ∈ W, d.piNum v ≤ 2 * ∑ v ∈ A, d.piNum v)
    (hSfar : FarInTrunc Γ d.ellReal (1 / 48) (1 / 48) S1 S2)
    (hS1_heavy : d.piTotal < 8 * M' * ∑ v ∈ S1 ∩ W, d.piNum v)
    (hS2_heavy : d.piTotal < 8 * M' * ∑ v ∈ S2 ∩ W, d.piNum v) :
    let out := peelPair (env, (J, (S1Mask, S2Mask, AMask, WMask)))
    let A'Mask := out.2.1; let W'Mask := out.2.2
    let A' := Finset.univ.filter fun v : Fin d.n => A'Mask.getD v.val 0 = 1
    let W' := Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1
    out.1 = env ∧ A'Mask.length = d.n ∧ W'Mask.length = d.n ∧
    (∀ v < d.n, A'Mask.getD v 0 ≤ 1 ∧ W'Mask.getD v 0 ≤ 1) ∧
    A ⊆ A' ∧ W' ⊆ W ∧ Disjoint A' W' ∧
    FarInTrunc Γ d.ellReal (1 / 48) (1 / (96 * (J : ℝ))) A' W' ∧
    d.piTotal - ∑ v ∈ W', d.piNum v ≤ 2 * ∑ v ∈ A', d.piNum v ∧
    ∑ v ∈ W, d.piNum v ≤ 2 * ∑ v ∈ W', d.piNum v ∧
    8 * M' * (∑ v ∈ A, d.piNum v) + d.piTotal < 8 * M' * (∑ v ∈ A', d.piNum v) := by
  classical
  have hℓ : ∀ v : Fin d.n, 0 ≤ d.ellReal v := fun v =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have heD_Rpos : (0 : ℝ) < (d.ellDen : ℝ) := by
    exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen)
  have h96 : (d.ellDen : ℝ) / (2 * ((48 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 1 / 96 := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  unfold peelPair; dsimp only
  rw [henv.n_eq, henv.ellDen_eq]
  have hcl1 : ∀ v : Fin d.n, (fsCloneMask (d.n, S1Mask)).getD v.val 0 = 1 ↔ v ∈ S1 := fun v => by
    rw [fsCloneMask_getD d.n S1Mask v.val v.isLt]; exact hS1 v
  have hcl2 : ∀ v : Fin d.n, (fsCloneMask (d.n, S2Mask)).getD v.val 0 = 1 ↔ v ∈ S2 := fun v => by
    rw [fsCloneMask_getD d.n S2Mask v.val v.isLt]; exact hS2 v
  have hb1 : ∀ v : Fin d.n,
      (fsDistMask ((d.n, 48, d.ellDen), msDijkstra (env, (1, fsCloneMask (d.n, S1Mask))))).getD v.val 0 = 1 ↔
        v ∈ truncBall Γ d.ellReal (1 / 48) S1 (1 / 96) := fun v => by
    have h := fsDistMask_truncBall_iff hd hbi henv hcl1 48 d.ellDen (by omega) (by omega) v
    rwa [h96] at h
  have hb2 : ∀ v : Fin d.n,
      (fsDistMask ((d.n, 48, d.ellDen), msDijkstra (env, (1, fsCloneMask (d.n, S2Mask))))).getD v.val 0 = 1 ↔
        v ∈ truncBall Γ d.ellReal (1 / 48) S2 (1 / 96) := fun v => by
    have h := fsDistMask_truncBall_iff hd hbi henv hcl2 48 d.ellDen (by omega) (by omega) v
    rwa [h96] at h
  have hbw1 : ∀ v : Fin d.n,
      (fsMaskOp ((d.n, 0),
        (fsDistMask ((d.n, 48, d.ellDen), msDijkstra (env, (1, fsCloneMask (d.n, S1Mask)))),
         WMask))).getD v.val 0 = 1 ↔
        v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S1 (1 / 96) := fun v => by
    rw [fsMaskOp_getD_inter d.n _ _ v.val v.isLt, Finset.mem_inter, ← hb1 v, ← hW v]
    by_cases hc : (fsDistMask ((d.n, 48, d.ellDen),
        msDijkstra (env, (1, fsCloneMask (d.n, S1Mask))))).getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
    · rw [if_pos hc]; exact ⟨fun _ => ⟨hc.2, hc.1⟩, fun _ => rfl⟩
    · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd ⟨h.2, h.1⟩ hc⟩
  have hbw2 : ∀ v : Fin d.n,
      (fsMaskOp ((d.n, 0),
        (fsDistMask ((d.n, 48, d.ellDen), msDijkstra (env, (1, fsCloneMask (d.n, S2Mask)))),
         WMask))).getD v.val 0 = 1 ↔
        v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S2 (1 / 96) := fun v => by
    rw [fsMaskOp_getD_inter d.n _ _ v.val v.isLt, Finset.mem_inter, ← hb2 v, ← hW v]
    by_cases hc : (fsDistMask ((d.n, 48, d.ellDen),
        msDijkstra (env, (1, fsCloneMask (d.n, S2Mask))))).getD v.val 0 = 1 ∧ WMask.getD v.val 0 = 1
    · rw [if_pos hc]; exact ⟨fun _ => ⟨hc.2, hc.1⟩, fun _ => rfl⟩
    · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd ⟨h.2, h.1⟩ hc⟩
  set m1 := fsMaskMassFn (d.n, fsMaskOp ((d.n, 0),
    (fsDistMask ((d.n, 48, d.ellDen), msDijkstra (env, (1, fsCloneMask (d.n, S1Mask)))), WMask)),
    env.2.2.2.2.1)
  set m2 := fsMaskMassFn (d.n, fsMaskOp ((d.n, 0),
    (fsDistMask ((d.n, 48, d.ellDen), msDijkstra (env, (1, fsCloneMask (d.n, S2Mask)))), WMask)),
    env.2.2.2.2.1)
  have hm1_eq : m1 = ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S1 (1 / 96), d.piNum v :=
    fsMaskMass_finset_eq henv _ _ hbw1
  have hm2_eq : m2 = ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S2 (1 / 96), d.piNum v :=
    fsMaskMass_finset_eq henv _ _ hbw2
  have hdisjB : Disjoint (W ∩ truncBall Γ d.ellReal (1 / 48) S1 (1 / 96))
      (W ∩ truncBall Γ d.ellReal (1 / 48) S2 (1 / 96)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨u, hu, huz, hduz⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz1).2).2
    obtain ⟨v, hv, hvz, hdvz⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz2).2).2
    have htri := vertexDist_triangle (truncGraph Γ d.ellReal (1 / 48)) hℓ huz hvz.symm
    rw [vertexDist_symm (truncGraph Γ d.ellReal (1 / 48)) d.ellReal z v] at htri
    have hgt := hSfar u hu v hv (huz.trans hvz.symm)
    linarith
  have hm_sum_le : m1 + m2 ≤ ∑ v ∈ W, d.piNum v := by
    rw [hm1_eq, hm2_eq, ← Finset.sum_union hdisjB]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  set chosenS := if m1 ≤ m2 then W ∩ S1 else W ∩ S2
  have hch_mask : ∀ v : Fin d.n,
      ((List.range d.n).map (peelPickWord ((d.n, m1, m2), (WMask, S1Mask, S2Mask)))).getD v.val 0 = 1 ↔
        v ∈ chosenS := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    unfold peelPickWord; dsimp only [chosenS]
    by_cases h12 : m1 ≤ m2
    · rw [if_pos h12, if_pos h12, Finset.mem_inter, ← hW v, ← hS1 v]
      by_cases hc : WMask.getD v.val 0 = 1 ∧ S1Mask.getD v.val 0 = 1
      · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
      · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
    · rw [if_neg h12, if_neg h12, Finset.mem_inter, ← hW v, ← hS2 v]
      by_cases hc : WMask.getD v.val 0 = 1 ∧ S2Mask.getD v.val 0 = 1
      · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
      · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
  have hch_sub : chosenS ⊆ W := by dsimp only [chosenS]; split_ifs <;> exact Finset.inter_subset_left
  have hch_heavy : d.piTotal < 8 * M' * ∑ v ∈ chosenS, d.piNum v := by
    dsimp only [chosenS]; split_ifs
    · rw [Finset.inter_comm]; exact hS1_heavy
    · rw [Finset.inter_comm]; exact hS2_heavy
  have hch_half : 2 * ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) chosenS (1 / 96), d.piNum v ≤
      ∑ v ∈ W, d.piNum v := by
    dsimp only [chosenS]
    by_cases h12 : m1 ≤ m2
    · rw [if_pos h12]
      have hsub : W ∩ truncBall Γ d.ellReal (1 / 48) (W ∩ S1) (1 / 96) ⊆
          W ∩ truncBall Γ d.ellReal (1 / 48) S1 (1 / 96) := by
        intro v hv
        obtain ⟨hvW, hvB⟩ := Finset.mem_inter.mp hv
        obtain ⟨s, hs, hr, hd'⟩ := (Finset.mem_filter.mp hvB).2
        exact Finset.mem_inter.mpr ⟨hvW,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, (Finset.mem_inter.mp hs).2, hr, hd'⟩⟩⟩
      have hle := Finset.sum_le_sum_of_subset (f := d.piNum) hsub
      rw [← hm1_eq] at hle; omega
    · rw [if_neg h12]
      have hsub : W ∩ truncBall Γ d.ellReal (1 / 48) (W ∩ S2) (1 / 96) ⊆
          W ∩ truncBall Γ d.ellReal (1 / 48) S2 (1 / 96) := by
        intro v hv
        obtain ⟨hvW, hvB⟩ := Finset.mem_inter.mp hv
        obtain ⟨s, hs, hr, hd'⟩ := (Finset.mem_filter.mp hvB).2
        exact Finset.mem_inter.mpr ⟨hvW,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, (Finset.mem_inter.mp hs).2, hr, hd'⟩⟩⟩
      have hle := Finset.sum_le_sum_of_subset (f := d.piNum) hsub
      rw [← hm2_eq] at hle; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    peelSeed_spec hd hbi henv hM' hJ_eq hch_mask hA hW hdisj hfar hbal hch_sub hch_heavy hch_half
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  have hmul : 8 * M' * (∑ v ∈ A, d.piNum v + ∑ v ∈ chosenS, d.piNum v) ≤
      8 * M' * ∑ v ∈ Finset.univ.filter (fun v : Fin d.n =>
        (peelSeed (env, (J, ((List.range d.n).map (peelPickWord ((d.n, m1, m2), (WMask, S1Mask, S2Mask))),
          AMask, WMask)))).2.1.getD v.val 0 = 1), d.piNum v :=
    Nat.mul_le_mul_left (8 * M') h11
  rw [Nat.mul_add] at hmul
  omega

/-! ### 4.4 Compiled Persistent `FarSets(M')` (`farSetsKeepReg`) -/

/-- `O(n)` scan finding the first vertex `v < n` with `Y[v] = 1 ∧ W[v] = 1 ∧ cov[v] = 0`. -/
private abbrev FindUncovState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
-- `((rem, v, found, vnew), (YMask, WMask, covMask))`
private def findUncovRem (s : FindUncovState) : ℕ := s.1.1
private def findUncovFlag (s : FindUncovState) : ℕ := s.1.2.2.1
private def findUncovStep (s : FindUncovState) : FindUncovState :=
  let rem := s.1.1; let v := s.1.2.1; let found := s.1.2.2.1; let vnew := s.1.2.2.2
  let Y := s.2.1; let W := s.2.2.1; let cov := s.2.2.2
  if Y.getD v 0 = 1 ∧ W.getD v 0 = 1 ∧ cov.getD v 0 = 0 then
    ((rem - 1, v + 1, 1, v), (Y, W, cov))
  else
    ((rem - 1, v + 1, found, vnew), (Y, W, cov))

private noncomputable def findUncovStepReg : VerifiedRegion findUncovStep :=
  verified_action(findUncovStep)
private noncomputable def findUncovProbe : CheckedProbe (Countdown.more findUncovRem findUncovFlag) :=
  compile_checked_probe(Countdown.more findUncovRem findUncovFlag)
private def findUncovBound : IterationBound (Kernel.call findUncovStep findUncovStepReg.plan.cost) where
  cap := fsLinEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
    SizeOK (m + 2) s.1.2.2.1 ∧ SizeOK (m + k) s.1.2.2.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h1222.widen (by omega), h2⟩
  step := by
    intro m k s y j ⟨hm, hrem, hv, hf, hvn, h2⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hr := SizeOK.nat_iff.mp hrem; have hvv := SizeOK.nat_iff.mp hv
    unfold findUncovStep; dsimp only
    split_ifs
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), h2⟩
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hf, hvn.widen (by omega), h2⟩
  fits := by
    intro m k s _ ⟨hm, hrem, hv, hf, hvn, h2⟩
    change SizeOK (5 * m + 4 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hf.widen (by omega), hvn.widen (by omega)⟩⟩⟩,
       h2.widen (by omega)⟩
private instance : Growth findUncovRem := by unfold findUncovRem; infer_instance
private noncomputable def findUncovLoopReg :
    VerifiedRegion (Countdown.output findUncovRem findUncovFlag findUncovStep) :=
  VerifiedRegion.countdown findUncovRem findUncovFlag findUncovStep findUncovStepReg findUncovProbe
    (fun s _ => by unfold findUncovRem findUncovStep; dsimp only; split_ifs <;> rfl) findUncovBound

private def fsFindUncov (p : ℕ × (List ℕ × List ℕ × List ℕ)) : ℕ × ℕ :=
  let fin := Countdown.output findUncovRem findUncovFlag findUncovStep ((p.1, 0, 0, 0), p.2)
  (fin.1.2.2.1, fin.1.2.2.2)

private noncomputable def fsFindUncovKeepReg :
    VerifiedRegion (fun p : ℕ × (List ℕ × List ℕ × List ℕ) => (fsFindUncov p, p.2)) :=
  ((verified_moving_action (fun p : ℕ × (List ℕ × List ℕ × List ℕ) =>
      (((p.1, 0, 0, 0), p.2) : FindUncovState)))
    |>.thenDo findUncovLoopReg
    |>.thenDo (verified_moving_action (fun fin : FindUncovState =>
      ((fin.1.2.2.1, fin.1.2.2.2), fin.2)))).congr (fun p => by
    have hstep_pres : ∀ s : FindUncovState, (findUncovStep s).2 = s.2 := fun s => by
      unfold findUncovStep; dsimp only; split_ifs <;> rfl
    have hpres : ∀ t (s : FindUncovState),
        (Countdown.run findUncovFlag findUncovStep t s).2 = s.2 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro s; simp only [Countdown.run]; split_ifs
        · exact (ih (findUncovStep s)).trans (hstep_pres s)
        · rfl
    unfold fsFindUncov Countdown.output findUncovRem; dsimp only
    exact Prod.ext rfl (hpres _ _))

private theorem fsFindUncovKeepReg_cost (p : ℕ × (List ℕ × List ℕ × List ℕ)) :
    fsFindUncovKeepReg.plan.cost p ≤ 3 * p.1 + 3 := by
  dsimp only [fsFindUncovKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  have h : findUncovLoopReg.plan.cost ((p.1, 0, 0, 0), p.2) ≤ 3 * p.1 + 1 :=
    countdown_charge_le_const_one findUncovFlag findUncovStep p.1 _
  omega

private theorem fsFindUncov_spec (n : ℕ) (YMask WMask covMask : List ℕ) :
    let res := fsFindUncov (n, (YMask, WMask, covMask))
    res.1 ≤ 1 ∧
    (res.1 = 1 → res.2 < n ∧ YMask.getD res.2 0 = 1 ∧ WMask.getD res.2 0 = 1 ∧ covMask.getD res.2 0 = 0) ∧
    (res.1 = 0 → ∀ v < n, ¬(YMask.getD v 0 = 1 ∧ WMask.getD v 0 = 1 ∧ covMask.getD v 0 = 0)) := by
  have hrun : ∀ t v0, v0 + t = n →
      let fin := Countdown.run findUncovFlag findUncovStep t ((t, v0, 0, 0), (YMask, WMask, covMask))
      fin.1.2.2.1 ≤ 1 ∧
      (fin.1.2.2.1 = 1 → v0 ≤ fin.1.2.2.2 ∧ fin.1.2.2.2 < n ∧
        YMask.getD fin.1.2.2.2 0 = 1 ∧ WMask.getD fin.1.2.2.2 0 = 1 ∧ covMask.getD fin.1.2.2.2 0 = 0) ∧
      (fin.1.2.2.1 = 0 → ∀ v, v0 ≤ v → v < n →
        ¬(YMask.getD v 0 = 1 ∧ WMask.getD v 0 = 1 ∧ covMask.getD v 0 = 0)) := by
    intro t
    induction t with
    | zero =>
      intro v0 hv0; simp only [Countdown.run]
      exact ⟨Nat.zero_le 1, fun h => by omega, fun _ v h1 h2 => by omega⟩
    | succ t ih =>
      intro v0 hv0
      simp only [Countdown.run, findUncovFlag, if_true]
      by_cases hc : YMask.getD v0 0 = 1 ∧ WMask.getD v0 0 = 1 ∧ covMask.getD v0 0 = 0
      · have hstep : findUncovStep ((t + 1, v0, 0, 0), (YMask, WMask, covMask)) =
            ((t, v0 + 1, 1, v0), (YMask, WMask, covMask)) := by
          unfold findUncovStep; dsimp only; rw [if_pos hc, Nat.add_sub_cancel]
        rw [hstep]
        have hstop : ∀ k (s : FindUncovState), s.1.2.2.1 = 1 →
            Countdown.run findUncovFlag findUncovStep k s = s := by
          intro k; induction k with
          | zero => intro _ _; rfl
          | succ k _ => intro s hs; simp only [Countdown.run, findUncovFlag, hs]; rfl
        rw [hstop t ((t, v0 + 1, 1, v0), (YMask, WMask, covMask)) rfl]
        dsimp only
        exact ⟨le_rfl, fun _ => ⟨le_rfl, by omega, hc⟩, fun h => by omega⟩
      · have hstep : findUncovStep ((t + 1, v0, 0, 0), (YMask, WMask, covMask)) =
            ((t, v0 + 1, 0, 0), (YMask, WMask, covMask)) := by
          unfold findUncovStep; dsimp only; rw [if_neg hc, Nat.add_sub_cancel]
        rw [hstep]
        obtain ⟨h01, h1, h0⟩ := ih (v0 + 1) (by omega)
        refine ⟨h01, fun hf1 => ?_, fun hf0 v hv1 hv2 => ?_⟩
        · obtain ⟨ha, hb, hc'⟩ := h1 hf1; exact ⟨by omega, hb, hc'⟩
        · by_cases hvv : v = v0
          · subst hvv; exact hc
          · exact h0 hf0 v (by omega) hv2
  unfold fsFindUncov Countdown.output findUncovRem; dsimp only
  obtain ⟨h01, h1, h0⟩ := hrun n 0 (by omega)
  exact ⟨h01, fun hf1 => (h1 hf1).2, fun hf0 v hv => h0 hf0 v (Nat.zero_le v) hv⟩

/-- Persistent state for `FarSets(M')`:
`(((rem, status, outQ), (i, j, M', J)), (env, (AMask, WMask, YMask, covMask)))`. -/
private abbrev FarSetsState :=
  ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ × List ℕ))

-- Sub-branch predicates for `fsStepLoop2Reg`
private abbrev FSL2Mid1 := (ℕ × ℕ) × FarSetsState
private def fsL2FoundPred (z : FSL2Mid1) : Prop := z.1.1 = 0
private instance : DecidablePred fsL2FoundPred := fun z => by unfold fsL2FoundPred; infer_instance
private noncomputable def fsL2FoundProbe : CheckedProbe fsL2FoundPred :=
  compile_checked_probe(fsL2FoundPred)

private abbrev FSL2Mid2 := (ℕ × ℕ) × (List ℕ × FarSetsState) -- `((m12, vnew), (distV, s))`
private def fsL2BallPred (z : FSL2Mid2) : Prop := z.2.2.2.1.1.2.2.2.1 ≤ 4 * z.1.1
private instance : DecidablePred fsL2BallPred := fun z => by unfold fsL2BallPred; infer_instance
private noncomputable def fsL2BallProbe : CheckedProbe fsL2BallPred :=
  compile_checked_probe(fsL2BallPred)

private abbrev FSL2Mid3 := ℕ × (List ℕ × List ℕ × FarSetsState) -- `(m11, (S, b11, s))`
private def fsL2SeedPred (z : FSL2Mid3) : Prop := z.2.2.2.2.1.1.2.2.2.1 < 8 * z.2.2.2.1.2.2.2.1 * z.1
private instance : DecidablePred fsL2SeedPred := fun z => by unfold fsL2SeedPred; infer_instance
private noncomputable def fsL2SeedProbe : CheckedProbe fsL2SeedPred :=
  compile_checked_probe(fsL2SeedPred)

private def fsL2B3Fn (z : FSL2Mid3) : FarSetsState :=
  let m11 := z.1; let S := z.2.1; let b11 := z.2.2.1; let s := z.2.2.2
  if s.2.1.1.2.2.2.1 < 8 * s.1.2.2.2.1 * m11 then
    let (_, (A', W')) := peelSeed (s.2.1, (s.1.2.2.2.2, (S, s.2.2.1, s.2.2.2.1)))
    (((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2)))
  else
    let cov' := fsMaskOp ((s.2.1.1.1, 2), (s.2.2.2.2.2, b11))
    (((s.1.1.1 - 1, 0, 0), (s.1.2.1, s.1.2.2.1 + 1, s.1.2.2.2.1, s.1.2.2.2.2)),
     (s.2.1, (s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, cov')))

private noncomputable def fsL2B3Reg : VerifiedRegion fsL2B3Fn :=
  let rYes : VerifiedRegion (fun z : FSL2Mid3 =>
      let S := z.2.1; let s := z.2.2.2
      let (_, (A', W')) := peelSeed (s.2.1, (s.1.2.2.2.2, (S, s.2.2.1, s.2.2.2.1)))
      ((((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2))) : FarSetsState)) :=
    ((verified_moving_action (fun z : FSL2Mid3 =>
        let S := z.2.1; let s := z.2.2.2
        (((s.2.1, (s.1.2.2.2.2, (S, s.2.2.1, s.2.2.2.1))) : PeelSeedIn),
         ((s.1.1.1, s.1.2), (s.2.2.2.2.1, s.2.2.2.2.2)))))
      |>.thenDo (peelSeedKeepReg.first ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun w : (FSGraphEnv × (List ℕ × List ℕ)) × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)) =>
          (((w.2.1.1 - 1, 0, 0), w.2.1.2), (w.1.1, (w.1.2.1, w.1.2.2, w.2.2.1, w.2.2.2)))))).congr
      (fun _ => rfl)
  let rNo : VerifiedRegion (fun z : FSL2Mid3 =>
      let b11 := z.2.2.1; let s := z.2.2.2
      let cov' := fsMaskOp ((s.2.1.1.1, 2), (s.2.2.2.2.2, b11))
      ((((s.1.1.1 - 1, 0, 0), (s.1.2.1, s.1.2.2.1 + 1, s.1.2.2.2.1, s.1.2.2.2.2)),
        (s.2.1, (s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, cov'))) : FarSetsState)) :=
    ((verified_moving_action (fun z : FSL2Mid3 =>
        let b11 := z.2.2.1; let s := z.2.2.2
        (((s.2.1.1.1, 2), (s.2.2.2.2.2, b11)),
         ((s.1.1.1, s.1.2), (s.2.1, (s.2.2.1, s.2.2.2.1, s.2.2.2.2.1))))))
      |>.thenDo (fsMaskOpReg.first ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))))
      |>.thenDo (verified_moving_action
        (fun w : List ℕ × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))) =>
          let cov' := w.1; let sc := w.2.1.2
          (((w.2.1.1 - 1, 0, 0), (sc.1, sc.2.1 + 1, sc.2.2.1, sc.2.2.2)),
           (w.2.2.1, (w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2, cov')))))).congr (fun _ => rfl)
  (VerifiedRegion.branch fsL2SeedPred fsL2SeedProbe rYes rNo).congr (fun _ => rfl)

private def fsL2B2Fn (z : FSL2Mid2) : FarSetsState :=
  let m12 := z.1.1; let vnew := z.1.2; let distV := z.2.1; let s := z.2.2
  if s.2.1.1.2.2.2.1 ≤ 4 * m12 then
    (((s.1.1.1 - 1, 1, vnew), s.1.2), s.2)
  else
    let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
    let b11 := fsDistMask ((n, 24, 11 * ellDen), distV)
    let S := fsMaskOp ((n, 0), (s.2.2.2.1, b11))
    let m11 := fsMaskMassFn (n, S, piNum)
    fsL2B3Fn (m11, (S, b11, s))

private noncomputable def fsL2B2Reg : VerifiedRegion fsL2B2Fn :=
  let rYes : VerifiedRegion (fun z : FSL2Mid2 =>
      ((((z.2.2.1.1.1 - 1, 1, z.1.2), z.2.2.1.2), z.2.2.2) : FarSetsState)) :=
    verified_moving_action (fun z : FSL2Mid2 => (((z.2.2.1.1.1 - 1, 1, z.1.2), z.2.2.1.2), z.2.2.2))
  let rNo : VerifiedRegion (fun z : FSL2Mid2 =>
      let distV := z.2.1; let s := z.2.2
      let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
      let b11 := fsDistMask ((n, 24, 11 * ellDen), distV)
      let S := fsMaskOp ((n, 0), (s.2.2.2.1, b11))
      let m11 := fsMaskMassFn (n, S, piNum)
      fsL2B3Fn (m11, (S, b11, s))) :=
    ((verified_moving_action (fun z : FSL2Mid2 =>
        (((z.2.2.2.1.1.1, 24, 11 * z.2.2.2.1.1.2.2.1), z.2.1), z.2.2)))
      |>.thenDo (fsDistMaskReg.first FarSetsState)
      |>.thenDo (verified_moving_action (fun w : List ℕ × FarSetsState =>
        let b11 := w.1; let s := w.2
        (((s.2.1.1.1, 0), (s.2.2.2.1, b11)),
         (s.1, (s.2.1, (s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2))))))
      |>.thenDo (fsMaskOpFillReg.first
        (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))))
      |>.thenDo (verified_moving_action
        (fun w : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
            (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))) =>
          let W := w.1.1.2.1; let b11 := w.1.1.2.2; let S := w.1.2; let env := w.2.2.1
          ((env.1.1, S, env.2.2.2.2.1),
           (b11, (w.2.1, ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
             (w.2.2.2.1, W, w.2.2.2.2.1, w.2.2.2.2.2)))))))
      |>.thenDo (fsMaskMassKeepReg.first
        (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
            (List ℕ × List ℕ × List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun w : (ℕ × (List ℕ × List ℕ)) ×
            (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
              (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
                (List ℕ × List ℕ × List ℕ × List ℕ)))) =>
          let m11 := w.1.1; let S := w.1.2.1; let piNum := w.1.2.2
          let b11 := w.2.1; let sc := w.2.2.1; let e := w.2.2.2.1; let ms := w.2.2.2.2
          let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
          ((m11, (S, b11, ((sc, (env, ms)) : FarSetsState))) : FSL2Mid3)))
      |>.thenDo fsL2B3Reg).congr (fun _ => rfl)
  (VerifiedRegion.branch fsL2BallPred fsL2BallProbe rYes rNo).congr (fun _ => rfl)

/-- Loop 2 step (`i = M', j < M'`): find uncovered `vnew ∈ (Y ∩ W) \ cov`, check heavy ball
or heavy seed, otherwise add `B'(vnew, 11ρ)` to `cov` and increment `j`. -/
private def fsStepLoop2 (s : FarSetsState) : FarSetsState :=
  let rem := s.1.1.1; let env := s.2.1
  let n := env.1.1; let ellDen := env.1.2.2.1; let piNum := env.2.2.2.2.1
  let (found, vnew) := fsFindUncov (n, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))
  if found = 0 then
    (((rem - 1, 3, 0), s.1.2), s.2)
  else
    let distV := msDijkstra (env, (1, fsSingleMask (n, vnew)))
    let m12 := fsMaskMassFn (n, fsDistMask ((n, 2, ellDen), distV), piNum)
    fsL2B2Fn ((m12, vnew), (distV, s))

private noncomputable def fsStepLoop2Reg : VerifiedRegion fsStepLoop2 :=
  let rYes : VerifiedRegion (fun z : FSL2Mid1 =>
      ((((z.2.1.1.1 - 1, 3, 0), z.2.1.2), z.2.2) : FarSetsState)) :=
    verified_moving_action (fun z : FSL2Mid1 => (((z.2.1.1.1 - 1, 3, 0), z.2.1.2), z.2.2))
  let rNo : VerifiedRegion (fun z : FSL2Mid1 =>
      let vnew := z.1.2; let s := z.2
      let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
      let distV := msDijkstra (s.2.1, (1, fsSingleMask (n, vnew)))
      let m12 := fsMaskMassFn (n, fsDistMask ((n, 2, ellDen), distV), piNum)
      fsL2B2Fn ((m12, vnew), (distV, s))) :=
    ((verified_moving_action (fun z : FSL2Mid1 => ((z.2.2.1.1.1, z.1.2), (z.1.2, z.2))))
      |>.thenDo (fsSingleMaskReg.first (ℕ × FarSetsState))
      |>.thenDo (verified_moving_action (fun w : List ℕ × (ℕ × FarSetsState) =>
        ((w.2.2.2.1, (1, w.1)), (w.2.1, (w.2.2.1, w.2.2.2.2)))))
      |>.thenDo (msDijkstraKeepReg.first
        (ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ × List ℕ))))
      |>.thenDo (verified_moving_action
        (fun w : (FSGraphEnv × List ℕ) ×
            (ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ × List ℕ))) =>
          (((w.1.1.1.1, 2, w.1.1.1.2.2.1), w.1.2), (w.2.1, ((w.2.2.1, (w.1.1, w.2.2.2)) : FarSetsState)))))
      |>.thenDo (fsDistMaskFillReg.first (ℕ × FarSetsState))
      |>.thenDo (verified_moving_action
        (fun w : (((ℕ × ℕ × ℕ) × List ℕ) × List ℕ) × (ℕ × FarSetsState) =>
          let distV := w.1.1.2; let b12 := w.1.2; let vnew := w.2.1; let s := w.2.2; let env := s.2.1
          ((env.1.1, b12, env.2.2.2.2.1),
           (vnew, distV, (s.1, ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
             s.2.2))))))
      |>.thenDo (fsMaskMassKeepReg.first
        (ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
            (List ℕ × List ℕ × List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun w : (ℕ × (List ℕ × List ℕ)) ×
            (ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
              (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
                (List ℕ × List ℕ × List ℕ × List ℕ)))) =>
          let m12 := w.1.1; let piNum := w.1.2.2
          let vnew := w.2.1; let distV := w.2.2.1; let sc := w.2.2.2.1
          let e := w.2.2.2.2.1; let ms := w.2.2.2.2.2
          let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
          (((m12, vnew), (distV, ((sc, (env, ms)) : FarSetsState))) : FSL2Mid2)))
      |>.thenDo fsL2B2Reg).congr (fun _ => rfl)
  ((verified_moving_action (fun s : FarSetsState =>
      ((s.2.1.1.1, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2)), (s.1, (s.2.1, s.2.2.1)))))
    |>.thenDo (fsFindUncovKeepReg.first (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) ×
          (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × List ℕ)) =>
        ((w.1.1, ((w.2.1, (w.2.2.1, (w.2.2.2, w.1.2.2.1, w.1.2.1, w.1.2.2.2))) : FarSetsState)) : FSL2Mid1)))
    |>.thenDo (VerifiedRegion.branch fsL2FoundPred fsL2FoundProbe rYes rNo)).congr (fun _ => rfl)

private theorem fsL2B3Reg_cost (z : FSL2Mid3) :
    let n := z.2.2.2.2.1.1.1; let m := z.2.2.2.2.1.1.2.1; let J := z.2.2.2.1.2.2.2.2
    fsL2B3Reg.plan.cost z ≤
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 9 * n + 9 * J + 100 := by
  dsimp only [fsL2B3Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  split_ifs
  · have h := peelSeedKeepReg_cost (z.2.2.2.2.1, (z.2.2.2.1.2.2.2.2, (z.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1)))
    dsimp only at h ⊢; omega
  · have h := fsMaskOpReg_cost ((z.2.2.2.2.1.1.1, 2), (z.2.2.2.2.2.2.2.2, z.2.2.1))
    dsimp only at h ⊢; omega

private theorem fsL2B2Reg_cost (z : FSL2Mid2) :
    let n := z.2.2.2.1.1.1; let m := z.2.2.2.1.1.2.1; let J := z.2.2.1.2.2.2.2
    fsL2B2Reg.plan.cost z ≤
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 9 * J + 120 := by
  dsimp only [fsL2B2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  split_ifs
  · omega
  · set n := z.2.2.2.1.1.1
    set b11 := fsDistMask ((n, 24, 11 * z.2.2.2.1.1.2.2.1), z.2.1)
    set b11W := fsMaskOp ((n, 0), (z.2.2.2.2.2.1, b11))
    have h1 := fsDistMaskReg_cost ((n, 24, 11 * z.2.2.2.1.1.2.2.1), z.2.1)
    have h2 : fsMaskOpFillReg.plan.cost ((n, 0), (z.2.2.2.2.2.1, b11)) = 3 * n + 4 := rfl
    have h3 := fsMaskMassKeepReg_cost (n, b11W, z.2.2.2.1.2.2.2.2.1)
    have h4 := fsL2B3Reg_cost (fsMaskMassFn (n, b11W, z.2.2.2.1.2.2.2.2.1), (b11W, b11, z.2.2))
    have hfold : (List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.1, b11))) = b11W := rfl
    have heta : ((z.2.2.1, ((z.2.2.2.1.1, (z.2.2.2.1.2.1, z.2.2.2.1.2.2.1, z.2.2.2.1.2.2.2.1,
        z.2.2.2.1.2.2.2.2.1, z.2.2.2.1.2.2.2.2.2.1, z.2.2.2.1.2.2.2.2.2.2)),
        (z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))) : FarSetsState) = z.2.2 := rfl
    dsimp only at h1 h3 h4 ⊢
    change 1 + (1 + fsDistMaskReg.plan.cost ((n, 24, 11 * z.2.2.2.1.1.2.2.1), z.2.1) + 1 +
      fsMaskOpFillReg.plan.cost ((n, 0), (z.2.2.2.2.2.1, b11)) + 1 +
      fsMaskMassKeepReg.plan.cost (n, (List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.1, b11))),
        z.2.2.2.1.2.2.2.2.1) + 1 +
      fsL2B3Reg.plan.cost (fsMaskMassFn (n, (List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.1, b11))),
        z.2.2.2.1.2.2.2.2.1), ((List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.1, b11))), b11,
        ((z.2.2.1, ((z.2.2.2.1.1, (z.2.2.2.1.2.1, z.2.2.2.1.2.2.1, z.2.2.2.1.2.2.2.1,
          z.2.2.2.1.2.2.2.2.1, z.2.2.2.1.2.2.2.2.2.1, z.2.2.2.1.2.2.2.2.2.2)),
          (z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))) : FarSetsState)))) ≤ _
    rw [h2, hfold, heta]; dsimp only [n] at h1 h3 h4 ⊢; omega

private theorem fsStepLoop2Reg_cost (s : FarSetsState) :
    let n := s.2.1.1.1; let m := s.2.1.1.2.1; let J := s.1.2.2.2.2
    fsStepLoop2Reg.plan.cost s ≤
      14 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 33 * n + 9 * J + 260 := by
  dsimp only [fsStepLoop2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
  set n := s.2.1.1.1; set m := s.2.1.1.2.1; set J := s.1.2.2.2.2
  have hfu := fsFindUncovKeepReg_cost (n, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))
  split_ifs
  · dsimp only at hfu ⊢; omega
  · set vnew := (fsFindUncov (n, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))).2
    set sv := fsSingleMask (n, vnew)
    set distV := msDijkstra (s.2.1, (1, sv))
    set b12 := fsDistMask ((n, 2, s.2.1.1.2.2.1), distV)
    have h1 := fsSingleMaskReg_cost (n, vnew)
    have h2 := msDijkstraKeepReg_cost (s.2.1, (1, sv))
    have h3 : fsDistMaskFillReg.plan.cost ((n, 2, s.2.1.1.2.2.1), distV) = 3 * n + 4 := rfl
    have h4 := fsMaskMassKeepReg_cost (n, b12, s.2.1.2.2.2.2.1)
    have h5 := fsL2B2Reg_cost ((fsMaskMassFn (n, b12, s.2.1.2.2.2.2.1), vnew), (distV, s))
    have hfold : (List.range n).map (fsDistMaskWord ((n, 2, s.2.1.1.2.2.1), distV)) = b12 := rfl
    have heta : ((s.1, ((s.2.1.1, (s.2.1.2.1, s.2.1.2.2.1, s.2.1.2.2.2.1, s.2.1.2.2.2.2.1,
        s.2.1.2.2.2.2.2.1, s.2.1.2.2.2.2.2.2)),
        (s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2))) : FarSetsState) = s := rfl
    dsimp only at hfu h1 h2 h4 h5 ⊢
    change 1 + fsFindUncovKeepReg.plan.cost (n, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2)) + 1 +
      (1 + (1 + fsSingleMaskReg.plan.cost (n, vnew) + 1 + msDijkstraKeepReg.plan.cost (s.2.1, (1, sv)) +
        1 + fsDistMaskFillReg.plan.cost ((n, 2, s.2.1.1.2.2.1), distV) + 1 +
        fsMaskMassKeepReg.plan.cost (n, (List.range n).map (fsDistMaskWord ((n, 2, s.2.1.1.2.2.1), distV)),
          s.2.1.2.2.2.2.1) + 1 +
        fsL2B2Reg.plan.cost ((fsMaskMassFn (n,
          (List.range n).map (fsDistMaskWord ((n, 2, s.2.1.1.2.2.1), distV)), s.2.1.2.2.2.2.1), vnew),
          (distV, ((s.1, ((s.2.1.1, (s.2.1.2.1, s.2.1.2.2.1, s.2.1.2.2.2.1, s.2.1.2.2.2.2.1,
            s.2.1.2.2.2.2.2.1, s.2.1.2.2.2.2.2.2)),
            (s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2))) : FarSetsState))))) ≤ _
    rw [h3, hfold, heta]
    have h14 : 14 * (s.2.1.1.1 + s.2.1.1.2.1 + 1) * (Nat.clog 2 (s.2.1.1.1 + s.2.1.1.2.1 + 2) + 8) =
        2 * (7 * (s.2.1.1.1 + s.2.1.1.2.1 + 1) * (Nat.clog 2 (s.2.1.1.1 + s.2.1.1.2.1 + 2) + 8)) := by ring
    dsimp only [n, m, J] at hfu h1 h2 h4 h5 h14 ⊢; omega

-- Branch types & probes for `fsStepLoop1Reg`
private abbrev FSL1Mid1 := ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × FarSetsState
-- `(compBFS_out, s)`
private def fsL1LightPred (z : FSL1Mid1) : Prop := z.1.1.1 = 0
private instance : DecidablePred fsL1LightPred := fun z => by unfold fsL1LightPred; infer_instance
private noncomputable def fsL1LightProbe : CheckedProbe fsL1LightPred :=
  compile_checked_probe(fsL1LightPred)

private abbrev FSL1Mid2 := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × FarSetsState)
-- `((m12, hi, q, hStart), (distQ, compQ, s))`
private def fsL1BallPred (z : FSL1Mid2) : Prop := z.2.2.2.2.1.1.2.2.2.1 ≤ 4 * z.1.1
private instance : DecidablePred fsL1BallPred := fun z => by unfold fsL1BallPred; infer_instance
private noncomputable def fsL1BallProbe : CheckedProbe fsL1BallPred :=
  compile_checked_probe(fsL1BallPred)

private abbrev FSL1Mid3 := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × FarSetsState)
-- `((m11, hi, hStart), (Sq, compQ, s))`
private def fsL1SeedPred (z : FSL1Mid3) : Prop :=
  z.1.2.1 ≤ 1 ∨ z.2.2.2.2.1.1.2.2.2.1 < 8 * z.2.2.2.1.2.2.2.1 * z.1.1
private instance : DecidablePred fsL1SeedPred := fun z => by unfold fsL1SeedPred; infer_instance
private noncomputable def fsL1SeedProbe : CheckedProbe fsL1SeedPred :=
  compile_checked_probe(fsL1SeedPred)

private abbrev FSL1Mid4 := ℕ × (List ℕ × List ℕ × List ℕ × FarSetsState)
-- `(mR, (B4, B5, R, s))`
private def fsL1RHeavyPred (z : FSL1Mid4) : Prop :=
  z.2.2.2.2.2.1.1.2.2.2.1 < 8 * z.2.2.2.2.1.2.2.2.1 * z.1
private instance : DecidablePred fsL1RHeavyPred := fun z => by unfold fsL1RHeavyPred; infer_instance
private noncomputable def fsL1RHeavyProbe : CheckedProbe fsL1RHeavyPred :=
  compile_checked_probe(fsL1RHeavyPred)

private def fsL1B4Fn (z : FSL1Mid4) : FarSetsState :=
  let mR := z.1; let B4 := z.2.1; let B5 := z.2.2.1; let R := z.2.2.2.1; let s := z.2.2.2.2
  if s.2.1.1.2.2.2.1 < 8 * s.1.2.2.2.1 * mR then
    let (_, (A', W')) := peelPair (s.2.1, (s.1.2.2.2.2, (B4, R, s.2.2.1, s.2.2.2.1)))
    (((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2)))
  else
    let Y' := fsMaskOp ((s.2.1.1.1, 1), (fsMaskOp ((s.2.1.1.1, 0), (s.2.2.2.2.1, B5)), B4))
    (((s.1.1.1 - 1, 0, 0), (s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2)),
     (s.2.1, (s.2.2.1, s.2.2.2.1, Y', s.2.2.2.2.2)))

private noncomputable def fsL1B4Reg : VerifiedRegion fsL1B4Fn :=
  let rYes : VerifiedRegion (fun z : FSL1Mid4 =>
      let B4 := z.2.1; let R := z.2.2.2.1; let s := z.2.2.2.2
      let (_, (A', W')) := peelPair (s.2.1, (s.1.2.2.2.2, (B4, R, s.2.2.1, s.2.2.2.1)))
      ((((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2))) : FarSetsState)) :=
    ((verified_moving_action (fun z : FSL1Mid4 =>
        let B4 := z.2.1; let R := z.2.2.2.1; let s := z.2.2.2.2
        (((s.2.1, (s.1.2.2.2.2, (B4, R, s.2.2.1, s.2.2.2.1))) : PeelPairIn),
         ((s.1.1.1, s.1.2), (s.2.2.2.2.1, s.2.2.2.2.2)))))
      |>.thenDo (peelPairKeepReg.first ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun w : (FSGraphEnv × (List ℕ × List ℕ)) × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)) =>
          (((w.2.1.1 - 1, 0, 0), w.2.1.2), (w.1.1, (w.1.2.1, w.1.2.2, w.2.2.1, w.2.2.2)))))).congr
      (fun z => by
        dsimp only
        have h1 : (peelPair (z.2.2.2.2.2.1, (z.2.2.2.2.1.2.2.2.2,
            (z.2.1, z.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1)))).1 = z.2.2.2.2.2.1 := by
          unfold peelPair peelSeed; rfl
        rw [h1])
  let rNo : VerifiedRegion (fun z : FSL1Mid4 =>
      let B4 := z.2.1; let B5 := z.2.2.1; let s := z.2.2.2.2
      let Y' := fsMaskOp ((s.2.1.1.1, 1), (fsMaskOp ((s.2.1.1.1, 0), (s.2.2.2.2.1, B5)), B4))
      ((((s.1.1.1 - 1, 0, 0), (s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2)),
        (s.2.1, (s.2.2.1, s.2.2.2.1, Y', s.2.2.2.2.2))) : FarSetsState)) :=
    ((verified_moving_action (fun z : FSL1Mid4 =>
        let B4 := z.2.1; let B5 := z.2.2.1; let s := z.2.2.2.2
        (((s.2.1.1.1, 0), (s.2.2.2.2.1, B5)),
         (B4, ((s.1.1.1, s.1.2), (s.2.1, (s.2.2.1, s.2.2.2.1, s.2.2.2.2.2)))))))
      |>.thenDo (fsMaskOpReg.first
        (List ℕ × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun w : List ℕ × (List ℕ × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ)))) =>
          (((w.2.2.2.1.1.1, 1), (w.1, w.2.1)), w.2.2)))
      |>.thenDo (fsMaskOpReg.first ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))))
      |>.thenDo (verified_moving_action
        (fun w : List ℕ × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))) =>
          let Y' := w.1; let sc := w.2.1.2
          (((w.2.1.1 - 1, 0, 0), (sc.1 + 1, sc.2.1, sc.2.2.1, sc.2.2.2)),
           (w.2.2.1, (w.2.2.2.1, w.2.2.2.2.1, Y', w.2.2.2.2.2)))))).congr (fun _ => rfl)
  (VerifiedRegion.branch fsL1RHeavyPred fsL1RHeavyProbe rYes rNo).congr (fun _ => rfl)

private def fsL1B3Fn (z : FSL1Mid3) : FarSetsState :=
  let m11 := z.1.1; let hi := z.1.2.1; let hStart := z.1.2.2
  let Sq := z.2.1; let compQ := z.2.2.1; let s := z.2.2.2
  if hi ≤ 1 ∨ s.2.1.1.2.2.2.1 < 8 * s.1.2.2.2.1 * m11 then
    let (_, (A', W')) := peelSeed (s.2.1, (s.1.2.2.2.2, (Sq, s.2.2.1, s.2.2.2.1)))
    (((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2)))
  else
    let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
    let distX := msDijkstra (s.2.1, (1, fsPrefixMask ((n, hStart, hi), compQ)))
    let B4 := fsDistMask ((n, 6, ellDen), distX)
    let B5 := fsDistMask ((n, 24, 5 * ellDen), distX)
    let R := fsMaskOp ((n, 1), (s.2.2.2.2.1, B5))
    let mR := fsMaskMassFn (n, fsMaskOp ((n, 0), (R, s.2.2.2.1)), piNum)
    fsL1B4Fn (mR, (B4, B5, R, s))

private noncomputable def fsL1B3Reg : VerifiedRegion fsL1B3Fn :=
  let rYes : VerifiedRegion (fun z : FSL1Mid3 =>
      let Sq := z.2.1; let s := z.2.2.2
      let (_, (A', W')) := peelSeed (s.2.1, (s.1.2.2.2.2, (Sq, s.2.2.1, s.2.2.2.1)))
      ((((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2))) : FarSetsState)) :=
    ((verified_moving_action (fun z : FSL1Mid3 =>
        let Sq := z.2.1; let s := z.2.2.2
        (((s.2.1, (s.1.2.2.2.2, (Sq, s.2.2.1, s.2.2.2.1))) : PeelSeedIn),
         ((s.1.1.1, s.1.2), (s.2.2.2.2.1, s.2.2.2.2.2)))))
      |>.thenDo (peelSeedKeepReg.first ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun w : (FSGraphEnv × (List ℕ × List ℕ)) × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)) =>
          (((w.2.1.1 - 1, 0, 0), w.2.1.2), (w.1.1, (w.1.2.1, w.1.2.2, w.2.2.1, w.2.2.2)))))).congr
      (fun _ => rfl)
  let rNo : VerifiedRegion (fun z : FSL1Mid3 =>
      let hi := z.1.2.1; let hStart := z.1.2.2; let compQ := z.2.2.1; let s := z.2.2.2
      let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
      let distX := msDijkstra (s.2.1, (1, fsPrefixMask ((n, hStart, hi), compQ)))
      let B4 := fsDistMask ((n, 6, ellDen), distX)
      let B5 := fsDistMask ((n, 24, 5 * ellDen), distX)
      let R := fsMaskOp ((n, 1), (s.2.2.2.2.1, B5))
      let mR := fsMaskMassFn (n, fsMaskOp ((n, 0), (R, s.2.2.2.1)), piNum)
      fsL1B4Fn (mR, (B4, B5, R, s))) :=
    ((verified_moving_action (fun z : FSL1Mid3 =>
        (((z.2.2.2.2.1.1.1, z.1.2.2, z.1.2.1), z.2.2.1), z.2.2.2)))
      |>.thenDo (fsPrefixMaskReg.first FarSetsState)
      |>.thenDo (verified_moving_action (fun w : List ℕ × FarSetsState =>
        ((w.2.2.1, (1, w.1)), (w.2.1, w.2.2.2))))
      |>.thenDo (msDijkstraKeepReg.first
        (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun w : (FSGraphEnv × List ℕ) ×
            (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ × List ℕ)) =>
          (((w.1.1.1.1, 6, w.1.1.1.2.2.1), w.1.2), ((w.2.1, (w.1.1, w.2.2)) : FarSetsState))))
      |>.thenDo (fsDistMaskFillReg.first FarSetsState)
      |>.thenDo (verified_moving_action
        (fun w : (((ℕ × ℕ × ℕ) × List ℕ) × List ℕ) × FarSetsState =>
          let distX := w.1.1.2; let B4 := w.1.2; let s := w.2
          (((s.2.1.1.1, 24, 5 * s.2.1.1.2.2.1), distX), (B4, s))))
      |>.thenDo (fsDistMaskReg.first (List ℕ × FarSetsState))
      |>.thenDo (verified_moving_action
        (fun w : List ℕ × (List ℕ × FarSetsState) =>
          let B5 := w.1; let B4 := w.2.1; let s := w.2.2
          (((s.2.1.1.1, 1), (s.2.2.2.2.1, B5)),
           (B4, (s.1, (s.2.1, (s.2.2.1, s.2.2.2.1, s.2.2.2.2.2)))))))
      |>.thenDo (fsMaskOpFillReg.first
        (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun w : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
            (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ)))) =>
          let Y := w.1.1.2.1; let B5 := w.1.1.2.2; let R := w.1.2
          let B4 := w.2.1; let sc := w.2.2.1; let env := w.2.2.2.1
          let A := w.2.2.2.2.1; let W := w.2.2.2.2.2.1; let cov := w.2.2.2.2.2.2
          (((env.1.1, 0), (R, W)), (B4, B5, (sc, (env, (A, Y, cov)))))))
      |>.thenDo (fsMaskOpFillReg.first
        (List ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (FSGraphEnv × (List ℕ × List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun w : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
            (List ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
              (FSGraphEnv × (List ℕ × List ℕ × List ℕ)))) =>
          let R := w.1.1.2.1; let W := w.1.1.2.2; let RW := w.1.2
          let B4 := w.2.1; let B5 := w.2.2.1; let sc := w.2.2.2.1; let env := w.2.2.2.2.1
          let A := w.2.2.2.2.2.1; let Y := w.2.2.2.2.2.2.1; let cov := w.2.2.2.2.2.2.2
          ((env.1.1, RW, env.2.2.2.2.1),
           (B4, B5, R, (sc, ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
             (A, W, Y, cov)))))))
      |>.thenDo (fsMaskMassKeepReg.first
        (List ℕ × List ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
            (List ℕ × List ℕ × List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun w : (ℕ × (List ℕ × List ℕ)) ×
            (List ℕ × List ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
              (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
                (List ℕ × List ℕ × List ℕ × List ℕ)))) =>
          let mR := w.1.1; let piNum := w.1.2.2
          let B4 := w.2.1; let B5 := w.2.2.1; let R := w.2.2.2.1
          let sc := w.2.2.2.2.1; let e := w.2.2.2.2.2.1; let ms := w.2.2.2.2.2.2
          let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
          ((mR, (B4, B5, R, ((sc, (env, ms)) : FarSetsState))) : FSL1Mid4)))
      |>.thenDo fsL1B4Reg).congr (fun _ => rfl)
  (VerifiedRegion.branch fsL1SeedPred fsL1SeedProbe rYes rNo).congr (fun _ => rfl)

private def fsL1B2Fn (z : FSL1Mid2) : FarSetsState :=
  let m12 := z.1.1; let hi := z.1.2.1; let q := z.1.2.2.1; let hStart := z.1.2.2.2
  let distQ := z.2.1; let compQ := z.2.2.1; let s := z.2.2.2
  if s.2.1.1.2.2.2.1 ≤ 4 * m12 then
    (((s.1.1.1 - 1, 1, q), s.1.2), s.2)
  else
    let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
    let Sq := fsMaskOp ((n, 0), (s.2.2.2.1, fsDistMask ((n, 24, 11 * ellDen), distQ)))
    let m11 := fsMaskMassFn (n, Sq, piNum)
    fsL1B3Fn ((m11, hi, hStart), (Sq, compQ, s))

private noncomputable def fsL1B2Reg : VerifiedRegion fsL1B2Fn :=
  let rYes : VerifiedRegion (fun z : FSL1Mid2 =>
      ((((z.2.2.2.1.1.1 - 1, 1, z.1.2.2.1), z.2.2.2.1.2), z.2.2.2.2) : FarSetsState)) :=
    verified_moving_action (fun z : FSL1Mid2 =>
      (((z.2.2.2.1.1.1 - 1, 1, z.1.2.2.1), z.2.2.2.1.2), z.2.2.2.2))
  let rNo : VerifiedRegion (fun z : FSL1Mid2 =>
      let hi := z.1.2.1; let hStart := z.1.2.2.2; let distQ := z.2.1; let compQ := z.2.2.1; let s := z.2.2.2
      let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
      let Sq := fsMaskOp ((n, 0), (s.2.2.2.1, fsDistMask ((n, 24, 11 * ellDen), distQ)))
      let m11 := fsMaskMassFn (n, Sq, piNum)
      fsL1B3Fn ((m11, hi, hStart), (Sq, compQ, s))) :=
    ((verified_moving_action (fun z : FSL1Mid2 =>
        (((z.2.2.2.2.1.1.1, 24, 11 * z.2.2.2.2.1.1.2.2.1), z.2.1),
         ((z.1.2.1, z.1.2.2.2), (z.2.2.1, z.2.2.2)))))
      |>.thenDo (fsDistMaskReg.first ((ℕ × ℕ) × (List ℕ × FarSetsState)))
      |>.thenDo (verified_moving_action
        (fun w : List ℕ × ((ℕ × ℕ) × (List ℕ × FarSetsState)) =>
          let b11 := w.1; let s := w.2.2.2
          (((s.2.1.1.1, 0), (s.2.2.2.1, b11)),
           (w.2.1, (w.2.2.1, (s.1, (s.2.1, (s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2))))))))
      |>.thenDo (fsMaskOpFillReg.first
        ((ℕ × ℕ) × (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (FSGraphEnv × (List ℕ × List ℕ × List ℕ))))))
      |>.thenDo (verified_moving_action
        (fun w : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
            ((ℕ × ℕ) × (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
              (FSGraphEnv × (List ℕ × List ℕ × List ℕ))))) =>
          let W := w.1.1.2.1; let Sq := w.1.2
          let hiS := w.2.1; let compQ := w.2.2.1; let sc := w.2.2.2.1
          let env := w.2.2.2.2.1; let A := w.2.2.2.2.2.1
          let Y := w.2.2.2.2.2.2.1; let cov := w.2.2.2.2.2.2.2
          ((env.1.1, Sq, env.2.2.2.2.1),
           (hiS, (compQ, (sc, ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
             (A, W, Y, cov))))))))
      |>.thenDo (fsMaskMassKeepReg.first
        ((ℕ × ℕ) × (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
            (List ℕ × List ℕ × List ℕ × List ℕ))))))
      |>.thenDo (verified_moving_action
        (fun w : (ℕ × (List ℕ × List ℕ)) ×
            ((ℕ × ℕ) × (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
              (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
                (List ℕ × List ℕ × List ℕ × List ℕ))))) =>
          let m11 := w.1.1; let Sq := w.1.2.1; let piNum := w.1.2.2
          let hi := w.2.1.1; let hStart := w.2.1.2; let compQ := w.2.2.1
          let sc := w.2.2.2.1; let e := w.2.2.2.2.1; let ms := w.2.2.2.2.2
          let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
          (((m11, hi, hStart), (Sq, compQ, ((sc, (env, ms)) : FarSetsState))) : FSL1Mid3)))
      |>.thenDo fsL1B3Reg).congr (fun _ => rfl)
  (VerifiedRegion.branch fsL1BallPred fsL1BallProbe rYes rNo).congr (fun _ => rfl)

private def fsL1B1PrepFn (z : FSL1Mid1) : FSL1Mid2 :=
  let hStart := z.1.1.2.1; let hEnd := z.1.1.2.2; let compQ := z.1.2.1; let s := z.2
  let n := s.2.1.1.1; let ellDen := s.2.1.1.2.2.1; let piNum := s.2.1.2.2.2.2.1
  let (hi, q) := prefixBSearch (s.2.1, ((s.1.2.2.2.1, hStart, hEnd), (compQ, s.2.2.2.1)))
  let distQ := msDijkstra (s.2.1, (1, fsSingleMask (n, q)))
  let m12 := fsMaskMassFn (n, fsDistMask ((n, 2, ellDen), distQ), piNum)
  ((m12, hi, q, hStart), (distQ, compQ, s))

private noncomputable def fsL1B1PrepReg : VerifiedRegion fsL1B1PrepFn :=
  ((verified_moving_action (fun z : FSL1Mid1 =>
      let s := z.2
      (((s.2.1, ((s.1.2.2.2.1, z.1.1.2.1, z.1.1.2.2), (z.1.2.1, s.2.2.2.1))) : PBSearchIn),
       (z.1.1.2.1, (s.1, (s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2))))))
    |>.thenDo (prefixBSearchKeepReg.first
      (ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun w : ((FSGraphEnv × List ℕ × List ℕ) × (ℕ × ℕ)) ×
          (ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ))) =>
        let env := w.1.1.1; let compQ := w.1.1.2.1; let W := w.1.1.2.2
        let hi := w.1.2.1; let q := w.1.2.2; let hStart := w.2.1
        let sc := w.2.2.1; let A := w.2.2.2.1; let Y := w.2.2.2.2.1; let cov := w.2.2.2.2.2
        ((env.1.1, q), ((hi, q, hStart), (compQ, ((sc, (env, (A, W, Y, cov))) : FarSetsState))))))
    |>.thenDo (fsSingleMaskReg.first ((ℕ × ℕ × ℕ) × (List ℕ × FarSetsState)))
    |>.thenDo (verified_moving_action
      (fun w : List ℕ × ((ℕ × ℕ × ℕ) × (List ℕ × FarSetsState)) =>
        let s := w.2.2.2
        ((s.2.1, (1, w.1)), (w.2.1, (w.2.2.1, (s.1, s.2.2))))))
    |>.thenDo (msDijkstraKeepReg.first
      ((ℕ × ℕ × ℕ) × (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
        (List ℕ × List ℕ × List ℕ × List ℕ)))))
    |>.thenDo (verified_moving_action
      (fun w : (FSGraphEnv × List ℕ) ×
          ((ℕ × ℕ × ℕ) × (List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
            (List ℕ × List ℕ × List ℕ × List ℕ)))) =>
        (((w.1.1.1.1, 2, w.1.1.1.2.2.1), w.1.2),
         (w.2.1, (w.2.2.1, ((w.2.2.2.1, (w.1.1, w.2.2.2.2)) : FarSetsState))))))
    |>.thenDo (fsDistMaskFillReg.first ((ℕ × ℕ × ℕ) × (List ℕ × FarSetsState)))
    |>.thenDo (verified_moving_action
      (fun w : (((ℕ × ℕ × ℕ) × List ℕ) × List ℕ) × ((ℕ × ℕ × ℕ) × (List ℕ × FarSetsState)) =>
        let distQ := w.1.1.2; let b12 := w.1.2; let hq := w.2.1; let compQ := w.2.2.1; let s := w.2.2.2
        let env := s.2.1
        ((env.1.1, b12, env.2.2.2.2.1),
         (hq, (distQ, compQ, (s.1, ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1,
           env.2.2.2.2.2.1, env.2.2.2.2.2.2)), s.2.2)))))))
    |>.thenDo (fsMaskMassKeepReg.first
      ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
        (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (List ℕ × List ℕ × List ℕ × List ℕ))))))
    |>.thenDo (verified_moving_action
      (fun w : (ℕ × (List ℕ × List ℕ)) ×
          ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
            (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
              (List ℕ × List ℕ × List ℕ × List ℕ))))) =>
        let m12 := w.1.1; let piNum := w.1.2.2
        let hi := w.2.1.1; let q := w.2.1.2.1; let hStart := w.2.1.2.2
        let distQ := w.2.2.1; let compQ := w.2.2.2.1; let sc := w.2.2.2.2.1
        let e := w.2.2.2.2.2.1; let ms := w.2.2.2.2.2.2
        let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
        (((m12, hi, q, hStart), (distQ, compQ, ((sc, (env, ms)) : FarSetsState))) : FSL1Mid2)))).congr
    (fun _ => rfl)

private def fsL1B1Fn (z : FSL1Mid1) : FarSetsState :=
  fsL1B2Fn (fsL1B1PrepFn z)

private noncomputable def fsL1B1Reg : VerifiedRegion fsL1B1Fn :=
  (fsL1B1PrepReg |>.thenDo fsL1B2Reg).congr (fun _ => rfl)

private def fsStepLoop1PrepFn (s : FarSetsState) : FSL1Mid1 :=
  let env := s.2.1; let n := env.1.1; let ellDen := env.1.2.2.1
  let distU := msDijkstra (env, (1, fsCloneMask (n, s.2.2.2.2.1)))
  let UMask := fsDistMask ((n, 48, ellDen), distU)
  (compBFS (env, (s.1.2.2.2.1, UMask, s.2.2.2.2.1, s.2.2.2.1)), s)

private noncomputable def fsStepLoop1PrepReg : VerifiedRegion fsStepLoop1PrepFn :=
  ((verified_moving_action (fun s : FarSetsState =>
      ((s.2.1.1.1, s.2.2.2.2.1), (s.1, (s.2.1, (s.2.2.1, s.2.2.2.1, s.2.2.2.2.2))))))
    |>.thenDo (fsCloneMaskKeepReg.first
      (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun w : (List ℕ × List ℕ) ×
          (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (FSGraphEnv × (List ℕ × List ℕ × List ℕ))) =>
        ((w.2.2.1, (1, w.1.2)), (w.2.1, (w.2.2.2.1, w.2.2.2.2.1, w.1.1, w.2.2.2.2.2)))))
    |>.thenDo (msDijkstraKeepReg.first
      (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : (FSGraphEnv × List ℕ) ×
          (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ × List ℕ)) =>
        (((w.1.1.1.1, 48, w.1.1.1.2.2.1), w.1.2), ((w.2.1, (w.1.1, w.2.2)) : FarSetsState))))
    |>.thenDo (fsDistMaskReg.first FarSetsState)
    |>.thenDo (verified_moving_action (fun w : List ℕ × FarSetsState =>
      let U := w.1; let s := w.2
      (((s.2.1, (s.1.2.2.2.1, U, s.2.2.2.2.1, s.2.2.2.1)) : CompBFSIn),
       (s.1, (s.2.2.1, s.2.2.2.2.2)))))
    |>.thenDo (compBFSKeepReg.first (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun w : ((FSGraphEnv × (List ℕ × List ℕ × List ℕ)) × CompBFSOut) ×
          (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)) =>
        let env := w.1.1.1; let Y := w.1.1.2.2.1; let W := w.1.1.2.2.2
        ((w.1.2, ((w.2.1, (env, (w.2.2.1, W, Y, w.2.2.2))) : FarSetsState)) : FSL1Mid1)))).congr
    (fun _ => rfl)

/-- Loop 1 step (`i < M'`): compute `U = B'(Y, 1/96)`, run `compBFS`; if light components, `peelPair`;
if heavy component, invoke `fsL1B1Fn`. -/
private def fsStepLoop1 (s : FarSetsState) : FarSetsState :=
  let z := fsStepLoop1PrepFn s
  let cb := z.1
  if cb.1.1 = 0 then
    let (_, (A', W')) := peelPair (s.2.1, (s.1.2.2.2.2, (cb.2.2.1, cb.2.2.2, s.2.2.1, s.2.2.2.1)))
    (((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2)))
  else
    fsL1B1Fn z

private noncomputable def fsStepLoop1Reg : VerifiedRegion fsStepLoop1 :=
  let rYes : VerifiedRegion (fun z : FSL1Mid1 =>
      let s1 := z.1.2.2.1; let s2 := z.1.2.2.2; let s := z.2
      let (_, (A', W')) := peelPair (s.2.1, (s.1.2.2.2.2, (s1, s2, s.2.2.1, s.2.2.2.1)))
      ((((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A', W', s.2.2.2.2.1, s.2.2.2.2.2))) : FarSetsState)) :=
    ((verified_moving_action (fun z : FSL1Mid1 =>
        let s1 := z.1.2.2.1; let s2 := z.1.2.2.2; let s := z.2
        (((s.2.1, (s.1.2.2.2.2, (s1, s2, s.2.2.1, s.2.2.2.1))) : PeelPairIn),
         ((s.1.1.1, s.1.2), (s.2.2.2.2.1, s.2.2.2.2.2)))))
      |>.thenDo (peelPairKeepReg.first ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun w : (FSGraphEnv × (List ℕ × List ℕ)) × ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)) =>
          (((w.2.1.1 - 1, 0, 0), w.2.1.2), (w.1.1, (w.1.2.1, w.1.2.2, w.2.2.1, w.2.2.2)))))).congr
      (fun z => by
        dsimp only
        have h1 : (peelPair (z.2.2.1, (z.2.1.2.2.2.2,
            (z.1.2.2.1, z.1.2.2.2, z.2.2.2.1, z.2.2.2.2.1)))).1 = z.2.2.1 := by
          unfold peelPair peelSeed; rfl
        rw [h1])
  (fsStepLoop1PrepReg
    |>.thenDo (VerifiedRegion.branch fsL1LightPred fsL1LightProbe rYes fsL1B1Reg)).congr (fun _ => rfl)

private theorem fsL1B4Reg_cost (z : FSL1Mid4) :
    let n := z.2.2.2.2.2.1.1.1; let m := z.2.2.2.2.2.1.1.2.1; let J := z.2.2.2.2.1.2.2.2.2
    fsL1B4Reg.plan.cost z ≤
      21 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 36 * n + 9 * J + 290 := by
  dsimp only [fsL1B4Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  split_ifs
  · have h := peelPairKeepReg_cost (z.2.2.2.2.2.1, (z.2.2.2.2.1.2.2.2.2,
      (z.2.1, z.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1)))
    dsimp only at h ⊢; omega
  · have h1 := fsMaskOpReg_cost ((z.2.2.2.2.2.1.1.1, 0), (z.2.2.2.2.2.2.2.2.1, z.2.2.1))
    have h2 := fsMaskOpReg_cost ((z.2.2.2.2.2.1.1.1, 1),
      (fsMaskOp ((z.2.2.2.2.2.1.1.1, 0), (z.2.2.2.2.2.2.2.2.1, z.2.2.1)), z.2.1))
    dsimp only at h1 h2 ⊢; omega

private theorem fsL1B3Reg_cost (z : FSL1Mid3) (hhi : z.1.2.1 ≤ z.2.2.2.2.1.1.1) :
    let n := z.2.2.2.2.1.1.1; let m := z.2.2.2.2.1.1.2.1; let J := z.2.2.2.1.2.2.2.2
    fsL1B3Reg.plan.cost z ≤
      28 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 60 * n + 9 * J + 390 := by
  dsimp only [fsL1B3Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  set n := z.2.2.2.2.1.1.1; set m := z.2.2.2.2.1.1.2.1; set J := z.2.2.2.1.2.2.2.2
  split_ifs
  · have h := peelSeedKeepReg_cost (z.2.2.2.2.1, (J, (z.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1)))
    have h28 : 28 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) =
        4 * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8)) := by ring
    dsimp only [n, m, J] at h h28 ⊢; omega
  · set xnew := fsPrefixMask ((n, z.1.2.2, z.1.2.1), z.2.2.1)
    set distX := msDijkstra (z.2.2.2.2.1, (1, xnew))
    set B4 := fsDistMask ((n, 6, z.2.2.2.2.1.1.2.2.1), distX)
    set B5 := fsDistMask ((n, 24, 5 * z.2.2.2.2.1.1.2.2.1), distX)
    set R := fsMaskOp ((n, 1), (z.2.2.2.2.2.2.2.1, B5))
    set RW := fsMaskOp ((n, 0), (R, z.2.2.2.2.2.2.1))
    have h1 := fsPrefixMaskReg_cost ((n, z.1.2.2, z.1.2.1), z.2.2.1)
    have h2 := msDijkstraKeepReg_cost (z.2.2.2.2.1, (1, xnew))
    have h3 : fsDistMaskFillReg.plan.cost ((n, 6, z.2.2.2.2.1.1.2.2.1), distX) = 3 * n + 4 := rfl
    have h4 := fsDistMaskReg_cost ((n, 24, 5 * z.2.2.2.2.1.1.2.2.1), distX)
    have h5a : fsMaskOpFillReg.plan.cost ((n, 1), (z.2.2.2.2.2.2.2.1, B5)) = 3 * n + 4 := rfl
    have h5b : fsMaskOpFillReg.plan.cost ((n, 0), (R, z.2.2.2.2.2.2.1)) = 3 * n + 4 := rfl
    have h6 := fsMaskMassKeepReg_cost (n, RW, z.2.2.2.2.1.2.2.2.2.1)
    have h7 := fsL1B4Reg_cost (fsMaskMassFn (n, RW, z.2.2.2.2.1.2.2.2.2.1), (B4, B5, R, z.2.2.2))
    have hfoldB4 : (List.range n).map (fsDistMaskWord ((n, 6, z.2.2.2.2.1.1.2.2.1), distX)) = B4 := rfl
    have hfoldR : (List.range n).map (fsMaskOpWord ((n, 1), (z.2.2.2.2.2.2.2.1, B5))) = R := rfl
    have hfoldRW : (List.range n).map (fsMaskOpWord ((n, 0), (R, z.2.2.2.2.2.2.1))) = RW := rfl
    have heta : ((z.2.2.2.1, ((z.2.2.2.2.1.1, (z.2.2.2.2.1.2.1, z.2.2.2.2.1.2.2.1, z.2.2.2.2.1.2.2.2.1,
        z.2.2.2.2.1.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.2)),
        (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))) : FarSetsState) = z.2.2.2 := rfl
    have h28 : 28 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) =
        7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) +
        21 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) := by ring
    dsimp only at h1 h2 h4 h6 h7 hhi ⊢
    change 1 + (1 + fsPrefixMaskReg.plan.cost ((n, z.1.2.2, z.1.2.1), z.2.2.1) + 1 +
      msDijkstraKeepReg.plan.cost (z.2.2.2.2.1, (1, xnew)) + 1 +
      fsDistMaskFillReg.plan.cost ((n, 6, z.2.2.2.2.1.1.2.2.1), distX) + 1 +
      fsDistMaskReg.plan.cost ((n, 24, 5 * z.2.2.2.2.1.1.2.2.1), distX) + 1 +
      fsMaskOpFillReg.plan.cost ((n, 1), (z.2.2.2.2.2.2.2.1, B5)) + 1 +
      fsMaskOpFillReg.plan.cost ((n, 0),
        ((List.range n).map (fsMaskOpWord ((n, 1), (z.2.2.2.2.2.2.2.1, B5))), z.2.2.2.2.2.2.1)) + 1 +
      fsMaskMassKeepReg.plan.cost (n, (List.range n).map (fsMaskOpWord ((n, 0),
        ((List.range n).map (fsMaskOpWord ((n, 1), (z.2.2.2.2.2.2.2.1, B5))), z.2.2.2.2.2.2.1))),
        z.2.2.2.2.1.2.2.2.2.1) + 1 +
      fsL1B4Reg.plan.cost (fsMaskMassFn (n, (List.range n).map (fsMaskOpWord ((n, 0),
        ((List.range n).map (fsMaskOpWord ((n, 1), (z.2.2.2.2.2.2.2.1, B5))), z.2.2.2.2.2.2.1))),
        z.2.2.2.2.1.2.2.2.2.1),
        ((List.range n).map (fsDistMaskWord ((n, 6, z.2.2.2.2.1.1.2.2.1), distX)), B5,
         (List.range n).map (fsMaskOpWord ((n, 1), (z.2.2.2.2.2.2.2.1, B5))),
         ((z.2.2.2.1, ((z.2.2.2.2.1.1, (z.2.2.2.2.1.2.1, z.2.2.2.2.1.2.2.1, z.2.2.2.2.1.2.2.2.1,
           z.2.2.2.2.1.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.2)),
           (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))) : FarSetsState)))) ≤ _
    rw [h3, h5a, hfoldR, h5b, hfoldRW, hfoldB4, heta]
    dsimp only [n, m, J] at h1 h2 h4 h6 h7 h28 ⊢
    omega

private theorem fsL1B2Reg_cost (z : FSL1Mid2) (hhi : z.1.2.1 ≤ z.2.2.2.2.1.1.1) :
    let n := z.2.2.2.2.1.1.1; let m := z.2.2.2.2.1.1.2.1; let J := z.2.2.2.1.2.2.2.2
    fsL1B2Reg.plan.cost z ≤
      28 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 69 * n + 9 * J + 410 := by
  dsimp only [fsL1B2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  set n := z.2.2.2.2.1.1.1; set m := z.2.2.2.2.1.1.2.1; set J := z.2.2.2.1.2.2.2.2
  split_ifs
  · omega
  · set b11 := fsDistMask ((n, 24, 11 * z.2.2.2.2.1.1.2.2.1), z.2.1)
    set Sq := fsMaskOp ((n, 0), (z.2.2.2.2.2.2.1, b11))
    have h1 := fsDistMaskReg_cost ((n, 24, 11 * z.2.2.2.2.1.1.2.2.1), z.2.1)
    have h2 : fsMaskOpFillReg.plan.cost ((n, 0), (z.2.2.2.2.2.2.1, b11)) = 3 * n + 4 := rfl
    have h3 := fsMaskMassKeepReg_cost (n, Sq, z.2.2.2.2.1.2.2.2.2.1)
    have h4 := fsL1B3Reg_cost
      ((fsMaskMassFn (n, Sq, z.2.2.2.2.1.2.2.2.2.1), z.1.2.1, z.1.2.2.2), (Sq, z.2.2.1, z.2.2.2)) hhi
    have hfoldSq : (List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.2.1, b11))) = Sq := rfl
    have heta : ((z.2.2.2.1, ((z.2.2.2.2.1.1, (z.2.2.2.2.1.2.1, z.2.2.2.2.1.2.2.1, z.2.2.2.2.1.2.2.2.1,
        z.2.2.2.2.1.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.2)),
        (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))) : FarSetsState) = z.2.2.2 := rfl
    dsimp only at h1 h3 h4 ⊢
    change 1 + (1 + fsDistMaskReg.plan.cost ((n, 24, 11 * z.2.2.2.2.1.1.2.2.1), z.2.1) + 1 +
      fsMaskOpFillReg.plan.cost ((n, 0), (z.2.2.2.2.2.2.1, b11)) + 1 +
      fsMaskMassKeepReg.plan.cost (n, (List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.2.1, b11))),
        z.2.2.2.2.1.2.2.2.2.1) + 1 +
      fsL1B3Reg.plan.cost ((fsMaskMassFn (n,
        (List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.2.1, b11))), z.2.2.2.2.1.2.2.2.2.1),
        z.1.2.1, z.1.2.2.2),
        ((List.range n).map (fsMaskOpWord ((n, 0), (z.2.2.2.2.2.2.1, b11))), z.2.2.1,
         ((z.2.2.2.1, ((z.2.2.2.2.1.1, (z.2.2.2.2.1.2.1, z.2.2.2.2.1.2.2.1, z.2.2.2.2.1.2.2.2.1,
           z.2.2.2.2.1.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.1, z.2.2.2.2.1.2.2.2.2.2.2)),
           (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))) : FarSetsState)))) ≤ _
    rw [h2, hfoldSq, heta]
    dsimp only [n, m, J] at h1 h3 h4 ⊢
    omega

private theorem fsL1B1PrepReg_cost (z : FSL1Mid1) :
    let n := z.2.2.1.1.1; let m := z.2.2.1.1.2.1
    let lg := Nat.clog 2 (n + m + 2) + 8
    let D := 7 * (n + m + 1) * lg
    fsL1B1PrepReg.plan.cost z ≤
      (Nat.clog 2 (n + 1) + 1) * (D + 18 * n + 92) + 2 * Nat.clog 2 (n + 1) + D + 12 * n + 92 := by
  set n := z.2.2.1.1.1; set m := z.2.2.1.1.2.1
  set lg := Nat.clog 2 (n + m + 2) + 8
  set D := 7 * (n + m + 1) * lg
  dsimp only [fsL1B1PrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set pbi : PBSearchIn := (z.2.2.1, ((z.2.1.2.2.2.1, z.1.1.2.1, z.1.1.2.2), (z.1.2.1, z.2.2.2.2.1)))
  set q := (prefixBSearch pbi).2
  set sq := fsSingleMask (n, q)
  set distQ := msDijkstra (z.2.2.1, (1, sq))
  set b12 := fsDistMask ((n, 2, z.2.2.1.1.2.2.1), distQ)
  have hpb := prefixBSearchKeepReg_cost pbi
  have hsg := fsSingleMaskReg_cost (n, q)
  have hd1 := msDijkstraKeepReg_cost (z.2.2.1, (1, sq))
  have hdmf : fsDistMaskFillReg.plan.cost ((n, 2, z.2.2.1.1.2.2.1), distQ) = 3 * n + 4 := rfl
  have hm1 := fsMaskMassKeepReg_cost (n, b12, z.2.2.1.2.2.2.2.1)
  have hfoldb12 : (List.range n).map (fsDistMaskWord ((n, 2, z.2.2.1.1.2.2.1), distQ)) = b12 := rfl
  dsimp only at hpb hsg hd1 hm1 ⊢
  change 1 + prefixBSearchKeepReg.plan.cost pbi + 1 + fsSingleMaskReg.plan.cost (n, q) + 1 +
    msDijkstraKeepReg.plan.cost (z.2.2.1, (1, sq)) + 1 +
    fsDistMaskFillReg.plan.cost ((n, 2, z.2.2.1.1.2.2.1), distQ) + 1 +
    fsMaskMassKeepReg.plan.cost (n, (List.range n).map (fsDistMaskWord ((n, 2, z.2.2.1.1.2.2.1), distQ)),
      z.2.2.1.2.2.2.2.1) + 1 ≤ _
  rw [hdmf, hfoldb12]
  have hp1 : pbi.1.1.1 = n := rfl
  have hp2 : pbi.1.1.2.1 = m := rfl
  rw [hp1, hp2] at hpb
  dsimp only [n, m, D, lg] at hpb hsg hd1 hm1 ⊢
  omega

private theorem fsL1B1Reg_cost (z : FSL1Mid1) :
    let n := z.2.2.1.1.1; let m := z.2.2.1.1.2.1; let J := z.2.1.2.2.2.2
    fsL1B1Reg.plan.cost z ≤
      (Nat.clog 2 (n + 1) + 6) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
        94 * n + 9 * J + 510 := by
  set n := z.2.2.1.1.1; set m := z.2.2.1.1.2.1; set J := z.2.1.2.2.2.2
  set lg := Nat.clog 2 (n + m + 2) + 8
  set D := 7 * (n + m + 1) * lg
  dsimp only [fsL1B1Reg]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  have hp := fsL1B1PrepReg_cost z
  have hhi_le : (fsL1B1PrepFn z).1.2.1 ≤ n := by
    have hinv : ∀ t (st0 : PBSearchState), st0.1.1.2.1 ≤ n → st0.1.1.2.2 ≤ n →
        (Countdown.run pbSearchFlag pbSearchStep t st0).1.1.2.2 ≤ n := by
      intro t; induction t with
      | zero => intro _ _ h; exact h
      | succ t ih =>
        intro st0 h1 h2; simp only [Countdown.run]; split_ifs
        · refine ih (pbSearchStep st0) ?_ ?_ <;> (unfold pbSearchStep; dsimp only; split_ifs <;> omega)
        · exact h2
    exact hinv _ _ (Nat.zero_le _) (Nat.min_le_left n _)
  have hb2 := fsL1B2Reg_cost (fsL1B1PrepFn z) hhi_le
  have hlg_le : Nat.clog 2 (n + 1) ≤ n + 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hmul_exp : (Nat.clog 2 (n + 1) + 6) * (D + 18 * n + 95) =
      (Nat.clog 2 (n + 1) + 1) * (D + 18 * n + 95) + 5 * D + 90 * n + 475 := by ring
  have hmul_mono : (Nat.clog 2 (n + 1) + 1) * (D + 18 * n + 92) ≤
      (Nat.clog 2 (n + 1) + 1) * (D + 18 * n + 95) := Nat.mul_le_mul_left _ (by omega)
  have h28 : 28 * (n + m + 1) * lg = 4 * D := by dsimp only [D]; ring
  have hn_eq : (fsL1B1PrepFn z).2.2.2.2.1.1.1 = n := rfl
  have hm_eq : (fsL1B1PrepFn z).2.2.2.2.1.1.2.1 = m := rfl
  have hJ_eq : (fsL1B1PrepFn z).2.2.2.1.2.2.2.2 = J := rfl
  dsimp only at hp hb2 ⊢
  rw [hn_eq, hm_eq, hJ_eq] at hb2
  change fsL1B1PrepReg.plan.cost z + fsL1B2Reg.plan.cost (fsL1B1PrepFn z) ≤
    (Nat.clog 2 (n + 1) + 6) * (D + 18 * n + 95) + 94 * n + 9 * J + 510
  dsimp only [n, m, J, D, lg] at hp hb2 hlg_le hmul_exp hmul_mono h28 ⊢
  omega

private theorem fsStepLoop1PrepReg_cost (s : FarSetsState) :
    let n := s.2.1.1.1; let m := s.2.1.1.2.1
    fsStepLoop1PrepReg.plan.cost s ≤
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 40 * n + 4 * m + 115 := by
  set n := s.2.1.1.1; set m := s.2.1.1.2.1
  dsimp only [fsStepLoop1PrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set yc := fsCloneMask (n, s.2.2.2.2.1)
  set dU := msDijkstra (s.2.1, (1, yc))
  set U := fsDistMask ((n, 48, s.2.1.1.2.2.1), dU)
  have hcl := fsCloneMaskKeepReg_cost (n, s.2.2.2.2.1)
  have hd0 := msDijkstraKeepReg_cost (s.2.1, (1, yc))
  have hdm0 := fsDistMaskReg_cost ((n, 48, s.2.1.1.2.2.1), dU)
  have hcb0 := compBFSKeepReg_cost (s.2.1, (s.1.2.2.2.1, U, s.2.2.2.2.1, s.2.2.2.1))
  dsimp only at hcl hd0 hdm0 hcb0 ⊢
  change 1 + fsCloneMaskKeepReg.plan.cost (n, s.2.2.2.2.1) + 1 +
    msDijkstraKeepReg.plan.cost (s.2.1, (1, yc)) + 1 +
    fsDistMaskReg.plan.cost ((n, 48, s.2.1.1.2.2.1), dU) + 1 +
    compBFSKeepReg.plan.cost (s.2.1, (s.1.2.2.2.1, U, s.2.2.2.2.1, s.2.2.2.1)) + 1 ≤ _
  dsimp only [n, m] at hcl hd0 hdm0 hcb0 ⊢
  omega

private theorem fsStepLoop1Reg_cost (s : FarSetsState) :
    let n := s.2.1.1.1; let m := s.2.1.1.2.1; let J := s.1.2.2.2.2
    fsStepLoop1Reg.plan.cost s ≤
      (Nat.clog 2 (n + 1) + 7) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
        125 * n + 4 * m + 9 * J + 600 := by
  set n := s.2.1.1.1; set m := s.2.1.1.2.1; set J := s.1.2.2.2.2
  set lg := Nat.clog 2 (n + m + 2) + 8
  set D := 7 * (n + m + 1) * lg
  dsimp only [fsStepLoop1Reg]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost]
  have hp := fsStepLoop1PrepReg_cost s
  have hmul_exp : (Nat.clog 2 (n + 1) + 7) * (D + 18 * n + 95) =
      (Nat.clog 2 (n + 1) + 6) * (D + 18 * n + 95) + D + 18 * n + 95 := by ring
  have hmul_ge : 4 * D + 72 * n + 380 ≤ (Nat.clog 2 (n + 1) + 7) * (D + 18 * n + 95) := by
    have h1 : 4 * (D + 18 * n + 95) ≤ (Nat.clog 2 (n + 1) + 7) * (D + 18 * n + 95) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h21 : 21 * (n + m + 1) * lg = 3 * D := by dsimp only [D]; ring
  set z := fsStepLoop1PrepFn s
  dsimp only [fsL1LightPred] at hp ⊢
  split_ifs
  · rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost, VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hpp := peelPairKeepReg_cost (s.2.1, (J, (z.1.2.2.1, z.1.2.2.2, s.2.2.1, s.2.2.2.1)))
    have hz2 : z.2 = s := rfl
    dsimp only at hpp ⊢
    change fsStepLoop1PrepReg.plan.cost s +
      (1 + (1 + peelPairKeepReg.plan.cost (s.2.1, (J, (z.1.2.2.1, z.1.2.2.2, s.2.2.1, s.2.2.2.1))) + 1)) ≤
      (Nat.clog 2 (n + 1) + 7) * (D + 18 * n + 95) + 125 * n + 4 * m + 9 * J + 600
    dsimp only [n, m, J, D, lg] at hp hpp h21 hmul_ge ⊢
    omega
  · have hb1 := fsL1B1Reg_cost z
    have hn_eq : z.2.2.1.1.1 = n := rfl
    have hm_eq : z.2.2.1.1.2.1 = m := rfl
    have hJ_eq : z.2.1.2.2.2.2 = J := rfl
    dsimp only at hb1 ⊢
    rw [hn_eq, hm_eq, hJ_eq] at hb1
    change fsStepLoop1PrepReg.plan.cost s + (1 + fsL1B1Reg.plan.cost z) ≤
      (Nat.clog 2 (n + 1) + 7) * (D + 18 * n + 95) + 125 * n + 4 * m + 9 * J + 600
    dsimp only [n, m, J, D, lg] at hp hb1 hmul_exp ⊢
    omega

/-- Top-level step of persistent `FarSets(M')`. -/
private def farSetsRem (s : FarSetsState) : ℕ := s.1.1.1
private def farSetsFlag (s : FarSetsState) : ℕ := if s.1.1.2.1 = 0 then 0 else 1

private def fsStepL2Or3Fn (s : FarSetsState) : FarSetsState :=
  if s.1.2.2.1 < s.1.2.2.2.1 then fsStepLoop2 s else (((s.1.1.1 - 1, 3, 0), s.1.2), s.2)

private def fsStepL1Or2Fn (s : FarSetsState) : FarSetsState :=
  if s.1.2.1 < s.1.2.2.2.1 then fsStepLoop1 s else fsStepL2Or3Fn s

private def farSetsStep (s : FarSetsState) : FarSetsState :=
  let n := s.2.1.1.1; let piTot := s.2.1.1.2.2.2.1; let piNum := s.2.1.2.2.2.2.1
  let massW := fsMaskMassFn (n, s.2.2.2.1, piNum)
  if 2 * massW ≤ piTot then
    (((s.1.1.1 - 1, 2, 0), s.1.2), s.2)
  else
    fsStepL1Or2Fn s

private def fsDoneWPred (s : FarSetsState) : Prop := 2 * s.1.1.2.2 ≤ s.2.1.1.2.2.2.1
private instance : DecidablePred fsDoneWPred := fun s => by unfold fsDoneWPred; infer_instance
private noncomputable def fsDoneWProbe : CheckedProbe fsDoneWPred := compile_checked_probe(fsDoneWPred)

private def fsLoop1Pred (z : FarSetsState) : Prop := z.1.2.1 < z.1.2.2.2.1
private instance : DecidablePred fsLoop1Pred := fun z => by unfold fsLoop1Pred; infer_instance
private noncomputable def fsLoop1Probe : CheckedProbe fsLoop1Pred := compile_checked_probe(fsLoop1Pred)

private def fsLoop2Pred (z : FarSetsState) : Prop := z.1.2.2.1 < z.1.2.2.2.1
private instance : DecidablePred fsLoop2Pred := fun z => by unfold fsLoop2Pred; infer_instance
private noncomputable def fsLoop2Probe : CheckedProbe fsLoop2Pred := compile_checked_probe(fsLoop2Pred)

private def farSetsStepPrepFn (s : FarSetsState) : FarSetsState :=
  let mW := fsMaskMassFn (s.2.1.1.1, s.2.2.2.1, s.2.1.2.2.2.2.1)
  (((s.1.1.1, s.1.1.2.1, mW), s.1.2), s.2)

private noncomputable def farSetsStepPrepReg : VerifiedRegion farSetsStepPrepFn :=
  ((verified_moving_action (fun s : FarSetsState =>
      let env := s.2.1
      ((env.1.1, s.2.2.2.1, env.2.2.2.2.1),
       (s.1, ((env.1, (env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2.1, env.2.2.2.2.2.2)),
         (s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2))))))
    |>.thenDo (fsMaskMassKeepReg.first
      (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
        (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
          (List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun w : (ℕ × (List ℕ × List ℕ)) ×
          (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
            (((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
              (List ℕ × List ℕ × List ℕ))) =>
        let mW := w.1.1; let W := w.1.2.1; let piNum := w.1.2.2
        let sc := w.2.1; let e := w.2.2.1; let ms := w.2.2.2
        let env : FSGraphEnv := (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, piNum, e.2.2.2.2.1, e.2.2.2.2.2))
        ((((sc.1.1, sc.1.2.1, mW), sc.2), (env, (ms.1, W, ms.2.1, ms.2.2))) : FarSetsState)))).congr
    (fun _ => rfl)

private noncomputable def fsStepL2Or3Reg : VerifiedRegion fsStepL2Or3Fn :=
  (VerifiedRegion.branch fsLoop2Pred fsLoop2Probe fsStepLoop2Reg
    (verified_moving_action (fun s : FarSetsState => (((s.1.1.1 - 1, 3, 0), s.1.2), s.2)))).congr
    (fun _ => rfl)

private noncomputable def fsStepL1Or2Reg : VerifiedRegion fsStepL1Or2Fn :=
  (VerifiedRegion.branch fsLoop1Pred fsLoop1Probe fsStepLoop1Reg fsStepL2Or3Reg).congr
    (fun _ => rfl)

private noncomputable def fsDone2Reg :
    VerifiedRegion (fun s : FarSetsState => (((s.1.1.1 - 1, 2, 0), s.1.2), s.2)) :=
  verified_moving_action (fun s : FarSetsState => (((s.1.1.1 - 1, 2, 0), s.1.2), s.2))

private noncomputable def farSetsStepReg : VerifiedRegion farSetsStep :=
  (farSetsStepPrepReg
    |>.thenDo (VerifiedRegion.branch fsDoneWPred fsDoneWProbe fsDone2Reg fsStepL1Or2Reg)).congr
    (fun s => by
      have h1 : fsStepL1Or2Fn (farSetsStepPrepFn s) = fsStepL1Or2Fn s := by
        unfold fsStepL1Or2Fn fsStepL2Or3Fn fsStepLoop1 fsStepLoop1PrepFn fsStepLoop2
          fsL1B1Fn fsL1B1PrepFn fsL1B2Fn fsL1B3Fn fsL1B4Fn fsL2B2Fn fsL2B3Fn farSetsStepPrepFn
        rfl
      unfold farSetsStep fsDoneWPred; dsimp only [farSetsStepPrepFn]
      split_ifs <;> [rfl; exact h1])

private noncomputable def farSetsProbe : CheckedProbe (Countdown.more farSetsRem farSetsFlag) :=
  compile_checked_probe(Countdown.more farSetsRem farSetsFlag)

private theorem fsMaskOp_sizeOK {m : ℕ} (hm : 0 < m) (n op : ℕ) (hn : n < m) (m1 m2 : List ℕ) :
    SizeOK (m + 2) (fsMaskOp ((n, op), (m1, m2))) := by
  refine fsSizeOK_list (by simp [fsMaskOp]; omega) fun x hx => ?_
  rw [fsMaskOp, List.mem_map] at hx
  obtain ⟨v, _, rfl⟩ := hx
  unfold fsMaskOpWord; dsimp only; split_ifs <;> omega

private theorem peelSeed_sizeOK {m : ℕ} (hm : 0 < m) (x : PeelSeedIn) (hn : x.1.1.1 < m) :
    SizeOK (m + 2) (peelSeed x).2.1 ∧ SizeOK (m + 2) (peelSeed x).2.2 := by
  unfold peelSeed; dsimp only
  constructor
  · refine fsSizeOK_list (by simp; omega) fun v hv => ?_
    rw [List.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv; unfold peelAWord; split_ifs <;> omega
  · refine fsSizeOK_list (by simp; omega) fun v hv => ?_
    rw [List.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv; unfold peelWWord; split_ifs <;> omega

private theorem peelPair_sizeOK {m : ℕ} (hm : 0 < m) (x : PeelPairIn) (hn : x.1.1.1 < m) :
    SizeOK (m + 2) (peelPair x).2.1 ∧ SizeOK (m + 2) (peelPair x).2.2 := by
  unfold peelPair; dsimp only; exact peelSeed_sizeOK hm _ hn

private theorem findUncov_vnew_lt (n : ℕ) (Y W cov : List ℕ) :
    (fsFindUncov (n, (Y, W, cov))).1 = 1 → (fsFindUncov (n, (Y, W, cov))).2 < n :=
  fun h => ((fsFindUncov_spec n Y W cov).2.1 h).1

private theorem compBFS_sizeOK_q (x : CompBFSIn) :
    let out := compBFS x
    ∀ k, out.2.1.getD k 0 < max x.1.1.1 (List.foldl max 0 x.1.2.2.2.1 + 1) := by
  intro out k
  have h0 : ∀ t (st : CompBFSState),
      (∀ i, st.2.2.2.2.1.getD i 0 < max st.1.2.2.2.1 (List.foldl max 0 st.2.1.2.2.1 + 1)) →
      (∀ i, st.2.1.2.2.1.getD i 0 < max st.1.2.2.2.1 (List.foldl max 0 st.2.1.2.2.1 + 1)) →
      ∀ i, (Countdown.run compBFSFlag compBFSStep t st).2.2.2.2.1.getD i 0 <
        max st.1.2.2.2.1 (List.foldl max 0 st.2.1.2.2.1 + 1) := by
    intro t; induction t with
    | zero => intro _ h _; exact h
    | succ t ih =>
      intro st hq hh
      simp only [Countdown.run]; split_ifs
      · have hpres : (compBFSStep st).1.2.2.2.1 = st.1.2.2.2.1 ∧
            (compBFSStep st).2.1.2.2.1 = st.2.1.2.2.1 := by
          unfold compBFSStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
        rw [← hpres.1, ← hpres.2]
        refine ih (compBFSStep st) (fun i => ?_) (fun i => by rw [hpres.1, hpres.2]; exact hh i)
        rw [hpres.1, hpres.2]
        unfold compBFSStep; dsimp only
        by_cases h1 : st.1.1.2.2.1 < st.1.1.2.2.2
        · rw [if_pos h1]
          by_cases h2 : st.1.2.1.1 < st.1.2.1.2.1
          · rw [if_pos h2]
            set e := st.2.1.2.1.getD st.1.2.1.1 0
            set w := st.2.1.2.2.1.getD e 0
            by_cases h3 : st.2.1.2.2.2.2.getD e 0 = 1 ∧ st.2.2.1.1.getD w 0 = 1 ∧ st.2.2.2.1.getD w 0 = 0
            · rw [if_pos h3]; dsimp only
              by_cases hi : i = st.1.1.2.2.2
              · subst hi
                by_cases hlt : st.1.1.2.2.2 < st.2.2.2.2.1.length
                · rw [getD_set_self _ _ _ _ hlt]; exact hh e
                · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
              · rw [getD_set_ne _ _ _ _ _ (Ne.symm hi)]; exact hq i
            · rw [if_neg h3]; exact hq i
          · rw [if_neg h2]; exact hq i
        · rw [if_neg h1]
          by_cases h2 : st.1.2.1.2.2.1 < st.1.1.2.2.2
          · rw [if_pos h2]; split_ifs <;> exact hq i
          · rw [if_neg h2]
            by_cases h3 : st.1.1.2.1 < st.1.2.2.2.1
            · rw [if_pos h3]
              by_cases h4 : st.2.2.1.1.getD st.1.1.2.1 0 = 1 ∧ st.2.2.2.1.getD st.1.1.2.1 0 = 0
              · rw [if_pos h4]; dsimp only
                by_cases hi : i = st.1.1.2.2.2
                · subst hi
                  by_cases hlt : st.1.1.2.2.2 < st.2.2.2.2.1.length
                  · rw [getD_set_self _ _ _ _ hlt]; omega
                  · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
                · rw [getD_set_ne _ _ _ _ _ (Ne.symm hi)]; exact hq i
              · rw [if_neg h4]; exact hq i
            · rw [if_neg h3]; exact hq i
      · exact hq
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l; induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc a)
      refine ⟨le_trans (le_max_left acc a) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right acc x) h1
      · exact h2 x hx'
  have hh : ∀ i, x.1.2.2.2.1.getD i 0 < max x.1.1.1 (x.1.2.2.2.1.foldl max 0 + 1) := by
    intro i
    by_cases hi : i < x.1.2.2.2.1.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hle := (hfold x.1.2.2.2.1 0).2 _ (List.getElem_mem hi)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hq0 : ∀ i, (List.replicate x.1.1.1 0).getD i 0 < max x.1.1.1 (x.1.2.2.2.1.foldl max 0 + 1) := by
    intro i
    by_cases hi : i < x.1.1.1
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]; omega
    · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
  exact h0 _ _ hq0 hh k

private def farSetsBound : IterationBound (Kernel.call farSetsStep farSetsStepReg.plan.cost) where
  cap := fsLinEnv
  inv m k s :=
    0 < m ∧
    SizeOK (m + k) s.1.1.1 ∧ SizeOK (m + 4) s.1.1.2.1 ∧ SizeOK m s.1.1.2.2 ∧
    SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧
    SizeOK m s.2.1 ∧
    SizeOK (m + 2) s.2.2.1 ∧ SizeOK (m + 2) s.2.2.2.1 ∧
    SizeOK (m + 2) s.2.2.2.2.1 ∧ SizeOK (m + 2) s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h111, h112⟩ := SizeOK.pair_iff.mp h11
    obtain ⟨h1121, h1122⟩ := SizeOK.pair_iff.mp h112
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h111; omega
    exact ⟨hm, h111.widen (by omega), h1121.widen (by omega), h1122,
      h121.widen (by omega), h1221.widen (by omega), h12221, h12222, h21,
      h221.widen (by omega), h2221.widen (by omega), h22221.widen (by omega), h22222.widen (by omega)⟩
  step := by
    intro m k s y j ⟨hm, hrem, hst, hoq, hi, hj, hM', hJ, henv, hA, hW, hY, hcov⟩ hrun
    rcases hrun with ⟨rfl, _⟩
    have hr := SizeOK.nat_iff.mp hrem; have hiv := SizeOK.nat_iff.mp hi; have hjv := SizeOK.nat_iff.mp hj
    have hn_lt : s.2.1.1.1 < m := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp henv).1).1
    have hheads_ok : SizeOK m s.2.1.2.2.2.1 :=
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp henv).2).2).2).1
    have hfold_lt : s.2.1.2.2.2.1.foldl max 0 < m := by
      have haux : ∀ (l : List ℕ) (acc : ℕ), acc < m → (∀ x ∈ l, x < m) → l.foldl max acc < m := by
        intro l; induction l with
        | nil => intro acc ha _; exact ha
        | cons a l ih =>
          intro acc ha hl
          exact ih (max acc a) (max_lt ha (hl a (List.mem_cons_self ..)))
            (fun x hx => hl x (List.mem_cons_of_mem a hx))
      exact haux s.2.1.2.2.2.1 0 hm (fun x hx => (SizeOK.list_iff.mp hheads_ok).2 x hx)
    unfold farSetsStep fsStepL1Or2Fn fsStepL2Or3Fn; dsimp only
    by_cases h1 : 2 * fsMaskMassFn (s.2.1.1.1, s.2.2.2.1, s.2.1.2.2.2.2.1) ≤ s.2.1.1.2.2.2.1
    · rw [if_pos h1]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), hj.widen (by omega), hM', hJ,
        henv, hA, hW, hY, hcov⟩
    · rw [if_neg h1]
      by_cases h2 : s.1.2.1 < s.1.2.2.2.1
      · rw [if_pos h2]
        unfold fsStepLoop1 fsStepLoop1PrepFn; dsimp only
        by_cases hcb0 : (compBFS (s.2.1, (s.1.2.2.2.1, fsDistMask ((s.2.1.1.1, 48, s.2.1.1.2.2.1),
            msDijkstra (s.2.1, (1, fsCloneMask (s.2.1.1.1, s.2.2.2.2.1)))), s.2.2.2.2.1, s.2.2.2.1))).1.1 = 0
        · rw [if_pos hcb0]; dsimp only
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
            SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), hj.widen (by omega), hM', hJ,
            henv, (peelPair_sizeOK hm _ hn_lt).1, (peelPair_sizeOK hm _ hn_lt).2, hY, hcov⟩
        · rw [if_neg hcb0]
          unfold fsL1B1Fn fsL1B1PrepFn fsL1B2Fn; dsimp only
          set cb := compBFS (s.2.1, (s.1.2.2.2.1, fsDistMask ((s.2.1.1.1, 48, s.2.1.1.2.2.1),
            msDijkstra (s.2.1, (1, fsCloneMask (s.2.1.1.1, s.2.2.2.2.1)))), s.2.2.2.2.1, s.2.2.2.1))
          set pbi : PBSearchIn := (s.2.1, ((s.1.2.2.2.1, cb.1.2.1, cb.1.2.2), (cb.2.1, s.2.2.2.1)))
          by_cases hb1 : s.2.1.1.2.2.2.1 ≤ 4 * fsMaskMassFn (s.2.1.1.1,
              fsDistMask ((s.2.1.1.1, 2, s.2.1.1.2.2.1),
                msDijkstra (s.2.1, (1, fsSingleMask (s.2.1.1.1, (prefixBSearch pbi).2)))),
              s.2.1.2.2.2.2.1)
          · rw [if_pos hb1]; dsimp only
            have hq_lt : (prefixBSearch pbi).2 < m := by
              unfold prefixBSearch; dsimp only
              have hcb := compBFS_sizeOK_q
                (s.2.1, (s.1.2.2.2.1, fsDistMask ((s.2.1.1.1, 48, s.2.1.1.2.2.1),
                  msDijkstra (s.2.1, (1, fsCloneMask (s.2.1.1.1, s.2.2.2.2.1)))), s.2.2.2.2.1, s.2.2.2.1))
                (pbi.2.1.2.1 + (Countdown.output pbSearchRem pbSearchFlag pbSearchStep
                  (((Nat.clog 2 (pbi.1.1.1 + 1) + 1, 0, min pbi.1.1.1 (pbi.2.1.2.2 - pbi.2.1.2.1)),
                    (pbi.2.1.1, pbi.2.1.2.1)), (pbi.1, (pbi.2.2.1, pbi.2.2.2)))).1.1.2.2 - 1)
              have hcb_eq : (compBFS (s.2.1, (s.1.2.2.2.1, fsDistMask ((s.2.1.1.1, 48, s.2.1.1.2.2.1),
                  msDijkstra (s.2.1, (1, fsCloneMask (s.2.1.1.1, s.2.2.2.2.1)))), s.2.2.2.2.1, s.2.2.2.1))).2.1 =
                  pbi.2.2.1 := rfl
              rw [hcb_eq] at hcb
              dsimp only at hcb; omega
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              SizeOK.nat_iff.mpr hq_lt, hi.widen (by omega), hj.widen (by omega), hM', hJ,
              henv, hA, hW, hY, hcov⟩
          · rw [if_neg hb1]
            unfold fsL1B3Fn; dsimp only
            split_ifs
            · dsimp only
              exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), hj.widen (by omega), hM', hJ,
                henv, (peelSeed_sizeOK hm _ hn_lt).1, (peelSeed_sizeOK hm _ hn_lt).2, hY, hcov⟩
            · unfold fsL1B4Fn; dsimp only
              split_ifs
              · dsimp only
                exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                  SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), hj.widen (by omega), hM', hJ,
                  henv, (peelPair_sizeOK hm _ hn_lt).1, (peelPair_sizeOK hm _ hn_lt).2, hY, hcov⟩
              · dsimp only
                exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                  SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hj.widen (by omega),
                  hM', hJ, henv, hA, hW, fsMaskOp_sizeOK hm _ _ hn_lt _ _, hcov⟩
      · rw [if_neg h2]
        by_cases h3 : s.1.2.2.1 < s.1.2.2.2.1
        · rw [if_pos h3]
          unfold fsStepLoop2; dsimp only
          by_cases hf0 : (fsFindUncov (s.2.1.1.1, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))).1 = 0
          · rw [if_pos hf0]; dsimp only
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), hj.widen (by omega), hM', hJ,
              henv, hA, hW, hY, hcov⟩
          · rw [if_neg hf0]
            have hf1 : (fsFindUncov (s.2.1.1.1, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))).1 = 1 := by
              have := (fsFindUncov_spec s.2.1.1.1 s.2.2.2.2.1 s.2.2.2.1 s.2.2.2.2.2).1; omega
            have hvn_lt : (fsFindUncov (s.2.1.1.1, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))).2 < m :=
              lt_trans (findUncov_vnew_lt _ _ _ _ hf1) hn_lt
            unfold fsL2B2Fn; dsimp only
            split_ifs
            · dsimp only
              exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                SizeOK.nat_iff.mpr hvn_lt, hi.widen (by omega), hj.widen (by omega), hM', hJ,
                henv, hA, hW, hY, hcov⟩
            · unfold fsL2B3Fn; dsimp only
              split_ifs
              · dsimp only
                exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                  SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), hj.widen (by omega), hM', hJ,
                  henv, (peelSeed_sizeOK hm _ hn_lt).1, (peelSeed_sizeOK hm _ hn_lt).2, hY, hcov⟩
              · dsimp only
                exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
                  SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), SizeOK.nat_iff.mpr (by omega),
                  hM', hJ, henv, hA, hW, hY, fsMaskOp_sizeOK hm _ _ hn_lt _ _⟩
        · rw [if_neg h3]; dsimp only
          exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
            SizeOK.nat_iff.mpr (by omega), hi.widen (by omega), hj.widen (by omega), hM', hJ,
            henv, hA, hW, hY, hcov⟩
  fits := by
    intro m k s _ ⟨hm, hrem, hst, hoq, hi, hj, hM', hJ, henv, hA, hW, hY, hcov⟩
    change SizeOK (5 * m + 4 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨hst.widen (by omega),
          hoq.widen (by omega)⟩⟩,
         SizeOK.pair_iff.mpr ⟨hi.widen (by omega), SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hM'.widen (by omega), hJ.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨henv.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hA.widen (by omega), SizeOK.pair_iff.mpr ⟨hW.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hY.widen (by omega), hcov.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth farSetsRem := by unfold farSetsRem; infer_instance

private theorem fsStepLoop1_props (s : FarSetsState) :
    (fsStepLoop1 s).1.1.1 = s.1.1.1 - 1 ∧
    (fsStepLoop1 s).2.1 = s.2.1 ∧ (fsStepLoop1 s).1.2.2.2.1 = s.1.2.2.2.1 ∧
    (fsStepLoop1 s).1.2.2.2.2 = s.1.2.2.2.2 := by
  have h4 : ∀ z : FSL1Mid4, (fsL1B4Fn z).1.1.1 = z.2.2.2.2.1.1.1 - 1 ∧
      (fsL1B4Fn z).2.1 = z.2.2.2.2.2.1 ∧ (fsL1B4Fn z).1.2.2.2.1 = z.2.2.2.2.1.2.2.2.1 ∧
      (fsL1B4Fn z).1.2.2.2.2 = z.2.2.2.2.1.2.2.2.2 := fun z => by
    unfold fsL1B4Fn; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have h3 : ∀ z : FSL1Mid3, (fsL1B3Fn z).1.1.1 = z.2.2.2.1.1.1 - 1 ∧
      (fsL1B3Fn z).2.1 = z.2.2.2.2.1 ∧ (fsL1B3Fn z).1.2.2.2.1 = z.2.2.2.1.2.2.2.1 ∧
      (fsL1B3Fn z).1.2.2.2.2 = z.2.2.2.1.2.2.2.2 := fun z => by
    unfold fsL1B3Fn; dsimp only; split_ifs
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact h4 _
  have h2 : ∀ z : FSL1Mid2, (fsL1B2Fn z).1.1.1 = z.2.2.2.1.1.1 - 1 ∧
      (fsL1B2Fn z).2.1 = z.2.2.2.2.1 ∧ (fsL1B2Fn z).1.2.2.2.1 = z.2.2.2.1.2.2.2.1 ∧
      (fsL1B2Fn z).1.2.2.2.2 = z.2.2.2.1.2.2.2.2 := fun z => by
    unfold fsL1B2Fn; dsimp only; split_ifs
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact h3 _
  unfold fsStepLoop1; dsimp only; split_ifs
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold fsL1B1Fn fsL1B1PrepFn; dsimp only; exact h2 _

private theorem fsStepLoop2_props (s : FarSetsState) :
    (fsStepLoop2 s).1.1.1 = s.1.1.1 - 1 ∧
    (fsStepLoop2 s).2.1 = s.2.1 ∧ (fsStepLoop2 s).1.2.2.2.1 = s.1.2.2.2.1 ∧
    (fsStepLoop2 s).1.2.2.2.2 = s.1.2.2.2.2 := by
  have h3 : ∀ z : FSL2Mid3, (fsL2B3Fn z).1.1.1 = z.2.2.2.1.1.1 - 1 ∧
      (fsL2B3Fn z).2.1 = z.2.2.2.2.1 ∧ (fsL2B3Fn z).1.2.2.2.1 = z.2.2.2.1.2.2.2.1 ∧
      (fsL2B3Fn z).1.2.2.2.2 = z.2.2.2.1.2.2.2.2 := fun z => by
    unfold fsL2B3Fn; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have h2 : ∀ z : FSL2Mid2, (fsL2B2Fn z).1.1.1 = z.2.2.1.1.1 - 1 ∧
      (fsL2B2Fn z).2.1 = z.2.2.2.1 ∧ (fsL2B2Fn z).1.2.2.2.1 = z.2.2.1.2.2.2.1 ∧
      (fsL2B2Fn z).1.2.2.2.2 = z.2.2.1.2.2.2.2 := fun z => by
    unfold fsL2B2Fn; dsimp only; split_ifs
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact h3 _
  unfold fsStepLoop2; dsimp only; split_ifs
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact h2 _

private theorem farSetsStep_pres (s : FarSetsState) :
    (farSetsStep s).2.1 = s.2.1 ∧ (farSetsStep s).1.2.2.2.1 = s.1.2.2.2.1 ∧
    (farSetsStep s).1.2.2.2.2 = s.1.2.2.2.2 := by
  unfold farSetsStep fsStepL1Or2Fn fsStepL2Or3Fn; dsimp only
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  · exact (fsStepLoop1_props s).2
  · exact (fsStepLoop2_props s).2
  · exact ⟨rfl, rfl, rfl⟩

private noncomputable def farSetsLoopReg :
    VerifiedRegion (Countdown.output farSetsRem farSetsFlag farSetsStep) :=
  VerifiedRegion.countdown farSetsRem farSetsFlag farSetsStep farSetsStepReg farSetsProbe
    (fun s _ => by
      unfold farSetsRem farSetsStep fsStepL1Or2Fn fsStepL2Or3Fn; dsimp only
      split_ifs
      · rfl
      · exact (fsStepLoop1_props s).1
      · exact (fsStepLoop2_props s).1
      · rfl) farSetsBound

private theorem farSetsRun_pres_J (t : ℕ) (s : FarSetsState) :
    (Countdown.run farSetsFlag farSetsStep t s).1.2.2.2.2 = s.1.2.2.2.2 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [Countdown.run]; split_ifs
    · exact (ih (farSetsStep s)).trans (farSetsStep_pres s).2.2
    · rfl

private def farSetsInit (x : FSGraphEnv × ℕ) : FarSetsState :=
  let env := x.1; let M' := x.2; let n := env.1.1
  let J := Nat.clog 2 (4 * M')
  (((10 * M' + 2, 0, 0), (0, 0, M', J)),
   (env, (List.replicate n 0, List.replicate n 1, List.replicate n 1, List.replicate n 0)))

private noncomputable def farSetsInitReg : VerifiedRegion farSetsInit :=
  ((verified_moving_action (fun x : FSGraphEnv × ℕ => (4 * x.2, x)))
    |>.thenDo (ceilLogRegion.first (FSGraphEnv × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (FSGraphEnv × ℕ) => (z.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (ℕ × (FSGraphEnv × ℕ)))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (ℕ × (FSGraphEnv × ℕ)) =>
      ((z.2.2.1.1.1, 1), z)))
    |>.thenDo (fsReplicateReg.first (List ℕ × (ℕ × (FSGraphEnv × ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × (ℕ × (FSGraphEnv × ℕ))) => ((z.2.2.2.1.1.1, 1), z)))
    |>.thenDo (fsReplicateReg.first (List ℕ × List ℕ × (ℕ × (FSGraphEnv × ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × List ℕ × (ℕ × (FSGraphEnv × ℕ))) => (z.2.2.2.2.1.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × List ℕ × (ℕ × (FSGraphEnv × ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × List ℕ × List ℕ × (ℕ × (FSGraphEnv × ℕ))) =>
        let cov0 := z.1; let Y0 := z.2.1; let W0 := z.2.2.1; let A0 := z.2.2.2.1
        let J := z.2.2.2.2.1; let env := z.2.2.2.2.2.1; let M' := z.2.2.2.2.2.2
        ((((10 * M' + 2, 0, 0), (0, 0, M', J)), (env, (A0, W0, Y0, cov0))) : FarSetsState)))).congr
    (fun _ => rfl)

private theorem farSetsInitReg_cost (x : FSGraphEnv × ℕ) :
    farSetsInitReg.plan.cost x ≤ 18 * x.1.1.1 + 2 * Nat.clog 2 (4 * x.2) + 38 := by
  dsimp only [farSetsInitReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hcl : ceilLogRegion.plan.cost (4 * x.2) = 2 * (4 * x.2).log2 + 6 := rfl
  have hlgJ : (4 * x.2).log2 ≤ Nat.clog 2 (4 * x.2) := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 _
  have hrep1 := fsReplicateReg_cost (x.1.1.1, 1)
  rw [hcl]; omega

/-- Compiled persistent `FarSets(M')`: `(env, M') ↦ (env, ((status, outQ, J), (AMask, WMask)))`. -/
private def farSetsRun (x : FSGraphEnv × ℕ) : FSGraphEnv × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) :=
  let fin := Countdown.output farSetsRem farSetsFlag farSetsStep (farSetsInit x)
  (fin.2.1, ((fin.1.1.2.1, fin.1.1.2.2, Nat.clog 2 (4 * x.2)), (fin.2.2.1, fin.2.2.2.1)))

private noncomputable def farSetsKeepReg : VerifiedRegion farSetsRun :=
  (farSetsInitReg
    |>.thenDo farSetsLoopReg
    |>.thenDo (verified_moving_action (fun fin : FarSetsState =>
      (fin.2.1, ((fin.1.1.2.1, fin.1.1.2.2, fin.1.2.2.2.2), (fin.2.2.1, fin.2.2.2.1)))))).congr
    (fun x => by
      unfold farSetsRun Countdown.output farSetsRem; dsimp only
      rw [farSetsRun_pres_J]; rfl)

private theorem farSetsStepPrepReg_cost (s : FarSetsState) :
    farSetsStepPrepReg.plan.cost s ≤ 3 * s.2.1.1.1 + 5 := by
  dsimp only [farSetsStepPrepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hmm := fsMaskMassKeepReg_cost (s.2.1.1.1, s.2.2.2.1, s.2.1.2.2.2.2.1)
  dsimp only at hmm ⊢; omega

private theorem fsStepL2Or3Reg_cost (s : FarSetsState) :
    let n := s.2.1.1.1; let m := s.2.1.1.2.1; let J := s.1.2.2.2.2
    fsStepL2Or3Reg.plan.cost s ≤
      14 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 33 * n + 9 * J + 262 := by
  dsimp only [fsStepL2Or3Reg]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
  split_ifs
  · have h2 := fsStepLoop2Reg_cost s; dsimp only at h2 ⊢; omega
  · rw [VerifiedRegion.action_cost]; omega

private theorem fsStepL1Or2Reg_cost (s : FarSetsState) :
    let n := s.2.1.1.1; let m := s.2.1.1.2.1; let J := s.1.2.2.2.2
    fsStepL1Or2Reg.plan.cost s ≤
      (Nat.clog 2 (n + 1) + 7) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
        125 * n + 4 * m + 9 * J + 602 := by
  set n := s.2.1.1.1; set m := s.2.1.1.2.1; set J := s.1.2.2.2.2
  dsimp only [fsStepL1Or2Reg]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
  split_ifs
  · have h1 := fsStepLoop1Reg_cost s; dsimp only [n, m, J] at h1 ⊢; omega
  · have h2 := fsStepL2Or3Reg_cost s
    have h14_le : 14 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) ≤
        (Nat.clog 2 (n + 1) + 7) *
          (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) := by
      have hsub : 2 * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8)) ≤
          (Nat.clog 2 (n + 1) + 7) *
            (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h14e : 14 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) =
          2 * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8)) := by ring
      omega
    dsimp only [n, m, J] at h2 h14_le ⊢; omega

private theorem fsDone2Reg_cost (s : FarSetsState) : fsDone2Reg.plan.cost s = 1 :=
  VerifiedRegion.action_cost _ _ s

private theorem farSetsStepReg_cost (s : FarSetsState) :
    let n := s.2.1.1.1; let m := s.2.1.1.2.1; let J := s.1.2.2.2.2
    farSetsStepReg.plan.cost s ≤
      (Nat.clog 2 (n + 1) + 7) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
        128 * n + 4 * m + 9 * J + 613 := by
  dsimp only [farSetsStepReg]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost]
  have hp := farSetsStepPrepReg_cost s
  split_ifs
  · rw [fsDone2Reg_cost]; omega
  · have h12 := fsStepL1Or2Reg_cost (farSetsStepPrepFn s)
    have hn : (farSetsStepPrepFn s).2.1.1.1 = s.2.1.1.1 := rfl
    have hm : (farSetsStepPrepFn s).2.1.1.2.1 = s.2.1.1.2.1 := rfl
    have hJ : (farSetsStepPrepFn s).1.2.2.2.2 = s.1.2.2.2.2 := rfl
    dsimp only at hp h12 ⊢
    rw [hn, hm, hJ] at h12
    omega

private theorem farSetsKeepReg_cost (x : FSGraphEnv × ℕ) :
    let n := x.1.1.1; let m := x.1.1.2.1; let M' := x.2; let J := Nat.clog 2 (4 * M')
    farSetsKeepReg.plan.cost x ≤
      (10 * M' + 2) *
        ((Nat.clog 2 (n + 1) + 7) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
          128 * n + 4 * m + 9 * J + 615) + 18 * n + 2 * J + 40 := by
  set n := x.1.1.1; set m := x.1.1.2.1; set M' := x.2; set J := Nat.clog 2 (4 * M')
  have hcost : farSetsKeepReg.plan.cost x =
      farSetsInitReg.plan.cost x +
      Countdown.charge farSetsFlag farSetsStep farSetsStepReg.plan.cost (10 * M' + 2) (farSetsInit x) +
      1 := by
    dsimp only [farSetsKeepReg]
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]
    rfl
  rw [hcost]
  have hinit := farSetsInitReg_cost x
  set C := (Nat.clog 2 (n + 1) + 7) * (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
      128 * n + 4 * m + 9 * J + 613
  let P : FarSetsState → Prop := fun s => s.2.1 = x.1 ∧ s.1.2.2.2.2 = J
  have hP_step : ∀ s, P s → farSetsFlag s = 0 → P (farSetsStep s) := fun s ⟨he, hJ⟩ _ =>
    ⟨(farSetsStep_pres s).1.trans he, (farSetsStep_pres s).2.2.trans hJ⟩
  have hC : ∀ s, P s → farSetsFlag s = 0 → farSetsStepReg.plan.cost s ≤ C := by
    intro s ⟨he, hJ⟩ _
    have h := farSetsStepReg_cost s
    dsimp only at h; rw [he, hJ] at h; exact h
  have hloop := fsCountdown_charge_le_inv P farSetsFlag farSetsStep farSetsStepReg.plan.cost C
    hP_step hC (10 * M' + 2) (farSetsInit x) ⟨rfl, rfl⟩
  have hC2 : C + 2 = (Nat.clog 2 (n + 1) + 7) *
      (7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
      128 * n + 4 * m + 9 * J + 615 := rfl
  rw [hC2] at hloop
  dsimp only [n, m, M', J] at hinit hloop ⊢
  omega

/-! ### 4.4b: Exact Invariant & Soundness of `farSetsRun` -/

/-- Helper: `truncGraph` reachability between distinct vertices implies `ℓ ≤ 1/48` at both endpoints. -/
private theorem fsTrunc_ell_le_of_reachable_ne {d : FarSetsRoundData} {Γ : SimpleGraph (Fin d.n)}
    {u v : Fin d.n} (hreach : (truncGraph Γ d.ellReal (1 / 48)).Reachable u v) (hne : u ≠ v) :
    d.ellReal u ≤ 1 / 48 := by
  obtain ⟨w⟩ := hreach
  cases w with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact hadj.2.1

/-- Helper: `truncBall` monotonicity in both set and radius. -/
private theorem fsTruncBall_mono {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {S₁ S₂ : Finset (Fin n)} {ρ r₁ r₂ : ℝ} (hS : S₁ ⊆ S₂) (hr : r₁ ≤ r₂) :
    truncBall Γ ℓ ρ S₁ r₁ ⊆ truncBall Γ ℓ ρ S₂ r₂ := by
  classical
  intro v hv
  obtain ⟨s, hs, hreach, hd'⟩ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hS hs, hreach, hd'.trans hr⟩⟩

/-- Helper: `truncBall Γ ℓ ρ {q} r ⊆` full-graph ball `{v | vertexDist Γ ℓ q v ≤ r}`. -/
private theorem fsTruncBall_subset_fullBall {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {ρ r : ℝ} (q : Fin n) :
    truncBall Γ ℓ ρ {q} r ⊆ Finset.univ.filter fun v : Fin n => vertexDist Γ ℓ q v ≤ r := by
  classical
  intro v hv
  obtain ⟨s, hs, hreach, hd'⟩ := (Finset.mem_filter.mp hv).2
  rw [Finset.mem_singleton] at hs; subst s
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ hreach
  let hom : truncGraph Γ ℓ ρ →g Γ := ⟨id, fun h => h.1⟩
  have hle : vertexDist Γ ℓ q v ≤ vertexPathLen ℓ (p.1.map hom) :=
    vertexDist_le_walkLen Γ hℓ _
  have hmap : ∀ {a b : Fin n} (w : (truncGraph Γ ℓ ρ).Walk a b),
      vertexPathLen ℓ (w.map hom) = vertexPathLen ℓ w := by
    intro a b w
    induction w with
    | nil => rfl
    | cons _ _ ih => simp only [SimpleGraph.Walk.map_cons, vertexPathLen, ih]; rfl
  have hmap_p := hmap p.1
  linarith

private theorem fsSum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ v ∈ s ∪ t, f v ≤ (∑ v ∈ s, f v) + ∑ v ∈ t, f v := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem fsSingleMask_iff (n q : ℕ) (hq : q < n) (v : Fin n) :
    (fsSingleMask (n, q)).getD v.val 0 = 1 ↔ v ∈ ({⟨q, hq⟩} : Finset (Fin n)) := by
  unfold fsSingleMask
  rw [Finset.mem_singleton]
  by_cases hvq : v.val = q
  · rw [hvq, getD_set_self _ _ _ _ (by simp [hq])]
    exact ⟨fun _ => Fin.ext hvq, fun _ => rfl⟩
  · rw [getD_set_ne _ _ _ _ _ (Ne.symm hvq)]
    have h0 : (List.replicate n 0).getD v.val 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate]
    rw [h0]
    exact ⟨fun h => by omega, fun h => absurd (congrArg Fin.val h) hvq⟩

private theorem fsTruncGraph_eq_fsTruncG (d : FarSetsRoundData) (hd : d.Valid)
    (Γ : SimpleGraph (Fin d.n)) :
    fsTruncG d Γ = truncGraph Γ d.ellReal (1 / 48) := by
  have heD_pos : (0 : ℝ) < (d.ellDen : ℝ) := by
    exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen)
  ext u v
  have hiff : ∀ w : Fin d.n, 48 * d.ellNum w ≤ d.ellDen ↔ (d.ellNum w : ℝ) / (d.ellDen : ℝ) ≤ 1 / 48 := by
    intro w
    rw [div_le_div_iff₀ heD_pos (by norm_num : (0 : ℝ) < 48)]
    constructor
    · intro h; have h' : ((48 * d.ellNum w : ℕ) : ℝ) ≤ (d.ellDen : ℝ) := by exact_mod_cast h
      push_cast at h'; linarith
    · intro h
      have h' : ((48 * d.ellNum w : ℕ) : ℝ) ≤ (d.ellDen : ℝ) := by push_cast; linarith
      exact_mod_cast h'
  simp only [fsTruncG, truncGraph, FarSetsRoundData.ellReal, hiff]

/-- Complete loop invariant for persistent `FarSets(M')`. -/
private structure FarSetsInv (d : FarSetsRoundData) (Γ : SimpleGraph (Fin d.n))
    (env : FSGraphEnv) (M' J : ℕ) (s : FarSetsState) : Prop where
  env_eq : s.2.1 = env
  M'_eq : s.1.2.2.2.1 = M'
  J_eq : s.1.2.2.2.2 = J
  status_le : s.1.1.2.1 ≤ 3
  i_le : s.1.2.1 ≤ M'
  j_le : s.1.2.2.1 ≤ M'
  loop1_j0 : s.1.2.1 < M' → s.1.2.2.1 = 0
  cov_01 : ∀ v < d.n, s.2.2.2.2.2.getD v 0 ≤ 1
  disj : Disjoint
    (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1)
    (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1)
  far : FarInTrunc Γ d.ellReal (1 / 48) (1 / (96 * (J : ℝ)))
    (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1)
    (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1)
  bal : d.piTotal - ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v ≤
    2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1), d.piNum v
  W_lb : d.piTotal <
    4 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v
  Y_loss : 8 * M' *
    ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1) \
          (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1), d.piNum v ≤
    3 * s.1.2.1 * d.piTotal
  cov_loss : 8 * M' *
    ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1) ∩
          (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.2.getD v.val 0 = 1), d.piNum v ≤
    s.1.2.2.1 * d.piTotal
  branch_sets : ∃ X : Fin s.1.2.1 → Finset (Fin d.n),
    (∀ k, (X k).Nonempty) ∧
    (∀ k, ∀ u ∈ X k, d.ellReal u ≤ 1 / 48) ∧
    (∀ k, ((truncGraph Γ d.ellReal (1 / 48)).induce {w : Fin d.n | w ∈ X k}).Connected) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → FarInTrunc Γ d.ellReal (1 / 48) (3 * (1 / 48)) (X k₁) (X k₂)) ∧
    (∀ k, FarInTrunc Γ d.ellReal (1 / 48) (4 * (1 / 48))
      (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) (X k)) ∧
    (∀ k, (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) ⊆
      truncBall Γ d.ellReal (1 / 48) (X k) (5 * (1 / 48)))
  connectors : ∃ vc : Fin s.1.2.2.1 → Fin d.n,
    (∀ t, vc t ∈ Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) ∧
    (∀ t₁ t₂, t₁ ≠ t₂ → FarInTrunc Γ d.ellReal (1 / 48) (11 * (1 / 48)) {vc t₁} {vc t₂}) ∧
    (∀ t, truncBall Γ d.ellReal (1 / 48) {vc t} (11 * (1 / 48)) ⊆
      Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.2.getD v.val 0 = 1)
  st1 : s.1.1.2.1 = 1 →
    ∃ hq : s.1.1.2.2 < d.n,
      d.piTotal ≤ 4 * ∑ v ∈ truncBall Γ d.ellReal (1 / 48) {⟨s.1.1.2.2, hq⟩} (1 / 4), d.piNum v
  st2 : s.1.1.2.1 = 2 →
    2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v ≤ d.piTotal
  st3 : s.1.1.2.1 = 3 → s.1.2.1 = M' ∧ s.1.2.2.1 = M'
  pot : s.1.1.2.1 ≠ 0 ∨
    10 * M' + 2 ≤ s.1.1.1 + s.1.2.1 + s.1.2.2.1 +
      (8 * M' * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1), d.piNum v) /
        d.piTotal

private theorem fsDiv_add_one_le {a b c : ℕ} (hc : 0 < c) (h : a + c < b) :
    a / c + 1 ≤ b / c := by
  have h1 : (a + c) / c = a / c + 1 := Nat.add_div_right a hc
  rw [← h1]
  exact Nat.div_le_div_right (le_of_lt h)

private theorem fsSum_le_piTotal (d : FarSetsRoundData) (S : Finset (Fin d.n)) :
    ∑ v ∈ S, d.piNum v ≤ d.piTotal :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ S)

private theorem fsRem_ge_two {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} {env : FSGraphEnv} {M' J : ℕ} {s : FarSetsState}
    (hinv : FarSetsInv d Γ env M' J s) (hst0 : s.1.1.2.1 = 0) : 2 ≤ s.1.1.1 := by
  have hA_le : ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1), d.piNum v ≤
      d.piTotal := fsSum_le_piTotal d _
  have hdiv : (8 * M' * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1), d.piNum v) /
      d.piTotal ≤ 8 * M' := by
    have hmul : 8 * M' * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1), d.piNum v ≤
        8 * M' * d.piTotal := Nat.mul_le_mul_left _ hA_le
    calc _ ≤ (8 * M' * d.piTotal) / d.piTotal := Nat.div_le_div_right hmul
      _ = 8 * M' := Nat.mul_div_cancel (8 * M') hd.piTotal_pos
  have hpot := hinv.pot.resolve_left (not_not.mpr hst0)
  have := hinv.i_le; have := hinv.j_le
  omega

/-- Preservation of `FarSetsInv` under a single `peelSeed` or `peelPair` update keeping `(i, j, Y, cov)`. -/
private theorem farSetsInv_of_peel {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} {env : FSGraphEnv} {M' J : ℕ} {s : FarSetsState}
    (hinv : FarSetsInv d Γ env M' J s) (hst0 : s.1.1.2.1 = 0)
    (hW_big : d.piTotal < 2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v)
    {A'Mask W'Mask : List ℕ}
    (hW'_sub : (Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1) ⊆
      (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1))
    (hdisj' : Disjoint
      (Finset.univ.filter fun v : Fin d.n => A'Mask.getD v.val 0 = 1)
      (Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1))
    (hfar' : FarInTrunc Γ d.ellReal (1 / 48) (1 / (96 * (J : ℝ)))
      (Finset.univ.filter fun v : Fin d.n => A'Mask.getD v.val 0 = 1)
      (Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1))
    (hbal' : d.piTotal - ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1), d.piNum v ≤
      2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => A'Mask.getD v.val 0 = 1), d.piNum v)
    (hW'_half : ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v ≤
      2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1), d.piNum v)
    (hA'_inc : 8 * M' * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1), d.piNum v +
      d.piTotal < 8 * M' * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => A'Mask.getD v.val 0 = 1), d.piNum v) :
    FarSetsInv d Γ env M' J
      (((s.1.1.1 - 1, 0, 0), s.1.2), (s.2.1, (A'Mask, W'Mask, s.2.2.2.2.1, s.2.2.2.2.2))) := by
  have hrem2 := fsRem_ge_two hd hinv hst0
  have hpot := hinv.pot.resolve_left (not_not.mpr hst0)
  have hdiv := fsDiv_add_one_le hd.piTotal_pos hA'_inc
  refine ⟨hinv.env_eq, hinv.M'_eq, hinv.J_eq, Nat.zero_le 3, hinv.i_le, hinv.j_le,
    hinv.loop1_j0, hinv.cov_01,
    hdisj', hfar', hbal', by dsimp only; omega, ?_, ?_, hinv.branch_sets, hinv.connectors,
    fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
    fun h => by dsimp only at h; omega, Or.inr (by dsimp only; omega)⟩
  · have hsub : (Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1) \
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) ⊆
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1) \
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) :=
      Finset.sdiff_subset_sdiff hW'_sub Finset.Subset.rfl
    exact le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub)) hinv.Y_loss
  · have hsub : (Finset.univ.filter fun v : Fin d.n => W'Mask.getD v.val 0 = 1) ∩
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.2.getD v.val 0 = 1) ⊆
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1) ∩
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.2.getD v.val 0 = 1) :=
      Finset.inter_subset_inter_right hW'_sub
    exact le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub)) hinv.cov_loss

/-- Preservation of `FarSetsInv` under Loop 2 (`i = M'`, `j < M'`, `2 * mass(W) > piTotal`). -/
private theorem farSetsInv_step_loop2 {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' J : ℕ} (hM' : 2 ≤ M') (hJ_eq : J = Nat.clog 2 (4 * M'))
    {s : FarSetsState} (hinv : FarSetsInv d Γ env M' J s)
    (hst0 : s.1.1.2.1 = 0)
    (hW_big : d.piTotal < 2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v)
    (hi_eq : s.1.2.1 = M') (hj_lt : s.1.2.2.1 < M') :
    FarSetsInv d Γ env M' J (fsStepLoop2 s) := by
  classical
  have hℓ : ∀ v : Fin d.n, 0 ≤ d.ellReal v := fun v => FarSetsRoundData.Valid.ellReal_nonneg v
  have heD_Rpos : (0 : ℝ) < (d.ellDen : ℝ) := by
    exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen)
  have h14 : (d.ellDen : ℝ) / (2 * ((2 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 1 / 4 := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  have h1148 : ((11 * d.ellDen : ℕ) : ℝ) / (2 * ((24 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 11 * (1 / 48) := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  set A := Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1
  set W := Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1
  set Y := Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1
  set C := Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.2.getD v.val 0 = 1
  have henv_s : s.2.1 = env := hinv.env_eq
  unfold fsStepLoop2; dsimp only
  rw [henv_s, henv.n_eq, henv.ellDen_eq]
  have hfu := fsFindUncov_spec d.n s.2.2.2.2.1 s.2.2.2.1 s.2.2.2.2.2
  by_cases hf0 : (fsFindUncov (d.n, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))).1 = 0
  · -- Contradiction: `(Y ∩ W) \ C` has strictly positive mass!
    exfalso
    have hnone := hfu.2.2 hf0
    have hsub : W ⊆ (W \ Y) ∪ (W ∩ C) := by
      intro v hv
      by_cases hvY : v ∈ Y
      · by_cases hvC : v ∈ C
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvC⟩)
        · exfalso
          have h1 : s.2.2.2.2.1.getD v.val 0 = 1 := (Finset.mem_filter.mp hvY).2
          have h2 : s.2.2.2.1.getD v.val 0 = 1 := (Finset.mem_filter.mp hv).2
          have h3 : s.2.2.2.2.2.getD v.val 0 ≠ 1 := by
            intro hc; exact hvC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          have h4 := hinv.cov_01 v.val v.isLt
          exact absurd ⟨h1, h2, by omega⟩ (hnone v.val v.isLt)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvY⟩)
    have hsum_le : ∑ v ∈ W, d.piNum v ≤
        (∑ v ∈ W \ Y, d.piNum v) + ∑ v ∈ W ∩ C, d.piNum v :=
      (Finset.sum_le_sum_of_subset hsub).trans (fsSum_union_le _ _ _)
    have h1 : 8 * M' * ∑ v ∈ W \ Y, d.piNum v ≤ 3 * M' * d.piTotal := by
      have := hinv.Y_loss; rw [hi_eq] at this; exact this
    have h2 : 8 * M' * ∑ v ∈ W ∩ C, d.piNum v ≤ s.1.2.2.1 * d.piTotal := hinv.cov_loss
    have h3 : 8 * M' * ∑ v ∈ W, d.piNum v ≤ (3 * M' + s.1.2.2.1) * d.piTotal := by
      have hmul : 8 * M' * ∑ v ∈ W, d.piNum v ≤
          8 * M' * (∑ v ∈ W \ Y, d.piNum v) + 8 * M' * (∑ v ∈ W ∩ C, d.piNum v) := by
        calc _ ≤ 8 * M' * ((∑ v ∈ W \ Y, d.piNum v) + ∑ v ∈ W ∩ C, d.piNum v) :=
              Nat.mul_le_mul_left _ hsum_le
          _ = _ := Nat.mul_add _ _ _
      calc 8 * M' * ∑ v ∈ W, d.piNum v
          ≤ 3 * M' * d.piTotal + s.1.2.2.1 * d.piTotal := by omega
        _ = (3 * M' + s.1.2.2.1) * d.piTotal := by ring
    have h4 : 4 * M' * d.piTotal < 8 * M' * ∑ v ∈ W, d.piNum v := by nlinarith
    have h5 : (3 * M' + s.1.2.2.1) * d.piTotal < 4 * M' * d.piTotal := by
      have hpos := hd.piTotal_pos
      nlinarith
    omega
  · rw [if_neg hf0]
    have hf1 : (fsFindUncov (d.n, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))).1 = 1 := by
      have := hfu.1; omega
    obtain ⟨hvn_lt, hvnY, hvnW, hvnC0⟩ := hfu.2.1 hf1
    set vnew := (fsFindUncov (d.n, (s.2.2.2.2.1, s.2.2.2.1, s.2.2.2.2.2))).2
    set vn : Fin d.n := ⟨vnew, hvn_lt⟩
    set distV := msDijkstra (env, (1, fsSingleMask (d.n, vnew)))
    have hball14 : ∀ v : Fin d.n, (fsDistMask ((d.n, 2, d.ellDen), distV)).getD v.val 0 = 1 ↔
        v ∈ truncBall Γ d.ellReal (1 / 48) {vn} (1 / 4) := fun v => by
      have h := fsDistMask_truncBall_iff hd hbi henv (fsSingleMask_iff d.n vnew hvn_lt)
        2 d.ellDen (by omega) (by omega) v
      rwa [h14] at h
    have hm12_eq : fsMaskMassFn (d.n, fsDistMask ((d.n, 2, d.ellDen), distV), env.2.2.2.2.1) =
        ∑ v ∈ truncBall Γ d.ellReal (1 / 48) {vn} (1 / 4), d.piNum v :=
      fsMaskMass_finset_eq henv _ _ hball14
    unfold fsL2B2Fn; dsimp only
    rw [henv_s, henv.n_eq, henv.ellDen_eq, henv.piTotal_eq, hm12_eq]
    by_cases h12 : d.piTotal ≤ 4 * ∑ v ∈ truncBall Γ d.ellReal (1 / 48) {vn} (1 / 4), d.piNum v
    · rw [if_pos h12]
      refine ⟨henv_s, hinv.M'_eq, hinv.J_eq, by dsimp only; omega, hinv.i_le, hinv.j_le,
        hinv.loop1_j0, hinv.cov_01,
        hinv.disj, hinv.far, hinv.bal, hinv.W_lb, hinv.Y_loss, hinv.cov_loss,
        hinv.branch_sets, hinv.connectors, fun _ => ⟨hvn_lt, h12⟩,
        fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        Or.inl (by dsimp only; omega)⟩
    · rw [if_neg h12]
      have hball11 : ∀ v : Fin d.n,
          (fsDistMask ((d.n, 24, 11 * d.ellDen), distV)).getD v.val 0 = 1 ↔
          v ∈ truncBall Γ d.ellReal (1 / 48) {vn} (11 * (1 / 48)) := fun v => by
        have h := fsDistMask_truncBall_iff hd hbi henv (fsSingleMask_iff d.n vnew hvn_lt)
          24 (11 * d.ellDen) (by omega) (by omega) v
        rwa [h1148] at h
      set b11 := fsDistMask ((d.n, 24, 11 * d.ellDen), distV)
      set SMask := fsMaskOp ((d.n, 0), (s.2.2.2.1, b11))
      set S := W ∩ truncBall Γ d.ellReal (1 / 48) {vn} (11 * (1 / 48))
      have hS_iff : ∀ v : Fin d.n, SMask.getD v.val 0 = 1 ↔ v ∈ S := fun v => by
        rw [fsMaskOp_getD_inter d.n _ _ v.val v.isLt, Finset.mem_inter]
        have hw1 : s.2.2.2.1.getD v.val 0 = 1 ↔ v ∈ W := by simp [W]
        rw [← hw1, ← hball11 v]
        by_cases hc : s.2.2.2.1.getD v.val 0 = 1 ∧ b11.getD v.val 0 = 1
        · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
        · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
      have hm11_eq : fsMaskMassFn (d.n, SMask, env.2.2.2.2.1) = ∑ v ∈ S, d.piNum v :=
        fsMaskMass_finset_eq henv _ _ hS_iff
      unfold fsL2B3Fn; dsimp only
      rw [henv_s, henv.n_eq, henv.piTotal_eq, hinv.M'_eq, hinv.J_eq, hm11_eq]
      by_cases h11 : d.piTotal < 8 * M' * ∑ v ∈ S, d.piNum v
      · rw [if_pos h11]
        have hS_half : 2 * ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) S (1 / 96), d.piNum v ≤
            ∑ v ∈ W, d.piNum v := by
          have hsub : W ∩ truncBall Γ d.ellReal (1 / 48) S (1 / 96) ⊆
              truncBall Γ d.ellReal (1 / 48) {vn} (1 / 4) := by
            intro w hw
            obtain ⟨u, huS, huw, hduw⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
            obtain ⟨q0, hq0, hqu, hdqu⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp huS).2).2
            rw [Finset.mem_singleton] at hq0; subst hq0
            have htri := vertexDist_triangle (truncGraph Γ d.ellReal (1 / 48)) hℓ hqu huw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨vn, Finset.mem_singleton_self _, hqu.trans huw, by linarith⟩⟩
          have hle := Finset.sum_le_sum_of_subset (f := d.piNum) hsub
          omega
        have hps := peelSeed_spec hd hbi henv hM' hJ_eq (AMask := s.2.2.1) (WMask := s.2.2.2.1) hS_iff
          (fun v => by simp [A]) (fun v => by simp [W])
          hinv.disj hinv.far hinv.bal Finset.inter_subset_left h11 hS_half
        dsimp only at hps
        obtain ⟨_, _, _, _, _, hW'_sub, hdisj', hfar', hbal', hW'_half, hA'_inc⟩ := hps
        have hA'_inc' : 8 * M' * ∑ v ∈ A, d.piNum v + d.piTotal <
            8 * M' * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n =>
              (peelSeed (env, (J, (SMask, s.2.2.1, s.2.2.2.1)))).2.1.getD v.val 0 = 1), d.piNum v := by
          have hm := Nat.mul_le_mul_left (8 * M') hA'_inc
          rw [Nat.mul_add] at hm; dsimp only [A]; omega
        have hres := farSetsInv_of_peel hd hinv hst0 hW_big hW'_sub hdisj' hfar' hbal' hW'_half hA'_inc'
        simpa only [henv_s, hinv.M'_eq, hinv.J_eq] using hres
      · rw [if_neg h11]
        set cov' := fsMaskOp ((d.n, 2), (s.2.2.2.2.2, b11))
        have hcov'_iff : ∀ v : Fin d.n, cov'.getD v.val 0 = 1 ↔
            v ∈ C ∪ truncBall Γ d.ellReal (1 / 48) {vn} (11 * (1 / 48)) := fun v => by
          rw [fsMaskOp_getD_union d.n _ _ v.val v.isLt, Finset.mem_union]
          have hc1 : s.2.2.2.2.2.getD v.val 0 = 1 ↔ v ∈ C := by simp [C]
          rw [← hc1, ← hball11 v]
          by_cases hc : s.2.2.2.2.2.getD v.val 0 = 1 ∨ b11.getD v.val 0 = 1
          · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
          · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
        have hC'_eq : (Finset.univ.filter fun v : Fin d.n => cov'.getD v.val 0 = 1) =
            C ∪ truncBall Γ d.ellReal (1 / 48) {vn} (11 * (1 / 48)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcov'_iff]
        have hrem2 := fsRem_ge_two hd hinv hst0
        have hpot := hinv.pot.resolve_left (not_not.mpr hst0)
        refine ⟨rfl, rfl, rfl, Nat.zero_le 3, hinv.i_le, by dsimp only; omega,
          fun h => by dsimp only at h; omega, ?_,
          hinv.disj, hinv.far, hinv.bal, hinv.W_lb, hinv.Y_loss, ?_,
          hinv.branch_sets, ?_, fun h => by dsimp only at h; omega,
          fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
          Or.inr (by dsimp only; omega)⟩
        · intro v hv
          dsimp only; rw [fsMaskOp_getD_union d.n _ _ v hv]; split_ifs <;> omega
        · dsimp only; rw [hC'_eq, Finset.inter_union_distrib_left]
          have hsum_le : ∑ v ∈ (W ∩ C) ∪ S, d.piNum v ≤
              (∑ v ∈ W ∩ C, d.piNum v) + ∑ v ∈ S, d.piNum v := fsSum_union_le _ _ _
          have h1 : 8 * M' * ∑ v ∈ W ∩ C, d.piNum v ≤ s.1.2.2.1 * d.piTotal := hinv.cov_loss
          calc 8 * M' * ∑ v ∈ (W ∩ C) ∪ S, d.piNum v
              ≤ 8 * M' * ((∑ v ∈ W ∩ C, d.piNum v) + ∑ v ∈ S, d.piNum v) :=
                Nat.mul_le_mul_left _ hsum_le
            _ = 8 * M' * (∑ v ∈ W ∩ C, d.piNum v) + 8 * M' * (∑ v ∈ S, d.piNum v) := Nat.mul_add _ _ _
            _ ≤ s.1.2.2.1 * d.piTotal + d.piTotal := by omega
            _ = (s.1.2.2.1 + 1) * d.piTotal := by ring
        · dsimp only; rw [hC'_eq]
          obtain ⟨vc, hvcY, hvc_far, hvc_cov⟩ := hinv.connectors
          let vc' : Fin (s.1.2.2.1 + 1) → Fin d.n := fun t =>
            if ht : t.val < s.1.2.2.1 then vc ⟨t.val, ht⟩ else vn
          refine ⟨vc', ?_, ?_, ?_⟩
          · intro t; dsimp only [vc']; split_ifs with ht
            · exact hvcY ⟨t.val, ht⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnY⟩
          · intro t₁ t₂ hne
            dsimp only [vc']
            by_cases h1t : t₁.val < s.1.2.2.1 <;> by_cases h2t : t₂.val < s.1.2.2.1
            · rw [dif_pos h1t, dif_pos h2t]
              exact hvc_far ⟨t₁.val, h1t⟩ ⟨t₂.val, h2t⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
            · rw [dif_pos h1t, dif_neg h2t]
              intro u hu w hw huw
              rw [Finset.mem_singleton] at hu hw; subst hu hw
              by_contra hle; push Not at hle
              have hmem : vn ∈ truncBall Γ d.ellReal (1 / 48) {vc ⟨t₁.val, h1t⟩} (11 * (1 / 48)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨vc ⟨t₁.val, h1t⟩, Finset.mem_singleton_self _, huw, hle⟩⟩
              have hvnC : vn ∈ C := hvc_cov ⟨t₁.val, h1t⟩ hmem
              have h1 := (Finset.mem_filter.mp hvnC).2; dsimp only [vn] at h1; omega
            · rw [dif_neg h1t, dif_pos h2t]
              intro u hu w hw huw
              rw [Finset.mem_singleton] at hu hw; subst hu hw
              by_contra hle; push Not at hle
              rw [vertexDist_symm] at hle
              have hmem : vn ∈ truncBall Γ d.ellReal (1 / 48) {vc ⟨t₂.val, h2t⟩} (11 * (1 / 48)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨vc ⟨t₂.val, h2t⟩, Finset.mem_singleton_self _, huw.symm, hle⟩⟩
              have hvnC : vn ∈ C := hvc_cov ⟨t₂.val, h2t⟩ hmem
              have h1 := (Finset.mem_filter.mp hvnC).2; dsimp only [vn] at h1; omega
            · exfalso; exact hne (Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega))
          · intro t; dsimp only [vc']; split_ifs with ht
            · exact (hvc_cov ⟨t.val, ht⟩).trans Finset.subset_union_left
            · exact Finset.subset_union_right

/-- Helper for `farSetsInv_step_loop1`: `cb.1.1 = 0` (`peelPair` on light components). -/
private theorem farSetsInv_step_loop1_light {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' J : ℕ} (hM' : 2 ≤ M') (hJ_eq : J = Nat.clog 2 (4 * M'))
    {s : FarSetsState} (hinv : FarSetsInv d Γ env M' J s)
    (hst0 : s.1.1.2.1 = 0)
    (hW_big : d.piTotal < 2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v)
    (hi_lt : s.1.2.1 < M')
    {UMask : List ℕ}
    (hU_iff : ∀ v : Fin d.n, UMask.getD v.val 0 = 1 ↔
      v ∈ truncBall Γ d.ellReal (1 / 48)
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) (1 / 96))
    (hhf0 : (compBFS (env, (M', UMask, s.2.2.2.2.1, s.2.2.2.1))).1.1 = 0) :
    let cb := compBFS (env, (M', UMask, s.2.2.2.2.1, s.2.2.2.1))
    let (_, (A', W')) := peelPair (env, (J, (cb.2.2.1, cb.2.2.2, s.2.2.1, s.2.2.2.1)))
    FarSetsInv d Γ env M' J
      (((s.1.1.1 - 1, 0, 0), s.1.2), (env, (A', W', s.2.2.2.2.1, s.2.2.2.2.2))) := by
  classical
  have hℓ : ∀ v : Fin d.n, 0 ≤ d.ellReal v := fun v => FarSetsRoundData.Valid.ellReal_nonneg v
  set A := Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1
  set W := Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1
  set Y := Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1
  set U := truncBall Γ d.ellReal (1 / 48) Y (1 / 96)
  have hY_sub_U : Y ⊆ U := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v, hv, SimpleGraph.Reachable.refl v, by rw [vertexDist_self _ hℓ]; norm_num⟩⟩
  set cb := compBFS (env, (M', UMask, s.2.2.2.2.1, s.2.2.2.1))
  obtain ⟨_, _, _, _, _, _, hcb_light⟩ := compBFS_spec hd hbi henv M' UMask s.2.2.2.2.1 s.2.2.2.1
  obtain ⟨⟨side, hs_part, hs_nU, hs_nY, hs_adj⟩, _, hs_heavy_imp⟩ := hcb_light hhf0
  have h3pi : 3 * d.piTotal < 8 * M' *
      ∑ v : Fin d.n, if UMask.getD v.val 0 = 1 ∧ s.2.2.2.2.1.getD v.val 0 = 1 ∧
          s.2.2.2.1.getD v.val 0 = 1 then d.piNum v else 0 := by
    have hYW_eq : (∑ v : Fin d.n, if UMask.getD v.val 0 = 1 ∧ s.2.2.2.2.1.getD v.val 0 = 1 ∧
          s.2.2.2.1.getD v.val 0 = 1 then d.piNum v else 0) = ∑ v ∈ Y ∩ W, d.piNum v := by
      rw [← Finset.sum_subset (Finset.subset_univ (Y ∩ W)) (fun v _ hv => by
        simp only [Finset.mem_inter, Y, W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [if_neg (fun h => hv ⟨h.2.1, h.2.2⟩)])]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hy, hw⟩ := Finset.mem_inter.mp hv
      rw [if_pos ⟨(hU_iff v).mpr (hY_sub_U hy), (Finset.mem_filter.mp hy).2,
        (Finset.mem_filter.mp hw).2⟩]
    rw [hYW_eq]
    have hsplit : ∑ v ∈ W, d.piNum v = (∑ v ∈ Y ∩ W, d.piNum v) + ∑ v ∈ W \ Y, d.piNum v := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hy : v ∈ Y <;> simp [hy]
    have hYloss : 8 * M' * ∑ v ∈ W \ Y, d.piNum v ≤ 3 * s.1.2.1 * d.piTotal := by
      convert hinv.Y_loss
    have hmul : 8 * M' * ∑ v ∈ W, d.piNum v =
        8 * M' * (∑ v ∈ Y ∩ W, d.piNum v) + 8 * M' * (∑ v ∈ W \ Y, d.piNum v) := by
      rw [hsplit, Nat.mul_add]
    have h4M : 4 * M' * d.piTotal < 8 * M' * ∑ v ∈ W, d.piNum v := by
      calc 4 * M' * d.piTotal
          < 4 * M' * (2 * ∑ v ∈ W, d.piNum v) := Nat.mul_lt_mul_of_pos_left hW_big (by omega)
        _ = 8 * M' * ∑ v ∈ W, d.piNum v := by ring
    have h3i : 3 * d.piTotal + 3 * s.1.2.1 * d.piTotal ≤ 4 * M' * d.piTotal := by
      have hle : 3 + 3 * s.1.2.1 ≤ 4 * M' := by omega
      calc 3 * d.piTotal + 3 * s.1.2.1 * d.piTotal
          = (3 + 3 * s.1.2.1) * d.piTotal := by ring
        _ ≤ 4 * M' * d.piTotal := Nat.mul_le_mul_right _ hle
    omega
  obtain ⟨hs1_heavy, hs2_heavy⟩ := hs_heavy_imp h3pi
  set S1 := Finset.univ.filter fun v : Fin d.n => cb.2.2.1.getD v.val 0 = 1
  set S2 := Finset.univ.filter fun v : Fin d.n => cb.2.2.2.getD v.val 0 = 1
  have hS1_eq : (∑ v : Fin d.n, if cb.2.2.1.getD v.val 0 = 1 ∧ s.2.2.2.1.getD v.val 0 = 1
      then d.piNum v else 0) = ∑ v ∈ S1 ∩ W, d.piNum v := by
    rw [← Finset.sum_subset (Finset.subset_univ (S1 ∩ W)) (fun v _ hv => by
      simp only [Finset.mem_inter, S1, W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [if_neg (fun h => hv h)])]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
    rw [if_pos ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩]
  have hS2_eq : (∑ v : Fin d.n, if cb.2.2.2.getD v.val 0 = 1 ∧ s.2.2.2.1.getD v.val 0 = 1
      then d.piNum v else 0) = ∑ v ∈ S2 ∩ W, d.piNum v := by
    rw [← Finset.sum_subset (Finset.subset_univ (S2 ∩ W)) (fun v _ hv => by
      simp only [Finset.mem_inter, S2, W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [if_neg (fun h => hv h)])]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
    rw [if_pos ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩]
  rw [hS1_eq] at hs1_heavy; rw [hS2_eq] at hs2_heavy
  have hfar12 : FarInTrunc Γ d.ellReal (1 / 48) (1 / 48) S1 S2 :=
    compBFS_farInTrunc hd (fun v => by simp [Y]) hU_iff hs_part hs_nU hs_nY hs_adj
  have hpp := peelPair_spec hd hbi henv hM' hJ_eq
    (S1Mask := cb.2.2.1) (S2Mask := cb.2.2.2) (AMask := s.2.2.1) (WMask := s.2.2.2.1)
    (fun v => by simp [S1]) (fun v => by simp [S2]) (fun v => by simp [A]) (fun v => by simp [W])
    hinv.disj hinv.far hinv.bal hfar12 hs1_heavy hs2_heavy
  dsimp only at hpp ⊢
  obtain ⟨_, _, _, _, _, hW'_sub, hdisj', hfar', hbal', hW'_half, hA'_inc⟩ := hpp
  have hres := farSetsInv_of_peel hd hinv hst0 hW_big hW'_sub hdisj' hfar' hbal' hW'_half hA'_inc
  simpa only [hinv.env_eq] using hres

private theorem fsDistMask_getD_le_one (n c b : ℕ) (dist : List ℕ) (v : ℕ) (hv : v < n) :
    (fsDistMask ((n, c, b), dist)).getD v 0 ≤ 1 := by
  rw [fsDistMask, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
  unfold fsDistMaskWord; dsimp only; split_ifs <;> omega

/-- Helper for `farSetsInv_step_loop1`: advancing `i := i + 1` and shrinking `Y' := (Y ∩ B5) \ B4`. -/
private theorem farSetsInv_step_loop1_advance {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} {env : FSGraphEnv} {M' J : ℕ}
    {s : FarSetsState} (hinv : FarSetsInv d Γ env M' J s)
    (hst0 : s.1.1.2.1 = 0) (hi_lt : s.1.2.1 < M')
    {hStart hEnd hi : ℕ} {compQ B4Mask B5Mask : List ℕ} {qv : Fin d.n}
    (hhi1 : 1 ≤ hi) (hhi2 : 2 ≤ hi) (hhi_le : hi ≤ hEnd - hStart)
    (hq_eq : qv.val = compQ.getD (hStart + hi - 1) 0)
    (hq_lt : ∀ k, hStart ≤ k → k < hEnd → compQ.getD k 0 < d.n)
    (hq_inj : ∀ k₁, hStart ≤ k₁ → k₁ < hEnd → ∀ k₂, hStart ≤ k₂ → k₂ < hEnd →
      compQ.getD k₁ 0 = compQ.getD k₂ 0 → k₁ = k₂)
    (hq_par : ∀ k, hStart < k → k < hEnd →
      ∃ p, hStart ≤ p ∧ p < k ∧
        ∃ (hp : compQ.getD p 0 < d.n) (hk : compQ.getD k 0 < d.n),
          (fsTruncG d Γ).Adj ⟨compQ.getD p 0, hp⟩ ⟨compQ.getD k 0, hk⟩)
    (hXnew_sub_U : compPrefixSet d.n compQ hStart hi ⊆
      truncBall Γ d.ellReal (1 / 48)
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) (1 / 96))
    (hB4_iff : ∀ v : Fin d.n, B4Mask.getD v.val 0 = 1 ↔
      v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart hi) (1 / 12))
    (hB5_iff : ∀ v : Fin d.n, B5Mask.getD v.val 0 = 1 ↔
      v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart hi) (5 * (1 / 48)))
    (hB4_01 : ∀ v < d.n, B4Mask.getD v 0 ≤ 1)
    (hPhi_min : 8 * M' *
      ∑ v ∈ truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart (hi - 1)) (1 / 12) ∩
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v ≤ d.piTotal)
    (hSq_light : 8 * M' *
      ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1) ∩
        truncBall Γ d.ellReal (1 / 48) {qv} (11 * (1 / 48)), d.piNum v ≤ d.piTotal)
    (hR_light : 8 * M' *
      ∑ v ∈ ((Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1) \
        truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart hi) (5 * (1 / 48))) ∩
        (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v ≤ d.piTotal) :
    let Y'Mask := fsMaskOp ((d.n, 1), (fsMaskOp ((d.n, 0), (s.2.2.2.2.1, B5Mask)), B4Mask))
    FarSetsInv d Γ env M' J
      (((s.1.1.1 - 1, 0, 0), (s.1.2.1 + 1, s.1.2.2.1, M', J)),
       (env, (s.2.2.1, s.2.2.2.1, Y'Mask, s.2.2.2.2.2))) := by
  classical
  have hℓ : ∀ v : Fin d.n, 0 ≤ d.ellReal v := fun v => FarSetsRoundData.Valid.ellReal_nonneg v
  set W := Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1
  set Y := Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1
  set Xnew := compPrefixSet d.n compQ hStart hi
  set B4 := truncBall Γ d.ellReal (1 / 48) Xnew (1 / 12)
  set B5 := truncBall Γ d.ellReal (1 / 48) Xnew (5 * (1 / 48))
  set R := Y \ B5
  set Sq := W ∩ truncBall Γ d.ellReal (1 / 48) {qv} (11 * (1 / 48))
  set Y'Mask := fsMaskOp ((d.n, 1), (fsMaskOp ((d.n, 0), (s.2.2.2.2.1, B5Mask)), B4Mask))
  set Y' := (Y ∩ B5) \ B4
  have hY'_iff : ∀ v : Fin d.n, Y'Mask.getD v.val 0 = 1 ↔ v ∈ Y' := fun v => by
    rw [fsMaskOp_getD_diff d.n _ _ v.val v.isLt, fsMaskOp_getD_inter d.n _ _ v.val v.isLt,
      Finset.mem_sdiff, Finset.mem_inter]
    have hy1 : s.2.2.2.2.1.getD v.val 0 = 1 ↔ v ∈ Y := by simp [Y]
    have hb4_01 : B4Mask.getD v.val 0 ≤ 1 := hB4_01 v.val v.isLt
    have hb4_0 : B4Mask.getD v.val 0 = 0 ↔ v ∉ B4 := by rw [← hB4_iff v]; omega
    rw [← hy1, ← hB5_iff v, ← hb4_0]
    by_cases hc1 : s.2.2.2.2.1.getD v.val 0 = 1 ∧ B5Mask.getD v.val 0 = 1
    · rw [if_pos hc1]
      by_cases hc2 : B4Mask.getD v.val 0 = 0
      · rw [if_pos ⟨rfl, hc2⟩]; exact ⟨fun _ => ⟨hc1, hc2⟩, fun _ => rfl⟩
      · rw [if_neg (fun h => hc2 h.2)]; exact ⟨fun h => by omega, fun h => absurd h.2 hc2⟩
    · rw [if_neg hc1, if_neg (by omega)]
      exact ⟨fun h => by omega, fun h => absurd h.1 hc1⟩
  have hY'_eq : (Finset.univ.filter fun v : Fin d.n => Y'Mask.getD v.val 0 = 1) = Y' := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY'_iff]
  have hY'_sub_Y : Y' ⊆ Y := Finset.sdiff_subset.trans Finset.inter_subset_left
  have hrem2 := fsRem_ge_two hd hinv hst0
  have hpot := hinv.pot.resolve_left (not_not.mpr hst0)
  have hXnew_split : Xnew ⊆ compPrefixSet d.n compQ hStart (hi - 1) ∪ {qv} := by
    intro v hv
    obtain ⟨k, hk, hkEq⟩ := (Finset.mem_filter.mp hv).2
    by_cases hkl : k < hi - 1
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hkl, hkEq⟩⟩)
    · have hke : k = hi - 1 := by omega
      subst hke
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext (by
        rw [hq_eq, Nat.add_sub_assoc (by omega : 1 ≤ hi)]; exact hkEq.symm)))
  have hB4_sub : B4 ∩ W ⊆
      (truncBall Γ d.ellReal (1 / 48) (compPrefixSet d.n compQ hStart (hi - 1)) (1 / 12) ∩ W) ∪ Sq := by
    intro v hv
    obtain ⟨hvB4, hvW⟩ := Finset.mem_inter.mp hv
    obtain ⟨x, hx, hxv, hdxv⟩ := (Finset.mem_filter.mp hvB4).2
    rcases Finset.mem_union.mp (hXnew_split hx) with hxP | hxQ
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxP, hxv, hdxv⟩⟩, hvW⟩)
    · rw [Finset.mem_singleton] at hxQ; subst x
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvW,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨qv, Finset.mem_singleton_self _, hxv, by linarith⟩⟩⟩)
  have hWY'_sub : W \ Y' ⊆ (W \ Y) ∪ (R ∩ W) ∪ (B4 ∩ W) := by
    intro v hv
    obtain ⟨hvW, hvNY'⟩ := Finset.mem_sdiff.mp hv
    by_cases hvY : v ∈ Y
    · by_cases hvB5 : v ∈ B5
      · by_cases hvB4 : v ∈ B4
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvB4, hvW⟩)
        · exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvY, hvB5⟩, hvB4⟩) hvNY'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvY, hvB5⟩, hvW⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvW, hvY⟩))
  have hB4W_le : 8 * M' * ∑ v ∈ B4 ∩ W, d.piNum v ≤ 2 * d.piTotal := by
    have h1 := (Finset.sum_le_sum_of_subset hB4_sub).trans (fsSum_union_le _ _ d.piNum)
    calc 8 * M' * ∑ v ∈ B4 ∩ W, d.piNum v
        ≤ 8 * M' * ((∑ v ∈ truncBall Γ d.ellReal (1 / 48)
            (compPrefixSet d.n compQ hStart (hi - 1)) (1 / 12) ∩ W, d.piNum v) +
            ∑ v ∈ Sq, d.piNum v) := Nat.mul_le_mul_left _ h1
      _ = 8 * M' * (∑ v ∈ truncBall Γ d.ellReal (1 / 48)
            (compPrefixSet d.n compQ hStart (hi - 1)) (1 / 12) ∩ W, d.piNum v) +
          8 * M' * ∑ v ∈ Sq, d.piNum v := Nat.mul_add _ _ _
      _ ≤ d.piTotal + d.piTotal := by omega
      _ = 2 * d.piTotal := by ring
  have hY'_loss : 8 * M' * ∑ v ∈ W \ Y', d.piNum v ≤ 3 * (s.1.2.1 + 1) * d.piTotal := by
    have h1 := (Finset.sum_le_sum_of_subset hWY'_sub).trans (fsSum_union_le _ _ d.piNum)
    have h2 := fsSum_union_le (W \ Y) (R ∩ W) d.piNum
    have h3 : 8 * M' * ∑ v ∈ W \ Y, d.piNum v ≤ 3 * s.1.2.1 * d.piTotal := by convert hinv.Y_loss
    calc 8 * M' * ∑ v ∈ W \ Y', d.piNum v
        ≤ 8 * M' * ((∑ v ∈ W \ Y, d.piNum v) + (∑ v ∈ R ∩ W, d.piNum v) +
            ∑ v ∈ B4 ∩ W, d.piNum v) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 * M' * (∑ v ∈ W \ Y, d.piNum v) + 8 * M' * (∑ v ∈ R ∩ W, d.piNum v) +
          8 * M' * (∑ v ∈ B4 ∩ W, d.piNum v) := by ring
      _ ≤ 3 * s.1.2.1 * d.piTotal + d.piTotal + 2 * d.piTotal := by omega
      _ = 3 * (s.1.2.1 + 1) * d.piTotal := by ring
  have hcb_conn := compBFS_prefix_connected
    (fun k hk1 hk2 => hq_lt k hk1 (by omega))
    (fun k₁ h1 h2 k₂ h3 h4 => hq_inj k₁ h1 (by omega) k₂ h3 (by omega))
    (fun k hk1 hk2 => hq_par k hk1 (by omega)) hhi1 hhi_le
  rw [fsTruncGraph_eq_fsTruncG d hd Γ] at hcb_conn
  have hXnew_ell : ∀ u ∈ Xnew, d.ellReal u ≤ 1 / 48 := by
    intro u hu
    have hu0 : (⟨compQ.getD hStart 0, hq_lt hStart le_rfl (by omega)⟩ : Fin d.n) ∈ Xnew :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega, by simp⟩⟩
    have hu1 : (⟨compQ.getD (hStart + 1) 0, hq_lt (hStart + 1) (by omega) (by omega)⟩ : Fin d.n) ∈ Xnew :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega, rfl⟩⟩
    have hne01 : (⟨compQ.getD hStart 0, hq_lt hStart le_rfl (by omega)⟩ : Fin d.n) ≠
        ⟨compQ.getD (hStart + 1) 0, hq_lt (hStart + 1) (by omega) (by omega)⟩ := by
      intro heq
      have hEqV : compQ.getD hStart 0 = compQ.getD (hStart + 1) 0 := congrArg Fin.val heq
      have := hq_inj hStart le_rfl (by omega) (hStart + 1) (by omega) (by omega) hEqV
      omega
    obtain ⟨w, hw, huw_ne⟩ : ∃ w ∈ Xnew, u ≠ w := by
      by_cases hu_eq : u = ⟨compQ.getD hStart 0, hq_lt hStart le_rfl (by omega)⟩
      · exact ⟨_, hu1, hu_eq ▸ hne01⟩
      · exact ⟨_, hu0, hu_eq⟩
    have hreach_ind := hcb_conn.2 ⟨u, hu⟩ ⟨w, hw⟩
    have hreach : (truncGraph Γ d.ellReal (1 / 48)).Reachable u w := by
      obtain ⟨p⟩ := hreach_ind
      exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
    exact fsTrunc_ell_le_of_reachable_ne hreach huw_ne
  refine ⟨rfl, rfl, rfl, Nat.zero_le 3, by dsimp only; omega, hinv.j_le,
    fun _ => hinv.loop1_j0 hi_lt, hinv.cov_01,
    hinv.disj, hinv.far, hinv.bal, hinv.W_lb, ?_, hinv.cov_loss, ?_, ?_,
    fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
    fun h => by dsimp only at h; omega, Or.inr (by dsimp only; omega)⟩
  · dsimp only; rw [hY'_eq]; convert hY'_loss
  · dsimp only; rw [hY'_eq]
    obtain ⟨X, hX_ne, hX_ell, hX_conn, hX_far, hYX_far, hYX_ball⟩ := hinv.branch_sets
    let X' : Fin (s.1.2.1 + 1) → Finset (Fin d.n) := fun k =>
      if hk : k.val < s.1.2.1 then X ⟨k.val, hk⟩ else Xnew
    refine ⟨X', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp only [X']; split_ifs with hk
      · exact hX_ne ⟨k.val, hk⟩
      · exact hcb_conn.1
    · intro k; dsimp only [X']; split_ifs with hk
      · exact hX_ell ⟨k.val, hk⟩
      · exact hXnew_ell
    · intro k; by_cases hk : k.val < s.1.2.1
      · have hXk : X' k = X ⟨k.val, hk⟩ := dif_pos hk
        rw [hXk]; exact hX_conn ⟨k.val, hk⟩
      · have hXk : X' k = compPrefixSet d.n compQ hStart hi := dif_neg hk
        rw [hXk]; exact hcb_conn.2
    · intro k₁ k₂ hne
      dsimp only [X']
      have hfar_new : ∀ k : Fin s.1.2.1,
          FarInTrunc Γ d.ellReal (1 / 48) (3 * (1 / 48)) (X k) Xnew := by
        intro k u hu w hw huw
        obtain ⟨y, hyY, hyw, hdyw⟩ := (Finset.mem_filter.mp (hXnew_sub_U hw)).2
        have hyu : (truncGraph Γ d.ellReal (1 / 48)).Reachable y u := hyw.trans huw.symm
        have hgt := hYX_far k y hyY u hu hyu
        have htri := vertexDist_triangle (truncGraph Γ d.ellReal (1 / 48)) hℓ hyw huw.symm
        rw [vertexDist_symm (truncGraph Γ d.ellReal (1 / 48)) d.ellReal w u] at htri
        linarith
      by_cases h1k : k₁.val < s.1.2.1 <;> by_cases h2k : k₂.val < s.1.2.1
      · rw [dif_pos h1k, dif_pos h2k]
        exact hX_far ⟨k₁.val, h1k⟩ ⟨k₂.val, h2k⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
      · rw [dif_pos h1k, dif_neg h2k]; exact hfar_new ⟨k₁.val, h1k⟩
      · rw [dif_neg h1k, dif_pos h2k]
        intro u hu w hw huw
        rw [vertexDist_symm]
        exact hfar_new ⟨k₂.val, h2k⟩ w hw u hu huw.symm
      · exfalso; exact hne (Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
    · intro k; dsimp only [X']; split_ifs with hk
      · intro u hu w hw huw
        exact hYX_far ⟨k.val, hk⟩ u (hY'_sub_Y hu) w hw huw
      · intro u hu w hw huw
        have huNB4 := (Finset.mem_sdiff.mp hu).2
        by_contra hle; push Not at hle
        rw [vertexDist_symm] at hle
        exact huNB4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨w, hw, huw.symm, by linarith⟩⟩)
    · intro k; dsimp only [X']; split_ifs with hk
      · exact hY'_sub_Y.trans (hYX_ball ⟨k.val, hk⟩)
      · exact Finset.sdiff_subset.trans Finset.inter_subset_right
  · dsimp only; rw [hY'_eq]
    have hj0 : s.1.2.2.1 = 0 := hinv.loop1_j0 hi_lt
    refine ⟨fun t => Fin.elim0 (hj0 ▸ t), fun t => Fin.elim0 (hj0 ▸ t),
      fun t => Fin.elim0 (hj0 ▸ t), fun t => Fin.elim0 (hj0 ▸ t)⟩

/-- Preservation of `FarSetsInv` under Loop 1 (`i < M'`, `2 * mass(W) > piTotal`). -/
private theorem farSetsInv_step_loop1 {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' J : ℕ} (hM' : 2 ≤ M') (hJ_eq : J = Nat.clog 2 (4 * M'))
    {s : FarSetsState} (hinv : FarSetsInv d Γ env M' J s)
    (hst0 : s.1.1.2.1 = 0)
    (hW_big : d.piTotal < 2 * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1), d.piNum v)
    (hi_lt : s.1.2.1 < M') :
    FarSetsInv d Γ env M' J (fsStepLoop1 s) := by
  classical
  have hℓ : ∀ v : Fin d.n, 0 ≤ d.ellReal v := fun v => FarSetsRoundData.Valid.ellReal_nonneg v
  have heD_Rpos : (0 : ℝ) < (d.ellDen : ℝ) := by
    exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen)
  have h96 : (d.ellDen : ℝ) / (2 * ((48 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 1 / 96 := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  have h14 : (d.ellDen : ℝ) / (2 * ((2 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 1 / 4 := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  have h12 : (d.ellDen : ℝ) / (2 * ((6 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 1 / 12 := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  have h548 : ((5 * d.ellDen : ℕ) : ℝ) / (2 * ((24 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 5 * (1 / 48) := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  have h1148 : ((11 * d.ellDen : ℕ) : ℝ) / (2 * ((24 : ℕ) : ℝ) * (d.ellDen : ℝ)) = 11 * (1 / 48) := by
    push_cast; field_simp [ne_of_gt heD_Rpos]; ring
  set A := Finset.univ.filter fun v : Fin d.n => s.2.2.1.getD v.val 0 = 1
  set W := Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1
  set Y := Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.1.getD v.val 0 = 1
  set C := Finset.univ.filter fun v : Fin d.n => s.2.2.2.2.2.getD v.val 0 = 1
  have henv_s : s.2.1 = env := hinv.env_eq
  have hM'_s : s.1.2.2.2.1 = M' := hinv.M'_eq
  have hJ_s : s.1.2.2.2.2 = J := hinv.J_eq
  set Ycl := fsCloneMask (d.n, s.2.2.2.2.1)
  have hYcl_iff : ∀ v : Fin d.n, Ycl.getD v.val 0 = 1 ↔ v ∈ Y := fun v => by
    rw [fsCloneMask_getD d.n _ v.val v.isLt]; simp [Y]
  set distU := msDijkstra (env, (1, Ycl))
  set UMask := fsDistMask ((d.n, 48, d.ellDen), distU)
  set U := truncBall Γ d.ellReal (1 / 48) Y (1 / 96)
  have hU_iff : ∀ v : Fin d.n, UMask.getD v.val 0 = 1 ↔ v ∈ U := fun v => by
    have h := fsDistMask_truncBall_iff hd hbi henv hYcl_iff 48 d.ellDen (by omega) (by omega) v
    rwa [h96] at h
  set cb := compBFS (env, (M', UMask, s.2.2.2.2.1, s.2.2.2.1))
  have hcb_spec := compBFS_spec hd hbi henv M' UMask s.2.2.2.2.1 s.2.2.2.1
  dsimp only at hcb_spec
  obtain ⟨hhf01, _, _, _, _, hcb_heavy, _⟩ := hcb_spec
  have hprep : fsStepLoop1PrepFn s = (cb, s) := by
    unfold fsStepLoop1PrepFn; dsimp only; rw [henv_s, henv.n_eq, henv.ellDen_eq, hM'_s]
  unfold fsStepLoop1; rw [hprep]; dsimp only
  by_cases hhf0 : cb.1.1 = 0
  · rw [if_pos hhf0, henv_s, hJ_s]
    exact farSetsInv_step_loop1_light hd hbi henv hM' hJ_eq hinv hst0 hW_big hi_lt hU_iff hhf0
  · -- Heavy component: `fsL1B1Fn (cb, s)`
    rw [if_neg hhf0]
    have hhf1 : cb.1.1 = 1 := by have hle : cb.1.1 ≤ 1 := hhf01; omega
    obtain ⟨hhs_lt, hhe_le, hq_memU, hq_inj, hq_par, hcomp_heavy⟩ := hcb_heavy hhf1
    set hStart := cb.1.2.1; set hEnd := cb.1.2.2; set compQ := cb.2.1
    set Cfull := compPrefixSet d.n compQ hStart (hEnd - hStart)
    have hCfull_heavy : d.piTotal < 8 * M' *
        ∑ v ∈ truncBall Γ d.ellReal (1 / 48) Cfull (1 / 12) ∩ W, d.piNum v := by
      have hsub : (Cfull.filter fun v => s.2.2.2.2.1.getD v.val 0 = 1 ∧ s.2.2.2.1.getD v.val 0 = 1) ⊆
          truncBall Γ d.ellReal (1 / 48) Cfull (1 / 12) ∩ W := by
        intro v hv
        obtain ⟨hvC, _, hvW⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨v, hvC, SimpleGraph.Reachable.refl v, by rw [vertexDist_self _ hℓ]; norm_num⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvW⟩⟩
      have hle : (∑ v ∈ Cfull, if s.2.2.2.2.1.getD v.val 0 = 1 ∧ s.2.2.2.1.getD v.val 0 = 1
          then d.piNum v else 0) ≤
          ∑ v ∈ truncBall Γ d.ellReal (1 / 48) Cfull (1 / 12) ∩ W, d.piNum v := by
        rw [← Finset.sum_filter]; exact Finset.sum_le_sum_of_subset hsub
      exact lt_of_lt_of_le hcomp_heavy (Nat.mul_le_mul_left _ hle)
    have hpb := prefixBSearch_spec hd hbi henv M' hStart hEnd compQ s.2.2.2.1 W
      (fun v => by simp [W]) hhs_lt hhe_le
      (fun k hk1 hk2 => (hq_memU k hk1 hk2).1) hq_inj hCfull_heavy
    dsimp only at hpb
    set pb := prefixBSearch (env, ((M', hStart, hEnd), (compQ, s.2.2.2.1)))
    set hi := pb.1; set q := pb.2
    obtain ⟨hhi1, hhi_le, hq_eq, hq_lt, hPhi_heavy, hPhi_min⟩ := hpb
    set qv : Fin d.n := ⟨q, hq_lt⟩
    set distQ := msDijkstra (env, (1, fsSingleMask (d.n, q)))
    have hqball14 : ∀ v : Fin d.n, (fsDistMask ((d.n, 2, d.ellDen), distQ)).getD v.val 0 = 1 ↔
        v ∈ truncBall Γ d.ellReal (1 / 48) {qv} (1 / 4) := fun v => by
      have h := fsDistMask_truncBall_iff hd hbi henv (fsSingleMask_iff d.n q hq_lt)
        2 d.ellDen (by omega) (by omega) v
      rwa [h14] at h
    have hm12_eq : fsMaskMassFn (d.n, fsDistMask ((d.n, 2, d.ellDen), distQ), env.2.2.2.2.1) =
        ∑ v ∈ truncBall Γ d.ellReal (1 / 48) {qv} (1 / 4), d.piNum v :=
      fsMaskMass_finset_eq henv _ _ hqball14
    unfold fsL1B1Fn fsL1B1PrepFn fsL1B2Fn; dsimp only
    rw [henv_s, henv.n_eq, henv.ellDen_eq, henv.piTotal_eq, hM'_s, hm12_eq]
    by_cases h12q : d.piTotal ≤ 4 * ∑ v ∈ truncBall Γ d.ellReal (1 / 48) {qv} (1 / 4), d.piNum v
    · rw [if_pos h12q]
      refine ⟨henv_s, hM'_s, hJ_s, by dsimp only; omega, hinv.i_le, hinv.j_le,
        hinv.loop1_j0, hinv.cov_01,
        hinv.disj, hinv.far, hinv.bal, hinv.W_lb, hinv.Y_loss, hinv.cov_loss,
        hinv.branch_sets, hinv.connectors, fun _ => ⟨hq_lt, h12q⟩,
        fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
        Or.inl (by dsimp only; omega)⟩
    · rw [if_neg h12q]
      have hqball11 : ∀ v : Fin d.n,
          (fsDistMask ((d.n, 24, 11 * d.ellDen), distQ)).getD v.val 0 = 1 ↔
          v ∈ truncBall Γ d.ellReal (1 / 48) {qv} (11 * (1 / 48)) := fun v => by
        have h := fsDistMask_truncBall_iff hd hbi henv (fsSingleMask_iff d.n q hq_lt)
          24 (11 * d.ellDen) (by omega) (by omega) v
        rwa [h1148] at h
      set b11q := fsDistMask ((d.n, 24, 11 * d.ellDen), distQ)
      set SqMask := fsMaskOp ((d.n, 0), (s.2.2.2.1, b11q))
      set Sq := W ∩ truncBall Γ d.ellReal (1 / 48) {qv} (11 * (1 / 48))
      have hSq_iff : ∀ v : Fin d.n, SqMask.getD v.val 0 = 1 ↔ v ∈ Sq := fun v => by
        rw [fsMaskOp_getD_inter d.n _ _ v.val v.isLt, Finset.mem_inter]
        have hw1 : s.2.2.2.1.getD v.val 0 = 1 ↔ v ∈ W := by simp [W]
        rw [← hw1, ← hqball11 v]
        by_cases hc : s.2.2.2.1.getD v.val 0 = 1 ∧ b11q.getD v.val 0 = 1
        · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
        · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
      have hm11_eq : fsMaskMassFn (d.n, SqMask, env.2.2.2.2.1) = ∑ v ∈ Sq, d.piNum v :=
        fsMaskMass_finset_eq henv _ _ hSq_iff
      unfold fsL1B3Fn; dsimp only
      rw [henv_s, henv.n_eq, henv.ellDen_eq, henv.piTotal_eq, hM'_s, hJ_s, hm11_eq]
      by_cases hseed : hi ≤ 1 ∨ d.piTotal < 8 * M' * ∑ v ∈ Sq, d.piNum v
      · rw [if_pos hseed]
        have hSq_heavy : d.piTotal < 8 * M' * ∑ v ∈ Sq, d.piNum v := by
          rcases hseed with hhi_le1 | hheavy
          · have hhi_eq1 : hi = 1 := by omega
            have hP1 : compPrefixSet d.n compQ hStart hi = {qv} := by
              ext v
              simp only [compPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, hhi_eq1]
              constructor
              · rintro ⟨k, hk, hkEq⟩
                have hk0 : k = 0 := by omega
                subst hk0; apply Fin.ext; dsimp only [qv]; rw [hq_eq, hhi_eq1]; simpa using hkEq.symm
              · rintro rfl
                exact ⟨0, by omega, by dsimp only [qv]; rw [hq_eq, hhi_eq1]; simp⟩
            rw [hP1] at hPhi_heavy
            have hsub : truncBall Γ d.ellReal (1 / 48) {qv} (1 / 12) ∩ W ⊆ Sq := by
              intro v hv
              obtain ⟨hvB, hvW⟩ := Finset.mem_inter.mp hv
              exact Finset.mem_inter.mpr ⟨hvW, fsTruncBall_mono Finset.Subset.rfl (by norm_num) hvB⟩
            exact lt_of_lt_of_le hPhi_heavy (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub))
          · exact hheavy
        have hSq_half : 2 * ∑ v ∈ W ∩ truncBall Γ d.ellReal (1 / 48) Sq (1 / 96), d.piNum v ≤
            ∑ v ∈ W, d.piNum v := by
          have hsub : W ∩ truncBall Γ d.ellReal (1 / 48) Sq (1 / 96) ⊆
              truncBall Γ d.ellReal (1 / 48) {qv} (1 / 4) := by
            intro w hw
            obtain ⟨u, huS, huw, hduw⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
            obtain ⟨q0, hq0, hqu, hdqu⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp huS).2).2
            rw [Finset.mem_singleton] at hq0; subst hq0
            have htri := vertexDist_triangle (truncGraph Γ d.ellReal (1 / 48)) hℓ hqu huw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨qv, Finset.mem_singleton_self _, hqu.trans huw, by linarith⟩⟩
          have hle := Finset.sum_le_sum_of_subset (f := d.piNum) hsub
          omega
        have hps := peelSeed_spec hd hbi henv hM' hJ_eq (AMask := s.2.2.1) (WMask := s.2.2.2.1) hSq_iff
          (fun v => by simp [A]) (fun v => by simp [W])
          hinv.disj hinv.far hinv.bal Finset.inter_subset_left hSq_heavy hSq_half
        dsimp only at hps
        obtain ⟨_, _, _, _, _, hW'_sub, hdisj', hfar', hbal', hW'_half, hA'_inc⟩ := hps
        have hA'_inc' : 8 * M' * ∑ v ∈ A, d.piNum v + d.piTotal <
            8 * M' * ∑ v ∈ (Finset.univ.filter fun v : Fin d.n =>
              (peelSeed (env, (J, (SqMask, s.2.2.1, s.2.2.2.1)))).2.1.getD v.val 0 = 1), d.piNum v := by
          have hm := Nat.mul_le_mul_left (8 * M') hA'_inc
          rw [Nat.mul_add] at hm; dsimp only [A]; omega
        have hres := farSetsInv_of_peel hd hinv hst0 hW_big hW'_sub hdisj' hfar' hbal' hW'_half hA'_inc'
        simpa only [henv_s, hM'_s, hJ_s] using hres
      · rw [if_neg hseed]
        have hhi2 : 2 ≤ hi := by omega
        have hSq_light : 8 * M' * ∑ v ∈ Sq, d.piNum v ≤ d.piTotal := by omega
        set Xnew := compPrefixSet d.n compQ hStart hi
        set XnewMask := fsPrefixMask ((d.n, hStart, hi), compQ)
        have hXnew_iff : ∀ v : Fin d.n, XnewMask.getD v.val 0 = 1 ↔ v ∈ Xnew := fun v => by
          have h := (fsPrefixMask_spec d.n hStart hi compQ
            (fun k hk => (hq_memU (hStart + k) (by omega) (by omega)).1)).2 v
          rw [h]; dsimp only [Xnew]; split_ifs with hv <;> simp [hv]
        set distX := msDijkstra (env, (1, XnewMask))
        set B4Mask := fsDistMask ((d.n, 6, d.ellDen), distX)
        set B5Mask := fsDistMask ((d.n, 24, 5 * d.ellDen), distX)
        set B4 := truncBall Γ d.ellReal (1 / 48) Xnew (1 / 12)
        set B5 := truncBall Γ d.ellReal (1 / 48) Xnew (5 * (1 / 48))
        have hB4_iff : ∀ v : Fin d.n, B4Mask.getD v.val 0 = 1 ↔ v ∈ B4 := fun v => by
          have h := fsDistMask_truncBall_iff hd hbi henv hXnew_iff 6 d.ellDen (by omega) (by omega) v
          rwa [h12] at h
        have hB5_iff : ∀ v : Fin d.n, B5Mask.getD v.val 0 = 1 ↔ v ∈ B5 := fun v => by
          have h := fsDistMask_truncBall_iff hd hbi henv hXnew_iff 24 (5 * d.ellDen) (by omega) (by omega) v
          rwa [h548] at h
        set RMask := fsMaskOp ((d.n, 1), (s.2.2.2.2.1, B5Mask))
        set R := Y \ B5
        have hR_iff : ∀ v : Fin d.n, RMask.getD v.val 0 = 1 ↔ v ∈ R := fun v => by
          rw [fsMaskOp_getD_diff d.n _ _ v.val v.isLt, Finset.mem_sdiff]
          have hy1 : s.2.2.2.2.1.getD v.val 0 = 1 ↔ v ∈ Y := by simp [Y]
          have hb5_01 : B5Mask.getD v.val 0 ≤ 1 := fsDistMask_getD_le_one d.n 24 (5 * d.ellDen) distX v.val v.isLt
          have hb5_0 : B5Mask.getD v.val 0 = 0 ↔ v ∉ B5 := by
            rw [← hB5_iff v]; omega
          rw [← hy1, ← hb5_0]
          by_cases hc : s.2.2.2.2.1.getD v.val 0 = 1 ∧ B5Mask.getD v.val 0 = 0
          · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
          · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
        set RWMask := fsMaskOp ((d.n, 0), (RMask, s.2.2.2.1))
        have hRW_iff : ∀ v : Fin d.n, RWMask.getD v.val 0 = 1 ↔ v ∈ R ∩ W := fun v => by
          rw [fsMaskOp_getD_inter d.n _ _ v.val v.isLt, Finset.mem_inter]
          have hw1 : s.2.2.2.1.getD v.val 0 = 1 ↔ v ∈ W := by simp [W]
          rw [← hR_iff v, ← hw1]
          by_cases hc : RMask.getD v.val 0 = 1 ∧ s.2.2.2.1.getD v.val 0 = 1
          · rw [if_pos hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
          · rw [if_neg hc]; exact ⟨fun h => by omega, fun h => absurd h hc⟩
        have hmR_eq : fsMaskMassFn (d.n, RWMask, env.2.2.2.2.1) = ∑ v ∈ R ∩ W, d.piNum v :=
          fsMaskMass_finset_eq henv _ _ hRW_iff
        unfold fsL1B4Fn; dsimp only
        rw [henv_s, henv.n_eq, henv.piTotal_eq, hM'_s, hJ_s, hmR_eq]
        by_cases hRheavy : d.piTotal < 8 * M' * ∑ v ∈ R ∩ W, d.piNum v
        · rw [if_pos hRheavy]
          have hfar_B4R : FarInTrunc Γ d.ellReal (1 / 48) (1 / 48) B4 R := by
            intro u hu w hw huw
            obtain ⟨x, hx, hxu, hdxu⟩ := (Finset.mem_filter.mp hu).2
            have hwNotB5 := (Finset.mem_sdiff.mp hw).2
            by_contra hle; push Not at hle
            have htri := vertexDist_triangle (truncGraph Γ d.ellReal (1 / 48)) hℓ hxu huw
            exact hwNotB5 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨x, hx, hxu.trans huw, by linarith⟩⟩)
          have hpp := peelPair_spec hd hbi henv hM' hJ_eq
            (S1Mask := B4Mask) (S2Mask := RMask) (AMask := s.2.2.1) (WMask := s.2.2.2.1)
            hB4_iff hR_iff (fun v => by simp [A]) (fun v => by simp [W])
            hinv.disj hinv.far hinv.bal hfar_B4R hPhi_heavy hRheavy
          dsimp only at hpp
          obtain ⟨_, _, _, _, _, hW'_sub, hdisj', hfar', hbal', hW'_half, hA'_inc⟩ := hpp
          have hres := farSetsInv_of_peel hd hinv hst0 hW_big hW'_sub hdisj' hfar' hbal' hW'_half hA'_inc
          simpa only [henv_s, hM'_s, hJ_s] using hres
        · rw [if_neg hRheavy]
          have hXnew_sub_U : Xnew ⊆ U := by
            intro u hu
            obtain ⟨k, hk, hkEq⟩ := (Finset.mem_filter.mp hu).2
            have huU := (hq_memU (hStart + k) (by omega) (by omega)).2
            rw [hkEq] at huU
            exact (hU_iff u).mp huU
          exact farSetsInv_step_loop1_advance hd hinv hst0 hi_lt hhi1 hhi2 hhi_le hq_eq
            (fun k hk1 hk2 => (hq_memU k hk1 hk2).1) hq_inj hq_par hXnew_sub_U
            hB4_iff hB5_iff (fun v hv => fsDistMask_getD_le_one d.n 6 d.ellDen distX v hv)
            (hPhi_min hhi2) hSq_light (by dsimp only [R, Y, B5, W, Xnew] at hRheavy; omega)

/-- Preservation of `FarSetsInv` under one full `farSetsStep`. -/
private theorem farSetsInv_step {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' J : ℕ} (hM' : 2 ≤ M') (hJ_eq : J = Nat.clog 2 (4 * M'))
    {s : FarSetsState} (hinv : FarSetsInv d Γ env M' J s)
    (hflag0 : farSetsFlag s = 0) :
    FarSetsInv d Γ env M' J (farSetsStep s) := by
  have hst0 : s.1.1.2.1 = 0 := by
    unfold farSetsFlag at hflag0; split_ifs at hflag0 <;> omega
  set W := Finset.univ.filter fun v : Fin d.n => s.2.2.2.1.getD v.val 0 = 1
  have hmW_eq : fsMaskMassFn (d.n, s.2.2.2.1, env.2.2.2.2.1) = ∑ v ∈ W, d.piNum v :=
    fsMaskMass_finset_eq henv _ _ (fun v => by simp [W])
  unfold farSetsStep fsStepL1Or2Fn fsStepL2Or3Fn; dsimp only
  rw [hinv.env_eq, henv.n_eq, henv.piTotal_eq, hinv.M'_eq, hmW_eq]
  by_cases hW_done : 2 * ∑ v ∈ W, d.piNum v ≤ d.piTotal
  · rw [if_pos hW_done]
    refine ⟨hinv.env_eq, hinv.M'_eq, hinv.J_eq, by dsimp only; omega, hinv.i_le, hinv.j_le,
      hinv.loop1_j0, hinv.cov_01, hinv.disj, hinv.far, hinv.bal, hinv.W_lb, hinv.Y_loss,
      hinv.cov_loss, hinv.branch_sets, hinv.connectors, fun h => by dsimp only at h; omega,
      fun _ => hW_done, fun h => by dsimp only at h; omega, Or.inl (by dsimp only; omega)⟩
  · rw [if_neg hW_done]
    have hW_big : d.piTotal < 2 * ∑ v ∈ W, d.piNum v := by omega
    by_cases hi_lt : s.1.2.1 < M'
    · rw [if_pos hi_lt]
      exact farSetsInv_step_loop1 hd hbi henv hM' hJ_eq hinv hst0 hW_big hi_lt
    · rw [if_neg hi_lt]
      have hi_eq : s.1.2.1 = M' := by have := hinv.i_le; omega
      by_cases hj_lt : s.1.2.2.1 < M'
      · rw [if_pos hj_lt]
        exact farSetsInv_step_loop2 hd hbi henv hM' hJ_eq hinv hst0 hW_big hi_eq hj_lt
      · rw [if_neg hj_lt]
        have hj_eq : s.1.2.2.1 = M' := by have := hinv.j_le; omega
        refine ⟨hinv.env_eq, hinv.M'_eq, hinv.J_eq, le_rfl, hinv.i_le, hinv.j_le,
          hinv.loop1_j0, hinv.cov_01, hinv.disj, hinv.far, hinv.bal, hinv.W_lb, hinv.Y_loss,
          hinv.cov_loss, hinv.branch_sets, hinv.connectors, fun h => by dsimp only at h; omega,
          fun h => by dsimp only at h; omega, fun _ => ⟨hi_eq, hj_eq⟩, Or.inl (by dsimp only; omega)⟩

/-- Exact end-to-end specification of compiled `farSetsRun (env, M')`:
- `out.1 = env`, `J = Nat.clog 2 (4 * M')`, `status ∈ {1, 2, 3}`.
- If `status = 1`: `outQ < d.n` and `d.piTotal ≤ 4 * ∑ v ∈ B_Γ(outQ, 1/4), d.piNum v`.
- If `status = 2`: `A` and `W` satisfy `d.piTotal ≤ 4 * mass(A)`, `d.piTotal < 4 * mass(W)`,
  and `FarInTrunc Γ d.ellReal (1/48) (1 / (96 * J)) A W`.
- If `status = 3`: for EVERY finite simple graph `H : SimpleGraph (Fin h)` with `h ≤ M'` and
  `H.edgeFinset.card ≤ M'`, `IsInducedMinorOf H Γ`! -/
private theorem farSets_spec {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    {M' : ℕ} (hM' : 2 ≤ M') :
    let out := farSetsRun (env, M')
    let status := out.2.1.1; let outQ := out.2.1.2.1; let J := out.2.1.2.2
    let AMask := out.2.2.1; let WMask := out.2.2.2
    let A := Finset.univ.filter fun v : Fin d.n => AMask.getD v.val 0 = 1
    let W := Finset.univ.filter fun v : Fin d.n => WMask.getD v.val 0 = 1
    out.1 = env ∧ J = Nat.clog 2 (4 * M') ∧ (status = 1 ∨ status = 2 ∨ status = 3) ∧
    (status = 1 → ∃ hq : outQ < d.n,
      d.piTotal ≤ 4 * ∑ v ∈ truncBall Γ d.ellReal (1 / 48) {⟨outQ, hq⟩} (1 / 4), d.piNum v) ∧
    (status = 2 →
      d.piTotal ≤ 4 * ∑ v ∈ A, d.piNum v ∧
      d.piTotal < 4 * ∑ v ∈ W, d.piNum v ∧
      FarInTrunc Γ d.ellReal (1 / 48) (1 / (96 * (J : ℝ))) A W) ∧
    (status = 3 → ∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
      h ≤ M' → H.edgeFinset.card ≤ M' → IsInducedMinorOf H Γ) := by
  classical
  set J := Nat.clog 2 (4 * M')
  have hrun : ∀ k (s : FarSetsState), s.1.1.1 = k → FarSetsInv d Γ env M' J s →
      let fin := Countdown.run farSetsFlag farSetsStep k s
      farSetsFlag fin = 1 ∧ FarSetsInv d Γ env M' J fin := by
    intro k
    induction k with
    | zero =>
      intro s hrem hinv
      simp only [Countdown.run]
      have hst_ne0 : s.1.1.2.1 ≠ 0 := by
        intro hst0
        have := fsRem_ge_two hd hinv hst0; omega
      have hf1 : farSetsFlag s = 1 := by
        unfold farSetsFlag; rw [if_neg hst_ne0]
      exact ⟨hf1, hinv⟩
    | succ k ih =>
      intro s hrem hinv
      simp only [Countdown.run]
      by_cases hf0 : farSetsFlag s = 0
      · rw [if_pos hf0]
        have hrem' : (farSetsStep s).1.1.1 = k := by
          unfold farSetsStep fsStepL1Or2Fn fsStepL2Or3Fn; dsimp only
          split_ifs
          · dsimp only; omega
          · rw [(fsStepLoop1_props s).1]; omega
          · rw [(fsStepLoop2_props s).1]; omega
          · dsimp only; omega
        exact ih (farSetsStep s) hrem' (farSetsInv_step hd hbi henv hM' rfl hinv hf0)
      · rw [if_neg hf0]
        have hf1 : farSetsFlag s = 1 := by
          unfold farSetsFlag at hf0 ⊢; split_ifs at hf0 ⊢ <;> omega
        exact ⟨hf1, hinv⟩
  have hinit_inv : FarSetsInv d Γ env M' J (farSetsInit (env, M')) := by
    unfold farSetsInit; dsimp only
    rw [henv.n_eq]
    have hA0 : (Finset.univ.filter fun v : Fin d.n => (List.replicate d.n 0).getD v.val 0 = 1) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate]; omega
    have hW0 : (Finset.univ.filter fun v : Fin d.n => (List.replicate d.n 1).getD v.val 0 = 1) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate]
    have hpi_pos := hd.piTotal_pos
    refine ⟨rfl, rfl, rfl, Nat.zero_le 3, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by dsimp only at h; omega,
      fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega,
      Or.inr (by dsimp only; rw [hA0]; simp)⟩
    · intro v hv; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; exact Nat.zero_le 1
    · dsimp only; rw [hA0]; exact Finset.disjoint_empty_left _
    · dsimp only; rw [hA0]; intro u hu; exact absurd hu (Finset.notMem_empty u)
    · dsimp only; rw [hW0]; change d.piTotal - d.piTotal ≤ _; omega
    · dsimp only; rw [hW0]; change d.piTotal < 4 * d.piTotal; omega
    · dsimp only; rw [hW0, Finset.sdiff_self]; simp
    · dsimp only; rw [hA0, Finset.inter_empty]; simp
    · exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
        fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
    · exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  obtain ⟨hfl1, hfin⟩ := hrun (10 * M' + 2) (farSetsInit (env, M')) rfl hinit_inv
  unfold farSetsRun Countdown.output farSetsRem; dsimp only
  have hrem_init : (farSetsInit (env, M')).1.1.1 = 10 * M' + 2 := rfl
  rw [hrem_init]
  set fin := Countdown.run farSetsFlag farSetsStep (10 * M' + 2) (farSetsInit (env, M'))
  have hst_ne0 : fin.1.1.2.1 ≠ 0 := by
    intro h0; unfold farSetsFlag at hfl1; rw [if_pos h0] at hfl1; omega
  have hst_le := hfin.status_le
  refine ⟨hfin.env_eq, rfl, by omega, hfin.st1, ?_, ?_⟩
  · intro hst2
    have hW_le := hfin.st2 hst2
    have hbal := hfin.bal
    exact ⟨by omega, hfin.W_lb, hfin.far⟩
  · intro hst3 h H _ hhM heM
    obtain ⟨hiM, hjM⟩ := hfin.st3 hst3
    obtain ⟨X0, hX_ne, hX_ell, hX_conn, hX_far, hYX_far, hYX_ball⟩ := hfin.branch_sets
    obtain ⟨vc0, hvcY, hvc_far, _⟩ := hfin.connectors
    let X : Fin M' → Finset (Fin d.n) := fun k => X0 ⟨k.val, hiM.symm ▸ k.isLt⟩
    let vc : Fin M' → Fin d.n := fun t => vc0 ⟨t.val, hjM.symm ▸ t.isLt⟩
    have hℓ : ∀ w : Fin d.n, 0 ≤ d.ellReal w := fun w => FarSetsRoundData.Valid.ellReal_nonneg w
    have hv_le : ∀ t : Fin M', d.ellReal (vc t) ≤ 1 / 48 := by
      intro t
      have htY := hvcY ⟨t.val, hjM.symm ▸ t.isLt⟩
      have hk0 : 0 < fin.1.2.1 := by omega
      have htB := hYX_ball ⟨0, hk0⟩ htY
      obtain ⟨x, hx, hreach, _⟩ := (Finset.mem_filter.mp htB).2
      have hne : vc t ≠ x := by
        intro heq
        have hgt := hYX_far ⟨0, hk0⟩ (vc t) htY x hx (heq ▸ SimpleGraph.Reachable.refl (vc t))
        rw [heq, vertexDist_self _ hℓ] at hgt; linarith
      exact fsTrunc_ell_le_of_reachable_ne hreach.symm hne
    refine fatModel_isInducedMinorOf hhM heM hℓ (by norm_num : (0 : ℝ) < 1 / 48)
      X vc (fun k => hX_ne _) (fun k => hX_ell _) (fun k => hX_conn _)
      (fun k₁ k₂ hne => hX_far _ _ (fun h => hne (Fin.ext (Fin.mk.inj h))))
      hv_le (fun t₁ t₂ hne => hvc_far _ _ (fun h => hne (Fin.ext (Fin.mk.inj h))))
      (fun k t u hu w hw huw => by
        rw [Finset.mem_singleton] at hu; subst hu
        exact hYX_far _ (vc t) (hvcY _) w hw huw)
      (fun k t => by
        have htB := hYX_ball ⟨k.val, hiM.symm ▸ k.isLt⟩ (hvcY ⟨t.val, hjM.symm ▸ t.isLt⟩)
        obtain ⟨x, hx, hreach, hdist⟩ := (Finset.mem_filter.mp htB).2
        rw [vertexDist_symm] at hdist
        exact ⟨x, hx, hreach.symm, hdist⟩)

/-! ## Section 5: Compiled `O(n log(b_sc + 1))` Exact Integer Threshold Sweep (`fsSweepRegion`) -/

def fsMin (a b : ℕ) : ℕ := if a ≤ b then a else b
def fsMax (a b : ℕ) : ℕ := if a ≤ b then b else a

theorem fsMin_eq (a b : ℕ) : fsMin a b = min a b := by unfold fsMin; split_ifs <;> omega
theorem fsMax_eq (a b : ℕ) : fsMax a b = max a b := by unfold fsMax; split_ifs <;> omega

/-- Input to the compiled exact integer threshold sweep:
`((n, scale, a_sc, b_sc, piTot, kN, kD), (piList, distList, ellList))`. -/
private abbrev FSSweepIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def fsSweepLoWord (u : FSSweepIn) (v : ℕ) : ℕ :=
  let scale := u.1.2.1; let a_sc := u.1.2.2.1; let b_sc := u.1.2.2.2.1
  let h := fsMax a_sc (fsMin b_sc (scale * u.2.2.1.getD v 0))
  fsMax a_sc (h - scale * u.2.2.2.getD v 0)

private def fsSweepHiWord (u : FSSweepIn) (v : ℕ) : ℕ :=
  let scale := u.1.2.1; let a_sc := u.1.2.2.1; let b_sc := u.1.2.2.2.1
  let h := fsMax a_sc (fsMin b_sc (scale * u.2.2.1.getD v 0))
  fsMin b_sc (h + scale * u.2.2.2.getD v 0)

private def fsSweepFillWork (u : FSSweepIn) : ℕ := 3 * u.1.1 + 4
private instance : Growth fsSweepFillWork := by unfold fsSweepFillWork; infer_instance

private noncomputable def fsSweepLoFillReg :
    VerifiedRegion (fun u : FSSweepIn => (u, (List.range u.1.1).map (fsSweepLoWord u))) :=
  verified_bounded(Algorithm.fillRows (fun u : FSSweepIn => u.1.1) fsSweepLoWord,
    fsSweepFillWork, fill_cost (fun u : FSSweepIn => u.1.1) fsSweepLoWord)

private noncomputable def fsSweepHiFillReg :
    VerifiedRegion (fun u : FSSweepIn => (u, (List.range u.1.1).map (fsSweepHiWord u))) :=
  verified_bounded(Algorithm.fillRows (fun u : FSSweepIn => u.1.1) fsSweepHiWord,
    fsSweepFillWork, fill_cost (fun u : FSSweepIn => u.1.1) fsSweepHiWord)

private def fsEntWord (z : ℕ × List ℕ) (v : ℕ) : Entry := (z.2.getD v 0, (v, 0))
private def fsEntWork (z : ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth fsEntWork := by unfold fsEntWork; infer_instance

private noncomputable def fsBuildEntReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range z.1).map (fsEntWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ => z.1) fsEntWord,
    fsEntWork, fill_cost (fun z : ℕ × List ℕ => z.1) fsEntWord)

private def fsSortOneFn (z : (ℕ × ℕ) × List ℕ) : List ℕ × List Entry :=
  (z.2, radixSort z.1.2 ((List.range z.1.1).map (fsEntWord (z.1.1, z.2))))

private noncomputable def fsSortOneReg : VerifiedRegion fsSortOneFn :=
  ((verified_moving_action (fun z : (ℕ × ℕ) × List ℕ => ((z.1.1, z.2), z.1.2)))
    |>.thenDo (fsBuildEntReg.first ℕ)
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List Entry) × ℕ => ((z.2, z.1.2), z.1.1.2)))
    |>.thenDo (radixSortRegion.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : List Entry × List ℕ => (z.2, z.1))))
    |>.congr (fun _ => rfl)

private theorem fsSortOneReg_cost (z : (ℕ × ℕ) × List ℕ) :
    fsSortOneReg.plan.cost z ≤
      (z.1.2.log2 + 1) * (11 * z.1.1 + 20) + 3 * z.1.1 + 17 := by
  dsimp only [fsSortOneReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hrs := radixSortRegion_cost z.1.2 ((List.range z.1.1).map (fsEntWord (z.1.1, z.2)))
  simp only [List.length_map, List.length_range] at hrs
  change (((1 + (3 * z.1.1 + 4)) + 1) +
    radixSortRegion.plan.cost (z.1.2, (List.range z.1.1).map (fsEntWord (z.1.1, z.2)))) + 1 ≤ _
  omega

/-- State of the `4 * n + 2`-step two-pointer integer threshold sweep:
`(((rem, curT, pLo, pHi), (massA, massB, cntS), (bestFound, bestCard, bestT), (n, b_sc, piTot, kN, kD)),
  (piList, loS, hiS))`. -/
private abbrev FSSweepState :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) ×
  (List ℕ × List Entry × List Entry)

private def fsSweepRem (s : FSSweepState) : ℕ := s.1.1.1
private def fsSweepFlag (_s : FSSweepState) : ℕ := 0

private def fsSweepStep (s : FSSweepState) : FSSweepState :=
  let rem := s.1.1.1; let curT := s.1.1.2.1; let pLo := s.1.1.2.2.1; let pHi := s.1.1.2.2.2
  let massA := s.1.2.1.1; let massB := s.1.2.1.2.1; let cntS := s.1.2.1.2.2
  let bestFound := s.1.2.2.1.1; let bestCard := s.1.2.2.1.2.1; let bestT := s.1.2.2.1.2.2
  let n := s.1.2.2.2.1; let b_sc := s.1.2.2.2.2.1; let piTot := s.1.2.2.2.2.2.1
  let kN := s.1.2.2.2.2.2.2.1; let kD := s.1.2.2.2.2.2.2.2
  let piList := s.2.1; let loS := s.2.2.1; let hiS := s.2.2.2
  if curT < b_sc then
    if pLo < n ∧ (loS.getD pLo (0, (0, 0))).1 ≤ curT then
      let v := (loS.getD pLo (0, (0, 0))).2.1
      let pv := piList.getD v 0
      (((rem - 1, curT, pLo + 1, pHi), (massA, massB - pv, cntS + 1),
        (bestFound, bestCard, bestT), (n, b_sc, piTot, kN, kD)), (piList, loS, hiS))
    else if pHi < n ∧ (hiS.getD pHi (0, (0, 0))).1 ≤ curT then
      let v := (hiS.getD pHi (0, (0, 0))).2.1
      let pv := piList.getD v 0
      (((rem - 1, curT, pLo, pHi + 1), (fsMin (massA + pv) piTot, massB, cntS - 1),
        (bestFound, bestCard, bestT), (n, b_sc, piTot, kN, kD)), (piList, loS, hiS))
    else
      let bal := 8 * kN * massA ≤ (8 * kN - kD) * piTot ∧
        8 * kN * massB ≤ (8 * kN - kD) * piTot
      let take := bal ∧ (bestFound = 0 ∨ cntS < bestCard)
      let bestFound' := if take then 1 else bestFound
      let bestCard' := if take then fsMin cntS n else bestCard
      let bestT' := if take then curT else bestT
      let candLo := if pLo < n then (loS.getD pLo (0, (0, 0))).1 else b_sc
      let candHi := if pHi < n then (hiS.getD pHi (0, (0, 0))).1 else b_sc
      let nextT := fsMin b_sc (fsMin candLo candHi)
      (((rem - 1, nextT, pLo, pHi), (massA, massB, cntS),
        (bestFound', bestCard', bestT'), (n, b_sc, piTot, kN, kD)), (piList, loS, hiS))
  else
    (((rem - 1, curT, pLo, pHi), (massA, massB, cntS),
      (bestFound, bestCard, bestT), (n, b_sc, piTot, kN, kD)), (piList, loS, hiS))

private noncomputable def fsSweepStepReg : VerifiedRegion fsSweepStep :=
  verified_action(fsSweepStep)

private noncomputable def fsSweepProbe : CheckedProbe (Countdown.more fsSweepRem fsSweepFlag) :=
  compile_checked_probe(Countdown.more fsSweepRem fsSweepFlag)

private def fsSweepBound : IterationBound (Kernel.call fsSweepStep fsSweepStepReg.plan.cost) where
  cap := (Envelope.plus.thenDo Envelope.plus).thenDo (Envelope.linear 2)
  inv m t s :=
    0 < m ∧
    SizeOK (m + t) s.1.1.1 ∧ SizeOK m s.1.1.2.1 ∧
    SizeOK (m + t) s.1.1.2.2.1 ∧ SizeOK (m + t) s.1.1.2.2.2 ∧
    SizeOK m s.1.2.1.1 ∧ SizeOK m s.1.2.1.2.1 ∧ SizeOK (m + t) s.1.2.1.2.2 ∧
    SizeOK (2 * m) s.1.2.2.1.1 ∧ SizeOK (2 * m) s.1.2.2.1.2.1 ∧ SizeOK m s.1.2.2.1.2.2 ∧
    SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h111, h112⟩ := SizeOK.pair_iff.mp h11
    obtain ⟨h1121, h1122⟩ := SizeOK.pair_iff.mp h112
    obtain ⟨h11221, h11222⟩ := SizeOK.pair_iff.mp h1122
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1211, h1212⟩ := SizeOK.pair_iff.mp h121
    obtain ⟨h12121, h12122⟩ := SizeOK.pair_iff.mp h1212
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12211, h12212⟩ := SizeOK.pair_iff.mp h1221
    obtain ⟨h122121, h122122⟩ := SizeOK.pair_iff.mp h12212
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h1222221, h1222222⟩ := SizeOK.pair_iff.mp h122222
    obtain ⟨h12222221, h12222222⟩ := SizeOK.pair_iff.mp h1222222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h111; omega
    exact ⟨hm, h111.widen (by omega), h1121, h11221.widen (by omega), h11222.widen (by omega),
      h1211, h12121, h12122.widen (by omega), h12211.widen (by omega), h122121.widen (by omega),
      h122122, h12221, h122221, h1222221, h12222221, h12222222, h21, h221, h222⟩
  step := by
    intro m t s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hcurT, hpLo, hpHi, hmA, hmB, hcntS, hbf, hbc, hbt,
      hn, hbsc, hpiT, hkN, hkD, hpiL, hloS, hhiS⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hcurTv := SizeOK.nat_iff.mp hcurT
    have hpLov := SizeOK.nat_iff.mp hpLo
    have hpHiv := SizeOK.nat_iff.mp hpHi
    have hmBv := SizeOK.nat_iff.mp hmB
    have hcntSv := SizeOK.nat_iff.mp hcntS
    have hnv := SizeOK.nat_iff.mp hn
    have hbscv := SizeOK.nat_iff.mp hbsc
    have hpiTv := SizeOK.nat_iff.mp hpiT
    have hmin_lt : ∀ a b, b < m → fsMin a b < m := fun a b hb => by
      rw [fsMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hb
    have hmin_l_lt : ∀ a b, a < m → fsMin a b < m := fun a b ha => by
      rw [fsMin_eq]; exact lt_of_le_of_lt (min_le_left _ _) ha
    unfold fsSweepStep; dsimp only
    split_ifs <;> dsimp only <;>
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        by first | exact hcurT | exact SizeOK.nat_iff.mpr (hmin_l_lt _ _ hbscv),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        by first | exact hmA | exact SizeOK.nat_iff.mpr (hmin_lt _ _ hpiTv),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        by first | exact hbf | exact SizeOK.nat_iff.mpr (by omega),
        by first | exact hbc | exact SizeOK.nat_iff.mpr (by have := hmin_lt s.1.2.1.2.2 _ hnv; omega),
        by first | exact hbt | exact hcurT,
        hn, hbsc, hpiT, hkN, hkD, hpiL, hloS, hhiS⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hrem, hcurT, hpLo, hpHi, hmA, hmB, hcntS, hbf, hbc, hbt,
      hn, hbsc, hpiT, hkN, hkD, hpiL, hloS, hhiS⟩ := hst
    change SizeOK (m + m + (m + m) + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hcurT.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hpLo.widen (by omega), hpHi.widen (by omega)⟩⟩⟩,
         SizeOK.pair_iff.mpr
          ⟨SizeOK.pair_iff.mpr ⟨hmA.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hmB.widen (by omega), hcntS.widen (by omega)⟩⟩,
           SizeOK.pair_iff.mpr
            ⟨SizeOK.pair_iff.mpr ⟨hbf.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hbc.widen (by omega), hbt.widen (by omega)⟩⟩,
             SizeOK.pair_iff.mpr ⟨hn.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hbsc.widen (by omega),
               SizeOK.pair_iff.mpr ⟨hpiT.widen (by omega),
                SizeOK.pair_iff.mpr ⟨hkN.widen (by omega), hkD.widen (by omega)⟩⟩⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hpiL.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hloS.widen (by omega), hhiS.widen (by omega)⟩⟩⟩

private instance : Growth fsSweepRem := by unfold fsSweepRem; infer_instance

private noncomputable def fsSweepLoopReg :
    VerifiedRegion (Countdown.output fsSweepRem fsSweepFlag fsSweepStep) :=
  VerifiedRegion.countdown fsSweepRem fsSweepFlag fsSweepStep fsSweepStepReg fsSweepProbe
    (fun s _ => by unfold fsSweepRem fsSweepStep; dsimp only; split_ifs <;> rfl) fsSweepBound

private abbrev FSSweepPartCtx := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

private def fsSweepPartWord (c : FSSweepPartCtx) (v : ℕ) : ℕ × ℕ :=
  let bestFound := c.1.2.1; let bestT := c.1.2.2
  if bestFound = 0 then (0, 1)
  else if c.2.2.getD v 0 ≤ bestT then (1, 0)
  else if c.2.1.getD v 0 ≤ bestT then (0, 1)
  else (0, 0)

private def fsSweepPartWork (c : FSSweepPartCtx) : ℕ := 3 * c.1.1 + 4
private instance : Growth fsSweepPartWork := by unfold fsSweepPartWork; infer_instance

private noncomputable def fsSweepPartReg :
    VerifiedRegion (fun c : FSSweepPartCtx => (c, (List.range c.1.1).map (fsSweepPartWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : FSSweepPartCtx => c.1.1) fsSweepPartWord,
    fsSweepPartWork, fill_cost (fun c : FSSweepPartCtx => c.1.1) fsSweepPartWord)

/-- Pure end-to-end exact integer threshold sweep.
Returns `((bestFound, bestCard), part)`. -/
private def fsSweepRun (u : FSSweepIn) : (ℕ × ℕ) × List (ℕ × ℕ) :=
  let n := u.1.1; let a_sc := u.1.2.2.1; let b_sc := u.1.2.2.2.1
  let piTot := u.1.2.2.2.2.1; let kN := u.1.2.2.2.2.2.1; let kD := u.1.2.2.2.2.2.2
  let piList := u.2.1
  let loList := (List.range n).map (fsSweepLoWord u)
  let hiList := (List.range n).map (fsSweepHiWord u)
  let loS := radixSort b_sc ((List.range n).map (fsEntWord (n, loList)))
  let hiS := radixSort b_sc ((List.range n).map (fsEntWord (n, hiList)))
  let swFin := Countdown.output fsSweepRem fsSweepFlag fsSweepStep
    (((4 * n + 2, a_sc, 0, 0), (0, piTot, 0), (0, n, a_sc), (n, b_sc, piTot, kN, kD)),
     (piList, loS, hiS))
  let bestFound := swFin.1.2.2.1.1
  let bestCard := swFin.1.2.2.1.2.1
  let bestT := swFin.1.2.2.1.2.2
  let part := (List.range n).map (fsSweepPartWord ((n, bestFound, bestT), (loList, hiList)))
  ((bestFound, bestCard), part)

private noncomputable def fsSweepRegion : VerifiedRegion fsSweepRun :=
  let s1 := fsSweepLoFillReg
  let s2 := s1.thenDo (fsSweepHiFillReg.first (List ℕ))
  let s3 := s2.thenDo (verified_moving_action
    (fun z : (FSSweepIn × List ℕ) × List ℕ =>
      let u := z.1.1; let hiL := z.1.2; let loL := z.2
      (((u.1.1, u.1.2.2.2.1), loL),
       ((u.1.1, u.1.2.2.1, u.1.2.2.2.1, u.1.2.2.2.2.1, u.1.2.2.2.2.2.1, u.1.2.2.2.2.2.2),
        (u.2.1, hiL)))))
  let s4 := s3.thenDo (fsSortOneReg.first
    ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)))
  let s5 := s4.thenDo (verified_moving_action
    (fun z : (List ℕ × List Entry) × ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) =>
      let loL := z.1.1; let loS := z.1.2; let meta_s := z.2.1
      let piL := z.2.2.1; let hiL := z.2.2.2
      (((meta_s.1, meta_s.2.2.1), hiL), (meta_s, (piL, loL, loS)))))
  let s6 := s5.thenDo (fsSortOneReg.first
    ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List Entry)))
  let s7 := s6.thenDo (verified_moving_action
    (fun z : (List ℕ × List Entry) ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List Entry)) =>
      let hiL := z.1.1; let hiS := z.1.2
      let n := z.2.1.1; let a_sc := z.2.1.2.1; let b_sc := z.2.1.2.2.1
      let piTot := z.2.1.2.2.2.1; let kN := z.2.1.2.2.2.2.1; let kD := z.2.1.2.2.2.2.2
      let piL := z.2.2.1; let loL := z.2.2.2.1; let loS := z.2.2.2.2
      ((((4 * n + 2, a_sc, 0, 0), (0, piTot, 0), (0, n, a_sc), (n, b_sc, piTot, kN, kD)),
        (piL, loS, hiS)), (n, loL, hiL))))
  let s8 := s7.thenDo (fsSweepLoopReg.first (ℕ × List ℕ × List ℕ))
  let s9 := s8.thenDo (verified_moving_action
    (fun z : FSSweepState × (ℕ × List ℕ × List ℕ) =>
      let bf := z.1.1.2.2.1.1; let bc := z.1.1.2.2.1.2.1; let bt := z.1.1.2.2.1.2.2
      let n := z.2.1; let loL := z.2.2.1; let hiL := z.2.2.2
      (((n, bf, bt), (loL, hiL)), (bf, bc))))
  let s10 := s9.thenDo (fsSweepPartReg.first (ℕ × ℕ))
  let s11 := s10.thenDo (verified_moving_action
    (fun z : (FSSweepPartCtx × List (ℕ × ℕ)) × (ℕ × ℕ) => (z.2, z.1.2)))
  s11.congr (fun _ => rfl)

private theorem fsSweepRegion_cost (u : FSSweepIn) :
    let n := u.1.1; let b_sc := u.1.2.2.2.1
    fsSweepRegion.plan.cost u ≤
      2 * ((b_sc.log2 + 1) * (11 * n + 20)) + 27 * n + 60 := by
  dsimp only [fsSweepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hs1 := fsSortOneReg_cost ((u.1.1, u.1.2.2.2.1), (List.range u.1.1).map (fsSweepLoWord u))
  have hs2 := fsSortOneReg_cost ((u.1.1, u.1.2.2.2.1), (List.range u.1.1).map (fsSweepHiWord u))
  have hsw : ∀ st : FSSweepState, fsSweepLoopReg.plan.cost st ≤ 3 * st.1.1.1 + 1 := fun st => by
    have hc := fsCountdown_charge_le fsSweepFlag fsSweepStep fsSweepStepReg.plan.cost 1
      (fun _ => le_rfl) st.1.1.1 st
    change Countdown.charge fsSweepFlag fsSweepStep fsSweepStepReg.plan.cost st.1.1.1 st ≤ _
    omega
  have hsw0 := hsw
    (((4 * u.1.1 + 2, u.1.2.2.1, 0, 0), (0, u.1.2.2.2.2.1, 0), (0, u.1.1, u.1.2.2.1),
      (u.1.1, u.1.2.2.2.1, u.1.2.2.2.2.1, u.1.2.2.2.2.2.1, u.1.2.2.2.2.2.2)),
     (u.2.1,
      (fsSortOneFn ((u.1.1, u.1.2.2.2.1), (List.range u.1.1).map (fsSweepLoWord u))).2,
      (fsSortOneFn ((u.1.1, u.1.2.2.2.1), (List.range u.1.1).map (fsSweepHiWord u))).2))
  dsimp only at hs1 hs2 hsw0
  change ((((((((((3 * u.1.1 + 4) + (3 * u.1.1 + 4)) + 1) +
    fsSortOneReg.plan.cost ((u.1.1, u.1.2.2.2.1), (List.range u.1.1).map (fsSweepLoWord u))) + 1) +
    fsSortOneReg.plan.cost ((u.1.1, u.1.2.2.2.1), (List.range u.1.1).map (fsSweepHiWord u))) + 1) +
    fsSweepLoopReg.plan.cost _) + 1) + (3 * u.1.1 + 4)) + 1 ≤ _
  omega

/-- Radix-sorting `(List.range n).map (fsEntWord (n, xs))` yields a permutation `perm : Equiv.Perm (Fin n)`
sorting `v ↦ xs.getD v.val 0`, with exact prefix sums for any weight function `w : Fin n → ℕ`. -/
private theorem fsRadixSort_spec (n keyMax : ℕ) (xs : List ℕ)
    (hbd : ∀ v : Fin n, xs.getD v.val 0 ≤ keyMax) :
    let S := radixSort keyMax ((List.range n).map (fsEntWord (n, xs)))
    S.length = n ∧
    ∃ perm : Equiv.Perm (Fin n),
      (∀ i : Fin n, (S.getD i.val (0, (0, 0))).1 = xs.getD (perm i).val 0) ∧
      (∀ i : Fin n, (S.getD i.val (0, (0, 0))).2.1 = (perm i).val) ∧
      (∀ i j : Fin n, i ≤ j → xs.getD (perm i).val 0 ≤ xs.getD (perm j).val 0) := by
  classical
  intro S
  set L := (List.range n).map (fsEntWord (n, xs))
  have hperm : S.Perm L := radixSort_perm keyMax L
  have hlen : S.length = n := by rw [hperm.length_eq]; simp [L]
  have hM : ∀ e ∈ L, e.1 ≤ keyMax := by
    intro e he
    simp only [L, List.mem_map, List.mem_range] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact hbd ⟨v, hv⟩
  have hsorted : S.Pairwise (fun x y => x.1 ≤ y.1) := radixSort_sorted keyMax L hM
  have hmem_L : ∀ i : Fin n, S[i.val]'(by omega) ∈ L := fun i =>
    hperm.subset (List.getElem_mem (by omega))
  have hval_lt : ∀ i : Fin n, (S[i.val]'(by omega)).2.1 < n ∧
      (S[i.val]'(by omega)).1 = xs.getD (S[i.val]'(by omega)).2.1 0 := by
    intro i
    have hm := hmem_L i
    simp only [L, List.mem_map, List.mem_range, fsEntWord] at hm
    obtain ⟨v, hv, heq⟩ := hm
    have h1 := congrArg (fun e : Entry => e.1) heq
    have h2 := congrArg (fun e : Entry => e.2.1) heq
    dsimp only at h1 h2
    exact ⟨h2 ▸ hv, h1.symm.trans (by rw [h2])⟩
  let toF : Fin n → Fin n := fun i => ⟨(S[i.val]'(by omega)).2.1, (hval_lt i).1⟩
  have hnodup_L : (L.map fun e : Entry => e.2.1).Nodup := by
    have hmap : L.map (fun e : Entry => e.2.1) = List.range n := by
      simp [L, List.map_map, Function.comp_def, fsEntWord]
    rw [hmap]
    exact List.nodup_range
  have hnodup_S : (S.map fun e : Entry => e.2.1).Nodup :=
    (hperm.map fun e : Entry => e.2.1).nodup_iff.mpr hnodup_L
  have hinj : Function.Injective toF := by
    intro i j hij
    have hi_len : i.val < (S.map fun e : Entry => e.2.1).length := by simp [hlen]
    have hj_len : j.val < (S.map fun e : Entry => e.2.1).length := by simp [hlen]
    have heq_v : (S.map fun e : Entry => e.2.1)[i.val]'hi_len =
        (S.map fun e : Entry => e.2.1)[j.val]'hj_len := by
      simp only [List.getElem_map]
      exact congrArg Fin.val hij
    have hinj_get := List.nodup_iff_injective_getElem.mp hnodup_S
    have hidx := hinj_get (a₁ := ⟨i.val, hi_len⟩) (a₂ := ⟨j.val, hj_len⟩) heq_v
    have hval : i.val = j.val :=
      congrArg (Fin.val : Fin (S.map fun e : Entry => e.2.1).length → ℕ) hidx
    exact Fin.ext hval
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj)
  have hperm_fst : ∀ i : Fin n, (S.getD i.val (0, (0, 0))).1 = xs.getD (perm i).val 0 := by
    intro i; rw [List.getD_eq_getElem _ _ (by omega)]; exact (hval_lt i).2
  have hperm_snd : ∀ i : Fin n, (S.getD i.val (0, (0, 0))).2.1 = (perm i).val := by
    intro i; rw [List.getD_eq_getElem _ _ (by omega)]; rfl
  have hmono : ∀ i j : Fin n, i ≤ j → xs.getD (perm i).val 0 ≤ xs.getD (perm j).val 0 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rw [← hperm_fst i, ← hperm_fst j,
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp hsorted i.val j.val (by omega) (by omega) hlt
  exact ⟨hlen, perm, hperm_fst, hperm_snd, hmono⟩

/-- Exact edge-Lipschitz property of full-graph `msDijkstra`: for every edge `Γ.Adj u v`,
`dist[v] ≤ dist[u] + d.ellNum u + d.ellNum v`. -/
private theorem msDijkstra_full_edgeLip {d : FarSetsRoundData} (hd : d.Valid)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    {env : FSGraphEnv} (henv : FSGraphEnvSpec d env)
    (srcMask : List ℕ) (u v : Fin d.n) (hadj : Γ.Adj u v) :
    let dist := msDijkstra (env, 0, srcMask)
    dist.getD v.val 0 ≤ dist.getD u.val 0 + d.ellNum u + d.ellNum v := by
  have hsp := msDijkstra_spec hd hbi henv 0 srcMask
  dsimp only at hsp
  set dist := msDijkstra (env, 0, srcMask)
  have hG0 : dijkActiveGraph Γ d.ellNum d.ellDen 0 = Γ := by
    ext x y; simp [dijkActiveGraph]
  rw [hG0] at hsp
  by_cases hbig : d.ellDen + 1 ≤ dist.getD u.val 0 + d.ellNum u + d.ellNum v
  · exact (hsp.2.1 v).trans hbig
  · have hle : dist.getD u.val 0 + d.ellNum u + d.ellNum v ≤ d.ellDen := by omega
    have hden_pos : (0 : ℝ) < (d.ellDen : ℝ) := by exact_mod_cast hd.ellDen_pos
    have hdu_le : dist.getD u.val 0 ≤ d.ellDen := by omega
    set tu : ℝ := (dist.getD u.val 0 : ℝ) / (2 * (d.ellDen : ℝ))
    have htu_nn : 0 ≤ tu := by positivity
    have htu_half : tu ≤ 1 / 2 := by
      dsimp only [tu]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : (dist.getD u.val 0 : ℝ) ≤ (d.ellDen : ℝ) := by exact_mod_cast hdu_le
      linarith
    obtain ⟨s, hsS, hsu, hdsu⟩ := (hsp.2.2 u tu htu_nn htu_half).mp le_rfl
    set tv : ℝ := ((dist.getD u.val 0 + d.ellNum u + d.ellNum v : ℕ) : ℝ) / (2 * (d.ellDen : ℝ))
    have htv_nn : 0 ≤ tv := by positivity
    have htv_half : tv ≤ 1 / 2 := by
      dsimp only [tv]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : ((dist.getD u.val 0 + d.ellNum u + d.ellNum v : ℕ) : ℝ) ≤ (d.ellDen : ℝ) := by
        exact_mod_cast hle
      linarith
    have hℓ_nn : ∀ w : Fin d.n, 0 ≤ d.ellReal w := fun w => FarSetsRoundData.Valid.ellReal_nonneg w
    have hduv : vertexDist Γ d.ellReal u v ≤ (d.ellReal u + d.ellReal v) / 2 :=
      vertexDist_le_adj Γ hℓ_nn hadj
    have hdsv : vertexDist Γ d.ellReal s v ≤ tv := by
      have htri := vertexDist_triangle Γ hℓ_nn hsu hadj.reachable
      have heq_tv : tu + (d.ellReal u + d.ellReal v) / 2 = tv := by
        dsimp only [tu, tv, FarSetsRoundData.ellReal]
        push_cast
        field_simp [ne_of_gt hden_pos]; ring
      linarith
    have hdv_le := (hsp.2.2 v tv htv_nn htv_half).mpr ⟨s, hsS, hsu.trans hadj.reachable, hdsv⟩
    dsimp only [tv] at hdv_le
    have hcast : (dist.getD v.val 0 : ℝ) ≤ ((dist.getD u.val 0 + d.ellNum u + d.ellNum v : ℕ) : ℝ) :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (d.ellDen : ℝ))).mp hdv_le
    exact_mod_cast hcast

private theorem fsSweep_double_count {n a_sc b_sc : ℕ} (lo hi : Fin n → ℕ)
    (hbd : ∀ v : Fin n, a_sc ≤ lo v ∧ lo v ≤ hi v ∧ hi v ≤ b_sc) :
    (∑ t ∈ Finset.Ico a_sc b_sc,
        (Finset.univ.filter fun v : Fin n => lo v ≤ t ∧ t < hi v).card) =
      ∑ v : Fin n, (hi v - lo v) := by
  have h1 : ∀ t : ℕ, (Finset.univ.filter fun v : Fin n => lo v ≤ t ∧ t < hi v).card =
      ∑ v : Fin n, if lo v ≤ t ∧ t < hi v then 1 else 0 := fun t => Finset.card_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have ⟨h1v, h2v, h3v⟩ := hbd v
  have hfilt : (Finset.Ico a_sc b_sc).filter (fun t => lo v ≤ t ∧ t < hi v) =
      Finset.Ico (lo v) (hi v) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [← Finset.card_filter, hfilt, Nat.card_Ico]

/-- Standalone correctness of the `4 * n + 2`-step two-pointer integer threshold sweep loop
`fsSweepLoopReg` on any `loList, hiList` with `a_sc ≤ lo[v] ≤ hi[v] ≤ b_sc` and `a_sc < b_sc`. -/
private theorem fsSweepLoop_spec {n a_sc b_sc piTot kN kD : ℕ}
    {piList loList hiList : List ℕ}
    (hab : a_sc < b_sc)
    (hpi_tot : (∑ v : Fin n, piList.getD v.val 0) = piTot)
    (hlo_hi : ∀ v : Fin n,
      a_sc ≤ loList.getD v.val 0 ∧ loList.getD v.val 0 ≤ hiList.getD v.val 0 ∧
      hiList.getD v.val 0 ≤ b_sc) :
    let loS := radixSort b_sc ((List.range n).map (fsEntWord (n, loList)))
    let hiS := radixSort b_sc ((List.range n).map (fsEntWord (n, hiList)))
    let swFin := Countdown.output fsSweepRem fsSweepFlag fsSweepStep
      (((4 * n + 2, a_sc, 0, 0), (0, piTot, 0), (0, n, a_sc), (n, b_sc, piTot, kN, kD)),
       (piList, loS, hiS))
    let At (t : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => hiList.getD v.val 0 ≤ t
    let Bt (t : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => t < loList.getD v.val 0
    let St (t : ℕ) : Finset (Fin n) :=
      Finset.univ.filter fun v => loList.getD v.val 0 ≤ t ∧ t < hiList.getD v.val 0
    (swFin.1.2.2.1.1 = 0 ∨ swFin.1.2.2.1.1 = 1) ∧
    (swFin.1.2.2.1.1 = 1 →
      a_sc ≤ swFin.1.2.2.1.2.2 ∧ swFin.1.2.2.1.2.2 < b_sc ∧
      swFin.1.2.2.1.2.1 = (St swFin.1.2.2.1.2.2).card ∧
      8 * kN * (∑ v ∈ At swFin.1.2.2.1.2.2, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot ∧
      8 * kN * (∑ v ∈ Bt swFin.1.2.2.1.2.2, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot) ∧
    (∀ t, a_sc ≤ t → t < b_sc →
      8 * kN * (∑ v ∈ At t, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot →
      8 * kN * (∑ v ∈ Bt t, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot →
      swFin.1.2.2.1.1 = 1 ∧ swFin.1.2.2.1.2.1 ≤ (St t).card) := by
  classical
  intro loS hiS swFin At Bt St
  have hlo_bd : ∀ v : Fin n, loList.getD v.val 0 ≤ b_sc := fun v =>
    (hlo_hi v).2.1.trans (hlo_hi v).2.2
  have hhi_bd : ∀ v : Fin n, hiList.getD v.val 0 ≤ b_sc := fun v => (hlo_hi v).2.2
  obtain ⟨_, permLo, hloS_fst, hloS_snd, hloS_mono⟩ := fsRadixSort_spec n b_sc loList hlo_bd
  obtain ⟨_, permHi, hhiS_fst, hhiS_snd, hhiS_mono⟩ := fsRadixSort_spec n b_sc hiList hhi_bd
  let prefLo (p : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => (permLo.symm v).val < p
  let prefHi (p : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => (permHi.symm v).val < p
  have hprefLo_card : ∀ p ≤ n, (prefLo p).card = p := fun p hp => by
    have h1 : (prefLo p).card = (Finset.range p).card :=
      Finset.card_bij (fun v _ => (permLo.symm v).val)
        (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
        (fun v₁ _ v₂ _ h => permLo.symm.injective (Fin.ext h))
        (fun k hk => ⟨permLo ⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          by simp [prefLo, Finset.mem_range.mp hk], by simp⟩)
    rw [h1, Finset.card_range]
  have hprefHi_card : ∀ p ≤ n, (prefHi p).card = p := fun p hp => by
    have h1 : (prefHi p).card = (Finset.range p).card :=
      Finset.card_bij (fun v _ => (permHi.symm v).val)
        (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
        (fun v₁ _ v₂ _ h => permHi.symm.injective (Fin.ext h))
        (fun k hk => ⟨permHi ⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          by simp [prefHi, Finset.mem_range.mp hk], by simp⟩)
    rw [h1, Finset.card_range]
  let potFn (curT pLo pHi : ℕ) : ℕ :=
    if curT < b_sc then
      2 * (n - pLo) + 2 * (n - pHi) +
      if (pLo < n ∧ (loS.getD pLo (0, (0, 0))).1 ≤ curT) ∨
         (pHi < n ∧ (hiS.getD pHi (0, (0, 0))).1 ≤ curT)
      then 1 else 2
    else 0
  let Inv (s : FSSweepState) : Prop :=
    s.1.2.2.2 = (n, b_sc, piTot, kN, kD) ∧ s.2 = (piList, loS, hiS) ∧
    a_sc ≤ s.1.1.2.1 ∧ s.1.1.2.1 ≤ b_sc ∧
    s.1.1.2.2.1 ≤ n ∧ s.1.1.2.2.2 ≤ n ∧ s.1.1.2.2.2 ≤ s.1.1.2.2.1 ∧
    (∀ idx < s.1.1.2.2.1, (loS.getD idx (0, (0, 0))).1 ≤ s.1.1.2.1) ∧
    (∀ idx < s.1.1.2.2.2, (hiS.getD idx (0, (0, 0))).1 ≤ s.1.1.2.1) ∧
    s.1.2.1.1 = ∑ v ∈ prefHi s.1.1.2.2.2, piList.getD v.val 0 ∧
    s.1.2.1.2.1 = ∑ v ∈ Finset.univ \ prefLo s.1.1.2.2.1, piList.getD v.val 0 ∧
    s.1.2.1.2.2 = s.1.1.2.2.1 - s.1.1.2.2.2 ∧
    (s.1.2.2.1.1 = 0 ∨ s.1.2.2.1.1 = 1) ∧
    (s.1.2.2.1.1 = 1 →
      a_sc ≤ s.1.2.2.1.2.2 ∧ s.1.2.2.1.2.2 < b_sc ∧
      s.1.2.2.1.2.1 = (St s.1.2.2.1.2.2).card ∧
      8 * kN * (∑ v ∈ At s.1.2.2.1.2.2, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot ∧
      8 * kN * (∑ v ∈ Bt s.1.2.2.1.2.2, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot) ∧
    (∀ t, a_sc ≤ t → t < s.1.1.2.1 →
      8 * kN * (∑ v ∈ At t, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot →
      8 * kN * (∑ v ∈ Bt t, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot →
      s.1.2.2.1.1 = 1 ∧ s.1.2.2.1.2.1 ≤ (St t).card) ∧
    potFn s.1.1.2.1 s.1.1.2.2.1 s.1.1.2.2.2 ≤ s.1.1.1
  have hprefLo_eq : ∀ p t, p ≤ n →
      (∀ idx < p, (loS.getD idx (0, (0, 0))).1 ≤ t) →
      (p < n → t < (loS.getD p (0, (0, 0))).1) →
      prefLo p = Finset.univ.filter fun v : Fin n => loList.getD v.val 0 ≤ t := by
    intro p t hp hle hgt
    ext v; simp only [prefLo, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      have h := hle (permLo.symm v).val hv
      rw [hloS_fst (permLo.symm v), Equiv.apply_symm_apply] at h; exact h
    · intro hv; by_contra hge; push Not at hge
      have hplt : p < n := by omega
      have hm := hloS_mono ⟨p, hplt⟩ (permLo.symm v) hge
      rw [Equiv.apply_symm_apply] at hm
      have hgp := hgt hplt; rw [hloS_fst ⟨p, hplt⟩] at hgp; omega
  have hprefHi_eq : ∀ p t, p ≤ n →
      (∀ idx < p, (hiS.getD idx (0, (0, 0))).1 ≤ t) →
      (p < n → t < (hiS.getD p (0, (0, 0))).1) →
      prefHi p = At t := by
    intro p t hp hle hgt
    ext v; simp only [prefHi, At, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      have h := hle (permHi.symm v).val hv
      rw [hhiS_fst (permHi.symm v), Equiv.apply_symm_apply] at h; exact h
    · intro hv; by_contra hge; push Not at hge
      have hplt : p < n := by omega
      have hm := hhiS_mono ⟨p, hplt⟩ (permHi.symm v) hge
      rw [Equiv.apply_symm_apply] at hm
      have hgp := hgt hplt; rw [hhiS_fst ⟨p, hplt⟩] at hgp; omega
  have hstep : ∀ s, Inv s → 1 ≤ s.1.1.1 → Inv (fsSweepStep s) := by
    intro s hinv hrem1
    rcases s with ⟨⟨⟨rem, curT, pLo, pHi⟩, ⟨massA, massB, cntS⟩, ⟨bf, bc, bt⟩, meta_s⟩, arr_s⟩
    obtain ⟨hmeta, harr, hcurLo, hcurHi, hpLo_le, hpHi_le, hpHi_lo, hlo_all, hhi_all,
      hmA_eq, hmB_eq, hcnt_eq, hbf01, hbf1, hcov, hpot⟩ := hinv
    dsimp only at hmeta harr hcurLo hcurHi hpLo_le hpHi_le hpHi_lo hlo_all hhi_all
    dsimp only at hmA_eq hmB_eq hcnt_eq hbf01 hbf1 hcov hpot hrem1
    subst hmeta harr
    unfold fsSweepStep; dsimp only
    by_cases hlt : curT < b_sc
    · rw [if_pos hlt]
      by_cases h1 : pLo < n ∧ (loS.getD pLo (0, (0, 0))).1 ≤ curT
      · rw [if_pos h1]
        set vIdx := (loS.getD pLo (0, (0, 0))).2.1
        have hv_eq : vIdx = (permLo ⟨pLo, h1.1⟩).val := hloS_snd ⟨pLo, h1.1⟩
        set vFin : Fin n := permLo ⟨pLo, h1.1⟩
        have hv_not_pref : vFin ∉ prefLo pLo := by simp [prefLo, vFin]
        have hpref_succ : prefLo (pLo + 1) = insert vFin (prefLo pLo) := by
          ext w; simp only [prefLo, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, vFin]
          constructor
          · intro hw
            rcases Nat.lt_succ_iff_lt_or_eq.mp hw with h | h
            · exact Or.inr h
            · left; exact permLo.symm.injective (Fin.ext (by simp [h]))
          · rintro (rfl | hw)
            · simp
            · omega
        have hsdiff_succ : Finset.univ \ prefLo pLo =
            insert vFin (Finset.univ \ prefLo (pLo + 1)) := by
          ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            hpref_succ]
          by_cases hweq : w = vFin <;> simp [hweq, hv_not_pref]
        have hv_not_sd : vFin ∉ Finset.univ \ prefLo (pLo + 1) := by simp [hpref_succ]
        have hmB' : massB - piList.getD vIdx 0 =
            ∑ w ∈ Finset.univ \ prefLo (pLo + 1), piList.getD w.val 0 := by
          rw [hmB_eq, hsdiff_succ, Finset.sum_insert hv_not_sd, hv_eq]; omega
        have hpot' : potFn curT (pLo + 1) pHi ≤ rem - 1 := by
          dsimp only [potFn] at hpot ⊢
          rw [if_pos hlt, if_pos (Or.inl h1)] at hpot
          rw [if_pos hlt]
          split_ifs <;> omega
        dsimp only [Inv]
        refine ⟨rfl, rfl, hcurLo, hcurHi, by omega, hpHi_le, by omega, ?_, hhi_all,
          hmA_eq, hmB', by omega, hbf01, hbf1, hcov, hpot'⟩
        intro idx hidx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with h | rfl
        · exact hlo_all idx h
        · exact h1.2
      · rw [if_neg h1]
        by_cases h2 : pHi < n ∧ (hiS.getD pHi (0, (0, 0))).1 ≤ curT
        · rw [if_pos h2]
          set vIdx := (hiS.getD pHi (0, (0, 0))).2.1
          have hv_eq : vIdx = (permHi ⟨pHi, h2.1⟩).val := hhiS_snd ⟨pHi, h2.1⟩
          set vFin : Fin n := permHi ⟨pHi, h2.1⟩
          have hv_not_pref : vFin ∉ prefHi pHi := by simp [prefHi, vFin]
          have hpref_succ : prefHi (pHi + 1) = insert vFin (prefHi pHi) := by
            ext w; simp only [prefHi, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, vFin]
            constructor
            · intro hw
              rcases Nat.lt_succ_iff_lt_or_eq.mp hw with h | h
              · exact Or.inr h
              · left; exact permHi.symm.injective (Fin.ext (by simp [h]))
            · rintro (rfl | hw)
              · simp
              · omega
          have hmA_sum : massA + piList.getD vIdx 0 =
              ∑ w ∈ prefHi (pHi + 1), piList.getD w.val 0 := by
            rw [hmA_eq, hpref_succ, Finset.sum_insert hv_not_pref, hv_eq]; omega
          have hmA_le_tot : ∑ w ∈ prefHi (pHi + 1), piList.getD w.val 0 ≤ piTot := by
            rw [← hpi_tot]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have hmA' : fsMin (massA + piList.getD vIdx 0) piTot =
              ∑ w ∈ prefHi (pHi + 1), piList.getD w.val 0 := by
            rw [fsMin_eq, hmA_sum, Nat.min_eq_left hmA_le_tot]
          have hsub_lo : prefHi (pHi + 1) ⊆ prefLo pLo := by
            have hlo_sat : prefLo pLo = Finset.univ.filter fun v : Fin n => loList.getD v.val 0 ≤ curT :=
              hprefLo_eq pLo curT hpLo_le hlo_all (fun hp => by
                by_contra hle; push Not at hle; exact h1 ⟨hp, hle⟩)
            rw [hlo_sat]
            intro w hw
            have hhi_w : hiList.getD w.val 0 ≤ curT := by
              have hidx_lt : (permHi.symm w).val < pHi + 1 := (Finset.mem_filter.mp hw).2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hidx_lt with hlt' | heq'
              · have := hhi_all _ hlt'; rwa [hhiS_fst, Equiv.apply_symm_apply] at this
              · have : w = vFin := permHi.symm.injective (Fin.ext (by simp [vFin, heq']))
                rw [this]; have := h2.2; rwa [hhiS_fst ⟨pHi, h2.1⟩] at this
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlo_hi w).2.1.trans hhi_w⟩
          have hpHi1_le : pHi + 1 ≤ pLo := by
            have hc := Finset.card_le_card hsub_lo
            rwa [hprefHi_card (pHi + 1) (by omega), hprefLo_card pLo hpLo_le] at hc
          have hpot' : potFn curT pLo (pHi + 1) ≤ rem - 1 := by
            dsimp only [potFn] at hpot ⊢
            rw [if_pos hlt, if_pos (Or.inr h2)] at hpot
            rw [if_pos hlt]
            split_ifs <;> omega
          dsimp only [Inv]
          refine ⟨rfl, rfl, hcurLo, hcurHi, hpLo_le, by omega, hpHi1_le, hlo_all, ?_,
            hmA', hmB_eq, by omega, hbf01, hbf1, hcov, hpot'⟩
          intro idx hidx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with h | rfl
          · exact hhi_all idx h
          · exact h2.2
        · rw [if_neg h2]
          have hlo_gt : pLo < n → curT < (loS.getD pLo (0, (0, 0))).1 := fun hp => by
            by_contra hle; push Not at hle; exact h1 ⟨hp, hle⟩
          have hhi_gt : pHi < n → curT < (hiS.getD pHi (0, (0, 0))).1 := fun hp => by
            by_contra hle; push Not at hle; exact h2 ⟨hp, hle⟩
          have hprefLo_cur : prefLo pLo = Finset.univ.filter fun v : Fin n => loList.getD v.val 0 ≤ curT :=
            hprefLo_eq pLo curT hpLo_le hlo_all hlo_gt
          have hprefHi_cur : prefHi pHi = At curT :=
            hprefHi_eq pHi curT hpHi_le hhi_all hhi_gt
          have hB_cur : Finset.univ \ prefLo pLo = Bt curT := by
            rw [hprefLo_cur]; ext v; simp [Bt]
          have hS_cur : prefLo pLo \ prefHi pHi = St curT := by
            rw [hprefLo_cur, hprefHi_cur]; ext v; simp [At, St]
          have hHi_sub_Lo : prefHi pHi ⊆ prefLo pLo := by
            rw [hprefHi_cur, hprefLo_cur]; intro v hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlo_hi v).2.1.trans (Finset.mem_filter.mp hv).2⟩
          have hcnt_cur : cntS = (St curT).card := by
            rw [hcnt_eq, ← hS_cur, Finset.card_sdiff_of_subset hHi_sub_Lo,
                hprefLo_card pLo hpLo_le, hprefHi_card pHi hpHi_le]
          have hmA_cur : massA = ∑ v ∈ At curT, piList.getD v.val 0 := by rw [hmA_eq, hprefHi_cur]
          have hmB_cur : massB = ∑ v ∈ Bt curT, piList.getD v.val 0 := by rw [hmB_eq, hB_cur]
          set candLo := if pLo < n then (loS.getD pLo (0, (0, 0))).1 else b_sc
          set candHi := if pHi < n then (hiS.getD pHi (0, (0, 0))).1 else b_sc
          set nextT := fsMin b_sc (fsMin candLo candHi)
          have hnext_eq : nextT = min b_sc (min candLo candHi) := by
            dsimp only [nextT]; simp only [fsMin_eq]
          have hcur_lt_next : curT < nextT := by
            rw [hnext_eq]
            have hcLo : curT < candLo := by dsimp only [candLo]; split_ifs with hp; exact hlo_gt hp; exact hlt
            have hcHi : curT < candHi := by dsimp only [candHi]; split_ifs with hp; exact hhi_gt hp; exact hlt
            exact lt_min hlt (lt_min hcLo hcHi)
          have hnext_le_b : nextT ≤ b_sc := by rw [hnext_eq]; exact min_le_left _ _
          have hconst_t : ∀ t, curT ≤ t → t < nextT →
              At t = At curT ∧ Bt t = Bt curT ∧ St t = St curT := by
            intro t ht1 ht2
            have ht_lo : pLo < n → t < (loS.getD pLo (0, (0, 0))).1 := fun hp => by
              have : nextT ≤ candLo := by rw [hnext_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
              dsimp only [candLo] at this; rw [if_pos hp] at this; omega
            have ht_hi : pHi < n → t < (hiS.getD pHi (0, (0, 0))).1 := fun hp => by
              have : nextT ≤ candHi := by rw [hnext_eq]; exact (min_le_right _ _).trans (min_le_right _ _)
              dsimp only [candHi] at this; rw [if_pos hp] at this; omega
            have hLo_t := hprefLo_eq pLo t hpLo_le (fun idx hi => (hlo_all idx hi).trans ht1) ht_lo
            have hHi_t := hprefHi_eq pHi t hpHi_le (fun idx hi => (hhi_all idx hi).trans ht1) ht_hi
            exact ⟨hHi_t.symm.trans hprefHi_cur,
              (show Finset.univ \ prefLo pLo = Bt t by rw [hLo_t]; ext v; simp [Bt]).symm.trans hB_cur,
              (show prefLo pLo \ prefHi pHi = St t by rw [hLo_t, hHi_t]; ext v; simp [At, St]).symm.trans hS_cur⟩
          have hpot' : potFn nextT pLo pHi ≤ rem - 1 := by
            dsimp only [potFn] at hpot ⊢
            rw [if_pos hlt, if_neg (by rintro (h | h); exact h1 h; exact h2 h)] at hpot
            by_cases hn_lt : nextT < b_sc
            · rw [if_pos hn_lt]
              have hready : (pLo < n ∧ (loS.getD pLo (0, (0, 0))).1 ≤ nextT) ∨
                  (pHi < n ∧ (hiS.getD pHi (0, (0, 0))).1 ≤ nextT) := by
                have hmin_eq : nextT = min candLo candHi := by rw [hnext_eq]; omega
                rcases min_cases candLo candHi with ⟨h, _⟩ | ⟨h, _⟩
                · rw [h] at hmin_eq
                  by_cases hp : pLo < n
                  · left; dsimp only [candLo] at hmin_eq; rw [if_pos hp] at hmin_eq; exact ⟨hp, by omega⟩
                  · dsimp only [candLo] at hmin_eq; rw [if_neg hp] at hmin_eq; omega
                · rw [h] at hmin_eq
                  by_cases hp : pHi < n
                  · right; dsimp only [candHi] at hmin_eq; rw [if_pos hp] at hmin_eq; exact ⟨hp, by omega⟩
                  · dsimp only [candHi] at hmin_eq; rw [if_neg hp] at hmin_eq; omega
              rw [if_pos hready]; omega
            · rw [if_neg hn_lt]; omega
          set bal := 8 * kN * massA ≤ (8 * kN - kD) * piTot ∧
            8 * kN * massB ≤ (8 * kN - kD) * piTot
          set take := bal ∧ (bf = 0 ∨ cntS < bc)
          have hcnt_le_n : cntS ≤ n := by omega
          dsimp only [Inv]
          refine ⟨rfl, rfl, by omega, hnext_le_b, hpLo_le, hpHi_le, hpHi_lo,
            fun idx hidx => (hlo_all idx hidx).trans (le_of_lt hcur_lt_next),
            fun idx hidx => (hhi_all idx hidx).trans (le_of_lt hcur_lt_next),
            hmA_eq, hmB_eq, hcnt_eq, ?_, ?_, ?_, hpot'⟩
          · split_ifs; exact Or.inr rfl; exact hbf01
          · intro hbf'
            by_cases htk : take
            · rw [if_pos htk, if_pos htk, fsMin_eq, Nat.min_eq_left hcnt_le_n]
              exact ⟨hcurLo, hlt, hcnt_cur, hmA_cur ▸ htk.1.1, hmB_cur ▸ htk.1.2⟩
            · rw [if_neg htk] at hbf'
              rw [if_neg htk, if_neg htk]
              exact hbf1 hbf'
          · intro t ht1 ht2 hbA hbB
            by_cases ht_cur : t < curT
            · obtain ⟨hbf_old, hbc_old⟩ := hcov t ht1 ht_cur hbA hbB
              by_cases htk : take
              · rw [if_pos htk, if_pos htk, fsMin_eq, Nat.min_eq_left hcnt_le_n]
                rcases htk.2 with h0 | hlt_c
                · omega
                · exact ⟨rfl, le_trans (le_of_lt hlt_c) hbc_old⟩
              · rw [if_neg htk, if_neg htk]; exact ⟨hbf_old, hbc_old⟩
            · obtain ⟨hAt_eq, hBt_eq, hSt_eq⟩ := hconst_t t (by omega) ht2
              have hbal_cur : bal := by
                dsimp only [bal]; rw [hmA_cur, hmB_cur, ← hAt_eq, ← hBt_eq]; exact ⟨hbA, hbB⟩
              by_cases htk : take
              · rw [if_pos htk, if_pos htk, fsMin_eq, Nat.min_eq_left hcnt_le_n, hSt_eq, hcnt_cur]
                exact ⟨rfl, le_rfl⟩
              · have hnot_lt : bf ≠ 0 ∧ bc ≤ cntS := by
                  have : ¬ (bf = 0 ∨ cntS < bc) := fun h => htk ⟨hbal_cur, h⟩
                  omega
                rw [if_neg htk, if_neg htk, hSt_eq, ← hcnt_cur]
                exact ⟨by rcases hbf01 with h | h <;> omega, hnot_lt.2⟩
    · rw [if_neg hlt]
      have hpot' : potFn curT pLo pHi ≤ rem - 1 := by
        dsimp only [potFn] at hpot ⊢; rw [if_neg hlt] at hpot ⊢; omega
      dsimp only [Inv]
      exact ⟨rfl, rfl, hcurLo, hcurHi, hpLo_le, hpHi_le, hpHi_lo, hlo_all, hhi_all,
        hmA_eq, hmB_eq, hcnt_eq, hbf01, hbf1, hcov, hpot'⟩
  have hrun : ∀ k (s : FSSweepState), s.1.1.1 = k → Inv s →
      Inv (Countdown.run fsSweepFlag fsSweepStep k s) ∧
      (Countdown.run fsSweepFlag fsSweepStep k s).1.1.1 = 0 := by
    intro k
    induction k with
    | zero => intro s hr hi; exact ⟨hi, hr⟩
    | succ k ih =>
      intro s hr hi
      simp only [Countdown.run, fsSweepFlag, ↓reduceIte]
      have hr' : (fsSweepStep s).1.1.1 = k := by
        unfold fsSweepStep; dsimp only; split_ifs <;> dsimp only <;> omega
      exact ih (fsSweepStep s) hr' (hstep s hi (by omega))
  have hinit : Inv (((4 * n + 2, a_sc, 0, 0), (0, piTot, 0), (0, n, a_sc),
      (n, b_sc, piTot, kN, kD)), (piList, loS, hiS)) := by
    have hpref0 : prefLo 0 = ∅ := by ext v; simp [prefLo]
    have hprefHi0 : prefHi 0 = ∅ := by ext v; simp [prefHi]
    dsimp only [Inv]
    refine ⟨rfl, rfl, le_rfl, le_of_lt hab, Nat.zero_le n, Nat.zero_le n, le_rfl,
      fun _ h => by omega, fun _ h => by omega,
      by rw [hprefHi0]; simp, by rw [hpref0, Finset.sdiff_empty, hpi_tot], rfl,
      Or.inl rfl, fun h => by omega, fun t ht1 ht2 => by omega, ?_⟩
    dsimp only [potFn]; split_ifs <;> omega
  obtain ⟨hfin_inv, hfin_rem0⟩ := hrun (4 * n + 2) _ rfl hinit
  change Inv swFin at hfin_inv
  change swFin.1.1.1 = 0 at hfin_rem0
  obtain ⟨_, _, _, hcur_le_b, _, _, _, _, _, _, _, _, hbf01, hbf1, hcov, hpot_fin⟩ := hfin_inv
  have hcur_eq_b : swFin.1.1.2.1 = b_sc := by
    dsimp only [potFn] at hpot_fin
    rw [hfin_rem0] at hpot_fin
    by_contra hne
    have hlt : swFin.1.1.2.1 < b_sc := by omega
    rw [if_pos hlt] at hpot_fin
    split_ifs at hpot_fin <;> omega
  exact ⟨hbf01, hbf1, fun t ht1 ht2 => hcov t ht1 (hcur_eq_b ▸ ht2)⟩

/-- Exact end-to-end specification of `fsSweepRun`:
1. `part` ALWAYS has length `n`, entries in `{(0,1), (1,0), (0,0)}`, and zero `Γ`-edges between
   `leftSet` and `rightSet`, with `bestCard = sepSet.card` whenever `bestFound = 1`.
2. If `a_sc < b_sc` and there exist sets `K, M ⊆ Fin n` with:
   - `∀ v ∈ K, h_sc[v] = a_sc`, `∀ v ∈ M, h_sc[v] = b_sc`,
   - `8 * kN * (piTot - mass(K)) ≤ (8 * kN - kD) * piTot` and
     `8 * kN * (piTot - mass(M)) ≤ (8 * kN - kD) * piTot`,
   then `bestFound = 1`, `leftSet` and `rightSet` are both `(1 - kD / (8 * kN))`-balanced, AND
   `bestCard * (b_sc - a_sc) ≤ 2 * scale * ∑ v : Fin n, ellList[v]`! -/
private theorem fsSweep_spec {n scale a_sc b_sc piTot kN kD : ℕ}
    {Γ : SimpleGraph (Fin n)} {piList distList ellList : List ℕ}
    (hpi_tot : (∑ v : Fin n, piList.getD v.val 0) = piTot)
    (hkD_le : kD ≤ 8 * kN)
    (hdist_lip : ∀ u v : Fin n, Γ.Adj u v →
      distList.getD v.val 0 ≤ distList.getD u.val 0 + ellList.getD u.val 0 + ellList.getD v.val 0) :
    let u : FSSweepIn :=
      ((n, scale, a_sc, b_sc, piTot, kN, kD), (piList, distList, ellList))
    let res := fsSweepRun u
    let bestFound := res.1.1; let bestCard := res.1.2; let part := res.2
    let A := FarSetsRoundData.leftSet n part
    let B := FarSetsRoundData.rightSet n part
    let S := FarSetsRoundData.sepSet n part
    let hSc : Fin n → ℕ := fun v => max a_sc (min b_sc (scale * distList.getD v.val 0))
    part.length = n ∧
    (∀ v : Fin n, part.getD v.val (0, 0) = (0, 1) ∨
      part.getD v.val (0, 0) = (1, 0) ∨ part.getD v.val (0, 0) = (0, 0)) ∧
    (∀ x ∈ A, ∀ y ∈ B, ¬ Γ.Adj x y) ∧
    (bestFound = 0 ∨ bestFound = 1) ∧
    (bestFound = 1 →
      bestCard = S.card ∧
      8 * kN * (∑ v ∈ A, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot ∧
      8 * kN * (∑ v ∈ B, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot) ∧
    (a_sc < b_sc →
      ∀ (K M : Finset (Fin n)),
        (∀ v ∈ K, hSc v = a_sc) →
        (∀ v ∈ M, hSc v = b_sc) →
        8 * kN * (piTot - ∑ v ∈ K, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot →
        8 * kN * (piTot - ∑ v ∈ M, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot →
        bestFound = 1 ∧
        S.card * (b_sc - a_sc) ≤ 2 * scale * ∑ v : Fin n, ellList.getD v.val 0) := by
  classical
  intro u res bestFound bestCard part A B S hSc
  set loList := (List.range n).map (fsSweepLoWord u)
  set hiList := (List.range n).map (fsSweepHiWord u)
  set loS := radixSort b_sc ((List.range n).map (fsEntWord (n, loList)))
  set hiS := radixSort b_sc ((List.range n).map (fsEntWord (n, hiList)))
  have hlo_eq : ∀ v : Fin n, loList.getD v.val 0 = max a_sc (hSc v - scale * ellList.getD v.val 0) := by
    intro v
    dsimp only [loList]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    unfold fsSweepLoWord; simp only [fsMin_eq, fsMax_eq]; rfl
  have hhi_eq : ∀ v : Fin n, hiList.getD v.val 0 = min b_sc (hSc v + scale * ellList.getD v.val 0) := by
    intro v
    dsimp only [hiList]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    unfold fsSweepHiWord; simp only [fsMin_eq, fsMax_eq]; rfl
  have hlo_le_hi : ∀ v : Fin n, a_sc ≤ b_sc →
      a_sc ≤ loList.getD v.val 0 ∧ loList.getD v.val 0 ≤ hSc v ∧
      hSc v ≤ hiList.getD v.val 0 ∧ hiList.getD v.val 0 ≤ b_sc := by
    intro v hab
    rw [hlo_eq v, hhi_eq v]
    have hh1 : a_sc ≤ hSc v := le_max_left _ _
    have hh2 : hSc v ≤ b_sc := max_le hab (min_le_left _ _)
    exact ⟨le_max_left _ _, max_le hh1 (Nat.sub_le _ _), le_min hh2 (Nat.le_add_right _ _),
      min_le_left _ _⟩
  have hh_lip : ∀ x y : Fin n, Γ.Adj x y →
      hSc y ≤ hSc x + scale * ellList.getD x.val 0 + scale * ellList.getD y.val 0 := by
    intro x y hxy
    have hd := hdist_lip x y hxy
    have hm : scale * distList.getD y.val 0 ≤
        scale * distList.getD x.val 0 + scale * ellList.getD x.val 0 +
          scale * ellList.getD y.val 0 := by
      have := Nat.mul_le_mul_left scale hd; linarith
    dsimp only [hSc]
    omega
  let At (t : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => hiList.getD v.val 0 ≤ t
  let Bt (t : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => t < loList.getD v.val 0
  let St (t : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun v => loList.getD v.val 0 ≤ t ∧ t < hiList.getD v.val 0
  have hedge_sep : ∀ t, a_sc ≤ t → t < b_sc → ∀ x ∈ At t, ∀ y ∈ Bt t, ¬ Γ.Adj x y := by
    intro t hta htb x hx y hy hxy
    have hhi_x : hiList.getD x.val 0 ≤ t := (Finset.mem_filter.mp hx).2
    have hlo_y : t < loList.getD y.val 0 := (Finset.mem_filter.mp hy).2
    rw [hhi_eq x] at hhi_x
    rw [hlo_eq y] at hlo_y
    have hx_eq : hSc x + scale * ellList.getD x.val 0 ≤ t := by omega
    have hy_eq : t < hSc y - scale * ellList.getD y.val 0 := by omega
    have hlip := hh_lip x y hxy
    omega
  set swFin := Countdown.output fsSweepRem fsSweepFlag fsSweepStep
    (((4 * n + 2, a_sc, 0, 0), (0, piTot, 0), (0, n, a_sc), (n, b_sc, piTot, kN, kD)),
     (piList, loS, hiS))
  have hpart_len : part.length = n := by
    change ((List.range n).map _).length = n; simp
  have hpart_get : ∀ v : Fin n, part.getD v.val (0, 0) =
      fsSweepPartWord ((n, swFin.1.2.2.1.1, swFin.1.2.2.1.2.2), (loList, hiList)) v.val := by
    intro v
    change ((List.range n).map _).getD v.val (0, 0) = _
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
  have hpart_vals : ∀ v : Fin n, part.getD v.val (0, 0) = (0, 1) ∨
      part.getD v.val (0, 0) = (1, 0) ∨ part.getD v.val (0, 0) = (0, 0) := by
    intro v; rw [hpart_get v]; unfold fsSweepPartWord; dsimp only; split_ifs <;> simp
  by_cases hab : a_sc < b_sc
  · obtain ⟨hbf01, hbf1, hcov⟩ := fsSweepLoop_spec (kN := kN) (kD := kD) hab hpi_tot
      (fun v => by
        have ⟨h1v, h2v, h3v, h4v⟩ := hlo_le_hi v (le_of_lt hab)
        exact ⟨h1v, h2v.trans h3v, h4v⟩)
    -- Relate `A, B, S` to `At bestT, Bt bestT, St bestT` when `bestFound = 1`
    have hsets_eq : bestFound = 1 →
        A = At swFin.1.2.2.1.2.2 ∧ B = Bt swFin.1.2.2.1.2.2 ∧ S = St swFin.1.2.2.1.2.2 := by
      intro h1
      have hbf_eq : swFin.1.2.2.1.1 = 1 := h1
      set bt0 := swFin.1.2.2.1.2.2
      refine ⟨?_, ?_, ?_⟩
      · ext v; simp only [A, FarSetsRoundData.leftSet, At, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hpart_get v]; unfold fsSweepPartWord; dsimp only; rw [if_neg (by omega)]
        by_cases hh : hiList.getD v.val 0 ≤ bt0
        · rw [if_pos hh]; exact ⟨fun _ => hh, fun _ => rfl⟩
        · rw [if_neg hh]
          by_cases hl : loList.getD v.val 0 ≤ bt0
          · rw [if_pos hl]; exact ⟨fun h => absurd h (by decide), fun h => absurd h hh⟩
          · rw [if_neg hl]; exact ⟨fun h => absurd h (by decide), fun h => absurd h hh⟩
      · ext v; simp only [B, FarSetsRoundData.rightSet, Bt, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hpart_get v]; unfold fsSweepPartWord; dsimp only; rw [if_neg (by omega)]
        have hle := (hlo_le_hi v (le_of_lt hab)).2.1.trans (hlo_le_hi v (le_of_lt hab)).2.2.1
        by_cases hh : hiList.getD v.val 0 ≤ bt0
        · rw [if_pos hh]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
        · rw [if_neg hh]
          by_cases hl : loList.getD v.val 0 ≤ bt0
          · rw [if_pos hl]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
          · rw [if_neg hl]; exact ⟨fun _ => by omega, fun _ => rfl⟩
      · ext v; simp only [S, FarSetsRoundData.sepSet, St, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hpart_get v]; unfold fsSweepPartWord; dsimp only; rw [if_neg (by omega)]
        by_cases hh : hiList.getD v.val 0 ≤ bt0
        · rw [if_pos hh]; constructor <;> intro h <;> [exact absurd h (by decide); omega]
        · rw [if_neg hh]
          by_cases hl : loList.getD v.val 0 ≤ bt0
          · rw [if_pos hl]; exact ⟨fun _ => ⟨hl, by omega⟩, fun _ => rfl⟩
          · rw [if_neg hl]; constructor <;> intro h <;> [exact absurd h (by decide); exact absurd h.1 hl]
    refine ⟨hpart_len, hpart_vals, ?_, hbf01, ?_, ?_⟩
    · intro x hx y hy
      rcases hbf01 with h0 | h1
      · have : part.getD x.val (0, 0) = (0, 1) := by
          rw [hpart_get x]; unfold fsSweepPartWord; dsimp only; rw [if_pos h0]
        have hx' : part.getD x.val (0, 0) = (1, 0) := (Finset.mem_filter.mp hx).2
        rw [this] at hx'; exact absurd hx' (by decide)
      · obtain ⟨hA, hB, _⟩ := hsets_eq h1
        obtain ⟨hta, htb, _⟩ := hbf1 h1
        rw [hA] at hx; rw [hB] at hy
        exact hedge_sep _ hta htb x hx y hy
    · intro h1
      obtain ⟨hA, hB, hS⟩ := hsets_eq h1
      obtain ⟨_, _, hcard, hbA, hbB⟩ := hbf1 h1
      rw [hA, hB, hS]
      exact ⟨hcard, hbA, hbB⟩
    · intro _ K M hK hM hK_bal hM_bal
      have hbal_all : ∀ t ∈ Finset.Ico a_sc b_sc,
          8 * kN * (∑ v ∈ At t, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot ∧
          8 * kN * (∑ v ∈ Bt t, piList.getD v.val 0) ≤ (8 * kN - kD) * piTot := by
        intro t ht
        obtain ⟨hta, htb⟩ := Finset.mem_Ico.mp ht
        have hA_sub : At t ⊆ Finset.univ \ M := by
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvM => ?_⟩
          have hhi_v : hiList.getD v.val 0 ≤ t := (Finset.mem_filter.mp hv).2
          rw [hhi_eq v, hM v hvM, Nat.min_eq_left (Nat.le_add_right _ _)] at hhi_v
          omega
        have hB_sub : Bt t ⊆ Finset.univ \ K := by
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvK => ?_⟩
          have hlo_v : t < loList.getD v.val 0 := (Finset.mem_filter.mp hv).2
          rw [hlo_eq v, hK v hvK, Nat.max_eq_left (Nat.sub_le _ _)] at hlo_v
          omega
        have hsum_sdiff : ∀ T : Finset (Fin n),
            (∑ v ∈ Finset.univ \ T, piList.getD v.val 0) = piTot - ∑ v ∈ T, piList.getD v.val 0 := by
          intro T
          have hadd := Finset.sum_sdiff (Finset.subset_univ T) (f := fun v : Fin n => piList.getD v.val 0)
          rw [hpi_tot] at hadd; omega
        have hsA : (∑ v ∈ At t, piList.getD v.val 0) ≤ piTot - ∑ v ∈ M, piList.getD v.val 0 := by
          rw [← hsum_sdiff M]; exact Finset.sum_le_sum_of_subset hA_sub
        have hsB : (∑ v ∈ Bt t, piList.getD v.val 0) ≤ piTot - ∑ v ∈ K, piList.getD v.val 0 := by
          rw [← hsum_sdiff K]; exact Finset.sum_le_sum_of_subset hB_sub
        exact ⟨le_trans (Nat.mul_le_mul_left _ hsA) hM_bal,
          le_trans (Nat.mul_le_mul_left _ hsB) hK_bal⟩
      have h0_mem : a_sc ∈ Finset.Ico a_sc b_sc := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
      have hbf1_yes : bestFound = 1 :=
        (hcov a_sc le_rfl hab (hbal_all a_sc h0_mem).1 (hbal_all a_sc h0_mem).2).1
      obtain ⟨_, _, hS_eq⟩ := hsets_eq hbf1_yes
      have hbc_eq : bestCard = S.card := by
        rw [hS_eq]; exact (hbf1 hbf1_yes).2.2.1
      refine ⟨hbf1_yes, ?_⟩
      have hle_each : ∀ t ∈ Finset.Ico a_sc b_sc, S.card ≤ (St t).card := by
        intro t ht
        rw [← hbc_eq]
        obtain ⟨hta, htb⟩ := Finset.mem_Ico.mp ht
        exact (hcov t hta htb (hbal_all t ht).1 (hbal_all t ht).2).2
      have hsum_ge : S.card * (b_sc - a_sc) ≤ ∑ t ∈ Finset.Ico a_sc b_sc, (St t).card := by
        calc S.card * (b_sc - a_sc)
            = ∑ _t ∈ Finset.Ico a_sc b_sc, S.card := by
              rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ t ∈ Finset.Ico a_sc b_sc, (St t).card := Finset.sum_le_sum hle_each
      have hswap : (∑ t ∈ Finset.Ico a_sc b_sc, (St t).card) =
          ∑ v : Fin n, (hiList.getD v.val 0 - loList.getD v.val 0) :=
        fsSweep_double_count (fun v : Fin n => loList.getD v.val 0)
          (fun v : Fin n => hiList.getD v.val 0)
          (fun v => by
            have ⟨h1v, h2v, h3v, h4v⟩ := hlo_le_hi v (le_of_lt hab)
            exact ⟨h1v, h2v.trans h3v, h4v⟩)
      have hdiff_le : ∀ v : Fin n,
          hiList.getD v.val 0 - loList.getD v.val 0 ≤ 2 * scale * ellList.getD v.val 0 := by
        intro v
        have h2 : 2 * scale * ellList.getD v.val 0 = 2 * (scale * ellList.getD v.val 0) := by ring
        rw [hhi_eq v, hlo_eq v, h2]; omega
      have hsum_le : S.card * (b_sc - a_sc) ≤ ∑ v : Fin n, (hiList.getD v.val 0 - loList.getD v.val 0) :=
        hsum_ge.trans_eq hswap
      have hsum_ell : (∑ v : Fin n, (hiList.getD v.val 0 - loList.getD v.val 0)) ≤
          2 * scale * ∑ v : Fin n, ellList.getD v.val 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v _ => hdiff_le v
      exact hsum_le.trans hsum_ell
  · -- Degenerate case `b_sc ≤ a_sc`: loop never modifies `bestFound = 0`, so `part` is all `(0, 1)`.
    have hbf0 : swFin.1.2.2.1.1 = 0 := by
      have aux : ∀ k (s : FSSweepState), ¬ s.1.1.2.1 < s.1.2.2.2.2.1 → s.1.2.2.1.1 = 0 →
          (Countdown.run fsSweepFlag fsSweepStep k s).1.2.2.1.1 = 0 := by
        intro k
        induction k with
        | zero => intro s _ h0; exact h0
        | succ k ih =>
          intro s hge h0
          simp only [Countdown.run, fsSweepFlag, ↓reduceIte]
          have hst : (fsSweepStep s).1.1.2.1 = s.1.1.2.1 ∧
              (fsSweepStep s).1.2.2.2.2.1 = s.1.2.2.2.2.1 ∧
              (fsSweepStep s).1.2.2.1.1 = 0 := by
            unfold fsSweepStep; dsimp only; rw [if_neg hge]; exact ⟨rfl, rfl, h0⟩
          exact ih (fsSweepStep s) (by rw [hst.1, hst.2.1]; exact hge) hst.2.2
      exact aux (4 * n + 2) _ hab rfl
    refine ⟨hpart_len, hpart_vals, ?_, Or.inl hbf0, fun h => by change swFin.1.2.2.1.1 = 1 at h; omega, fun h => absurd h hab⟩
    intro x hx _ _
    have hx1 : part.getD x.val (0, 0) = (1, 0) := (Finset.mem_filter.mp hx).2
    have hx0 : part.getD x.val (0, 0) = (0, 1) := by
      rw [hpart_get x]; unfold fsSweepPartWord; dsimp only; rw [if_pos hbf0]
    rw [hx0] at hx1; exact absurd hx1 (by decide)

/-! ## Section 6: Dyadic `M'` Driver & End-to-End `SolvesNearLinear` Theorems -/

/-! ### 6.1 Linear-Time List Copy, `fsSweepKeepEnvReg`, and Single-`M'` Rounding Step -/

private def fsCopyWord (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0
private def fsCopyWork (xs : List ℕ) : ℕ := 3 * xs.length + 4
private instance : Growth fsCopyWork := by unfold fsCopyWork; infer_instance

private theorem fsCopy_map (xs : List ℕ) : (List.range xs.length).map (fsCopyWord xs) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range, fsCopyWord]
  exact List.getD_eq_getElem xs 0 hi2

private noncomputable def fsCopyNatListReg : VerifiedRegion (fun xs : List ℕ => (xs, xs)) :=
  (verified_bounded(Algorithm.fillRows (fun xs : List ℕ => xs.length) fsCopyWord,
    fsCopyWork, fill_cost (fun xs : List ℕ => xs.length) fsCopyWord)).congr
    (fun xs => by simp [fsCopy_map])

def fsSepPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 1)
def fsSepPairWork (n : ℕ) : ℕ := 3 * n + 4
instance : Growth fsSepPairWork := by unfold fsSepPairWork; infer_instance

noncomputable def fsSepPairFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (fsSepPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) fsSepPairWord,
    fsSepPairWork, fill_cost (fun n : ℕ => n) fsSepPairWord)

/-- Environment-preserving wrapper around `fsSweepRegion` (`(env, (scale, a_sc, b_sc), dist) ↦ (env, sw)`). -/
private abbrev FSSweepEnvIn := FSGraphEnv × (ℕ × ℕ × ℕ) × List ℕ

private def fsSweepKeepEnvFn (x : FSSweepEnvIn) : FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ)) :=
  let env := x.1; let scale := x.2.1.1; let a_sc := x.2.1.2.1; let b_sc := x.2.1.2.2
  let dist := x.2.2
  (env, fsSweepRun
    (((env.1.1, scale, a_sc, b_sc, env.1.2.2.2.1, env.1.2.2.2.2.1, env.1.2.2.2.2.2),
      (env.2.2.2.2.1, dist, env.2.2.2.2.2.1))))

private noncomputable def fsSweepKeepEnvReg : VerifiedRegion fsSweepKeepEnvFn :=
  let s1 := verified_moving_action (fun x : FSSweepEnvIn =>
    (x.1.2.2.2.2.1, (x.1.1, (x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2), x.2)))
  let s2 := s1.thenDo (fsCopyNatListReg.first
    ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × ((ℕ × ℕ × ℕ) × List ℕ)))
  let s3 := s2.thenDo (verified_moving_action
    (fun z : (List ℕ × List ℕ) ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × ((ℕ × ℕ × ℕ) × List ℕ)) =>
      let pi1 := z.1.1; let pi2 := z.1.2; let meta_e := z.2.1
      let off := z.2.2.1.1; let adj := z.2.2.1.2.1; let heads := z.2.2.1.2.2.1
      let ell := z.2.2.1.2.2.2.1; let tm := z.2.2.1.2.2.2.2
      (ell, (meta_e, (off, adj, heads, pi1, tm), (pi2, z.2.2.2)))))
  let s4 := s3.thenDo (fsCopyNatListReg.first
    ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
      (List ℕ × (ℕ × ℕ × ℕ) × List ℕ)))
  let s5 := s4.thenDo (verified_moving_action
    (fun z : (List ℕ × List ℕ) ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
          (List ℕ × (ℕ × ℕ × ℕ) × List ℕ)) =>
      let ell1 := z.1.1; let ell2 := z.1.2; let meta_e := z.2.1
      let off := z.2.2.1.1; let adj := z.2.2.1.2.1; let heads := z.2.2.1.2.2.1
      let pi1 := z.2.2.1.2.2.2.1; let tm := z.2.2.1.2.2.2.2
      let pi2 := z.2.2.2.1; let scale := z.2.2.2.2.1.1
      let a_sc := z.2.2.2.2.1.2.1; let b_sc := z.2.2.2.2.1.2.2; let dist := z.2.2.2.2.2
      let env : FSGraphEnv := (meta_e, (off, adj, heads, pi1, ell1, tm))
      let swIn : FSSweepIn :=
        ((meta_e.1, scale, a_sc, b_sc, meta_e.2.2.2.1, meta_e.2.2.2.2.1, meta_e.2.2.2.2.2),
         (pi2, dist, ell2))
      (swIn, env)))
  let s6 := s5.thenDo (fsSweepRegion.first FSGraphEnv)
  let s7 := s6.thenDo (verified_moving_action
    (fun z : ((ℕ × ℕ) × List (ℕ × ℕ)) × FSGraphEnv => (z.2, z.1)))
  s7.congr (fun _ => rfl)

private theorem fsSweepKeepEnvReg_cost (x : FSSweepEnvIn) :
    let n := x.1.1.1; let b_sc := x.2.1.2.2
    fsSweepKeepEnvReg.plan.cost x ≤
      2 * ((b_sc.log2 + 1) * (11 * n + 20)) + 27 * n +
      3 * x.1.2.2.2.2.1.length + 3 * x.1.2.2.2.2.2.1.length + 72 := by
  dsimp only [fsSweepKeepEnvReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hsw := fsSweepRegion_cost
    ((x.1.1.1, x.2.1.1, x.2.1.2.1, x.2.1.2.2, x.1.1.2.2.2.1, x.1.1.2.2.2.2.1, x.1.1.2.2.2.2.2),
     (x.1.2.2.2.2.1, x.2.2, x.1.2.2.2.2.2.1))
  dsimp only at hsw
  change (((((1 + fsCopyWork x.1.2.2.2.2.1) + 1) + fsCopyWork x.1.2.2.2.2.2.1) + 1) +
    fsSweepRegion.plan.cost _) + 1 ≤ _
  unfold fsCopyWork
  omega

/-- Outcome 1 (`status = 1`): single-source full-graph Dijkstra from `outQ` + sweep on `[ellDen, 2*ellDen]`. -/
private def fsDyadSt1Fn (z : FSGraphEnv × ℕ) : FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ)) :=
  let env := z.1; let outQ := z.2
  let src := fsSingleMask (env.1.1, outQ)
  let dist := msDijkstra (env, (0, src))
  fsSweepKeepEnvFn (env, (2, env.1.2.2.1, 2 * env.1.2.2.1), dist)

private noncomputable def fsDyadSt1Reg : VerifiedRegion fsDyadSt1Fn :=
  ((verified_moving_action (fun z : FSGraphEnv × ℕ => ((z.1.1.1, z.2), z.1)))
    |>.thenDo (fsSingleMaskReg.first FSGraphEnv)
    |>.thenDo (verified_moving_action (fun z : List ℕ × FSGraphEnv => ((z.2, (0, z.1)) : MSDijkIn)))
    |>.thenDo msDijkstraKeepReg
    |>.thenDo (verified_moving_action (fun z : FSGraphEnv × List ℕ =>
      ((z.1, (2, z.1.1.2.2.1, 2 * z.1.1.2.2.1), z.2) : FSSweepEnvIn)))
    |>.thenDo fsSweepKeepEnvReg).congr (fun _ => rfl)

private theorem fsDyadSt1Reg_cost (z : FSGraphEnv × ℕ) :
    let n := z.1.1.1; let m := z.1.1.2.1; let eD := z.1.1.2.2.1
    fsDyadSt1Reg.plan.cost z ≤
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) +
      2 * (((2 * eD).log2 + 1) * (11 * n + 20)) +
      33 * n + 3 * z.1.2.2.2.2.1.length + 3 * z.1.2.2.2.2.2.1.length + 142 := by
  dsimp only [fsDyadSt1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hs := fsSingleMaskReg_cost (z.1.1.1, z.2)
  have hd := msDijkstraKeepReg_cost (z.1, (0, fsSingleMask (z.1.1.1, z.2)))
  have hsw := fsSweepKeepEnvReg_cost (z.1, (2, z.1.1.2.2.1, 2 * z.1.1.2.2.1),
    msDijkstra (z.1, (0, fsSingleMask (z.1.1.1, z.2))))
  dsimp only at hs hd hsw
  change (((((1 + fsSingleMaskReg.plan.cost (z.1.1.1, z.2)) + 1) +
    msDijkstraKeepReg.plan.cost (z.1, (0, fsSingleMask (z.1.1.1, z.2)))) + 1) +
    fsSweepKeepEnvReg.plan.cost _) ≤ _
  omega

/-- Outcome 2 (`status = 2`): multi-source full-graph Dijkstra from `AMask` + sweep on `[0, ellDen]`. -/
private def fsDyadSt2Fn (z : (FSGraphEnv × ℕ) × List ℕ) : FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ)) :=
  let env := z.1.1; let J := z.1.2; let AMask := z.2
  let dist := msDijkstra (env, (0, AMask))
  fsSweepKeepEnvFn (env, (48 * J, 0, env.1.2.2.1), dist)

private noncomputable def fsDyadSt2Reg : VerifiedRegion fsDyadSt2Fn :=
  ((verified_moving_action (fun z : (FSGraphEnv × ℕ) × List ℕ => (((z.1.1, (0, z.2)) : MSDijkIn), z.1.2)))
    |>.thenDo (msDijkstraKeepReg.first ℕ)
    |>.thenDo (verified_moving_action (fun z : (FSGraphEnv × List ℕ) × ℕ =>
      ((z.1.1, (48 * z.2, 0, z.1.1.1.2.2.1), z.1.2) : FSSweepEnvIn)))
    |>.thenDo fsSweepKeepEnvReg).congr (fun _ => rfl)

private theorem fsDyadSt2Reg_cost (z : (FSGraphEnv × ℕ) × List ℕ) :
    let n := z.1.1.1.1; let m := z.1.1.1.2.1; let eD := z.1.1.1.2.2.1
    fsDyadSt2Reg.plan.cost z ≤
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) +
      2 * ((eD.log2 + 1) * (11 * n + 20)) +
      27 * n + 3 * z.1.1.2.2.2.2.1.length + 3 * z.1.1.2.2.2.2.2.1.length + 135 := by
  dsimp only [fsDyadSt2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hd := msDijkstraKeepReg_cost (z.1.1, (0, z.2))
  have hsw := fsSweepKeepEnvReg_cost (z.1.1, (48 * z.1.2, 0, z.1.1.1.2.2.1),
    msDijkstra (z.1.1, (0, z.2)))
  dsimp only at hd hsw
  change (((1 + msDijkstraKeepReg.plan.cost (z.1.1, (0, z.2))) + 1) +
    fsSweepKeepEnvReg.plan.cost _) ≤ _
  omega

/-- Outcome 3 (`status ∉ {1, 2}`): return empty dummy candidate `((0, n), [])`. -/
private def fsDyadSt3Fn (env : FSGraphEnv) : FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ)) :=
  (env, ((0, env.1.1), []))

private noncomputable def fsDyadSt3Reg : VerifiedRegion fsDyadSt3Fn :=
  ((verified_moving_action (fun env : FSGraphEnv => ((0 : ℕ), env)))
    |>.thenDo (fsSepPairFillReg.first FSGraphEnv)
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × FSGraphEnv =>
      (z.2, ((0, z.2.1.1), z.1.2))))).congr (fun _ => rfl)

private theorem fsDyadSt3Reg_cost (env : FSGraphEnv) :
    fsDyadSt3Reg.plan.cost env = 6 := by
  dsimp only [fsDyadSt3Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (1 + fsSepPairWork 0) + 1 = 6
  rfl

private abbrev FSDyadMid := FSGraphEnv × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ))

private def fsDyadDisp23Fn (z : FSDyadMid) : FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ)) :=
  if z.2.1.1 = 2 then fsDyadSt2Fn ((z.1, z.2.1.2.2), z.2.2.1)
  else fsDyadSt3Fn z.1

private def fsDyadIs2Pred (z : FSDyadMid) : Prop := z.2.1.1 = 2
private instance : DecidablePred fsDyadIs2Pred := fun z => by unfold fsDyadIs2Pred; infer_instance
private noncomputable def fsDyadIs2Probe : CheckedProbe fsDyadIs2Pred :=
  compile_checked_probe(fsDyadIs2Pred)

private noncomputable def fsDyadDisp23Reg : VerifiedRegion fsDyadDisp23Fn :=
  (VerifiedRegion.branch fsDyadIs2Pred fsDyadIs2Probe
    ((verified_moving_action (fun z : FSDyadMid => ((z.1, z.2.1.2.2), z.2.2.1))).thenDo fsDyadSt2Reg)
    ((verified_moving_action (fun z : FSDyadMid => z.1)).thenDo fsDyadSt3Reg)).congr
    (fun _ => rfl)

private def fsDyadDispFn (z : FSDyadMid) : FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ)) :=
  if z.2.1.1 = 1 then fsDyadSt1Fn (z.1, z.2.1.2.1)
  else fsDyadDisp23Fn z

private def fsDyadIs1Pred (z : FSDyadMid) : Prop := z.2.1.1 = 1
private instance : DecidablePred fsDyadIs1Pred := fun z => by unfold fsDyadIs1Pred; infer_instance
private noncomputable def fsDyadIs1Probe : CheckedProbe fsDyadIs1Pred :=
  compile_checked_probe(fsDyadIs1Pred)

private noncomputable def fsDyadDispReg : VerifiedRegion fsDyadDispFn :=
  (VerifiedRegion.branch fsDyadIs1Pred fsDyadIs1Probe
    ((verified_moving_action (fun z : FSDyadMid => (z.1, z.2.1.2.1))).thenDo fsDyadSt1Reg)
    fsDyadDisp23Reg).congr
    (fun _ => rfl)

/-- Single dyadic trial at parameter `M'`: runs `farSetsRun (env, M')` and dispatches sweep. -/
def fsDyadRunOneFn (x : FSGraphEnv × ℕ) : FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ)) :=
  fsDyadDispFn (farSetsRun x)

noncomputable def fsDyadRunOneReg : VerifiedRegion fsDyadRunOneFn :=
  (farSetsKeepReg.thenDo fsDyadDispReg).congr (fun _ => rfl)

private theorem fsDyadRunOneReg_cost (x : FSGraphEnv × ℕ) :
    let n := x.1.1.1; let m := x.1.1.2.1; let eD := x.1.1.2.2.1
    let M' := x.2; let J := Nat.clog 2 (4 * M')
    fsDyadRunOneReg.plan.cost x ≤
      farSetsKeepReg.plan.cost x +
      7 * (n + m + 1) * (Nat.clog 2 (n + m + 2) + 8) +
      2 * (((2 * eD).log2 + 1) * (11 * n + 20)) +
      33 * n + 3 * x.1.2.2.2.2.1.length + 3 * x.1.2.2.2.2.2.1.length + 146 := by
  have henv_pres : (farSetsRun x).1 = x.1 := by
    have haux : ∀ t (s : FarSetsState), (Countdown.run farSetsFlag farSetsStep t s).2.1 = s.2.1 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro s; simp only [Countdown.run]; split_ifs
        · exact (ih (farSetsStep s)).trans (farSetsStep_pres s).1
        · rfl
    unfold farSetsRun Countdown.output farSetsRem; dsimp only
    exact haux _ (farSetsInit x)
  have hlog_mono : x.1.1.2.2.1.log2 ≤ (2 * x.1.1.2.2.1).log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  dsimp only [fsDyadRunOneReg]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  dsimp only [fsDyadDispReg]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
  set z := farSetsRun x
  have hz1 : z.1 = x.1 := henv_pres
  split_ifs
  · rw [VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
    have h1 := fsDyadSt1Reg_cost (z.1, z.2.1.2.1)
    dsimp only at h1; rw [hz1] at h1 ⊢; omega
  · dsimp only [fsDyadDisp23Reg]
    rw [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
    split_ifs
    · rw [VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
      have h2 := fsDyadSt2Reg_cost ((z.1, z.2.1.2.2), z.2.2.1)
      dsimp only at h2; rw [hz1] at h2 ⊢
      have hmul : (x.1.1.2.2.1.log2 + 1) * (11 * x.1.1.1 + 20) ≤
          ((2 * x.1.1.2.2.1).log2 + 1) * (11 * x.1.1.1 + 20) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost, fsDyadSt3Reg_cost]; omega

/-! ### 6.2 Dyadic `M'` Loop (`fsDyadLoopReg`) & Top-Level `farSetsRoundCoreRegion` -/

/-- State of the dyadic `M'` driver loop:
`((rem, M', M_lim, bestFound, bestCard), (bestPart, env))`. -/
abbrev FSDyadState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List (ℕ × ℕ) × FSGraphEnv)

def fsDyadRem (s : FSDyadState) : ℕ := s.1.1
def fsDyadFlag (_s : FSDyadState) : ℕ := 0

def fsDyadStep (s : FSDyadState) : FSDyadState :=
  let rem := s.1.1; let M' := s.1.2.1; let M_lim := s.1.2.2.1
  let bestFound := s.1.2.2.2.1; let bestCard := s.1.2.2.2.2
  let bestPart := s.2.1; let env := s.2.2
  let res := fsDyadRunOneFn (env, M')
  let env' := res.1
  let candFound := res.2.1.1; let candCard := res.2.1.2; let candPart := res.2.2
  let M'_next := fsMin (2 * M') M_lim
  if candFound = 1 ∧ (bestFound = 0 ∨ candCard < bestCard) then
    ((rem - 1, M'_next, M_lim, 1, fsMin candCard env'.1.1), (candPart, env'))
  else
    ((rem - 1, M'_next, M_lim, bestFound, bestCard), (bestPart, env'))

private def fsDyadTakePred (z : (FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ))) ×
    ((ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ))) : Prop :=
  z.1.2.1.1 = 1 ∧ (z.2.1.2.2.2.1 = 0 ∨ z.1.2.1.2 < z.2.1.2.2.2.2)

private instance : DecidablePred fsDyadTakePred := fun z => by unfold fsDyadTakePred; infer_instance

private noncomputable def fsDyadTakeProbe : CheckedProbe fsDyadTakePred :=
  compile_checked_probe(fsDyadTakePred)

private abbrev FSDyadStepMid :=
  (FSGraphEnv × ((ℕ × ℕ) × List (ℕ × ℕ))) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ))

private def fsDyadUpdateFn (z : FSDyadStepMid) : FSDyadState :=
  let rem := z.2.1.1; let M' := z.2.1.2.1; let M_lim := z.2.1.2.2.1
  let bf := z.2.1.2.2.2.1; let bc := z.2.1.2.2.2.2; let bp := z.2.2
  let env' := z.1.1; let candFound := z.1.2.1.1; let candCard := z.1.2.1.2; let candPart := z.1.2.2
  if candFound = 1 ∧ (bf = 0 ∨ candCard < bc) then
    ((rem - 1, fsMin (2 * M') M_lim, M_lim, 1, fsMin candCard env'.1.1), (candPart, env'))
  else
    ((rem - 1, fsMin (2 * M') M_lim, M_lim, bf, bc), (bp, env'))

private noncomputable def fsDyadUpdateReg : VerifiedRegion fsDyadUpdateFn :=
  (VerifiedRegion.branch fsDyadTakePred fsDyadTakeProbe
    (verified_moving_action (fun z : FSDyadStepMid =>
      let rem := z.2.1.1; let M' := z.2.1.2.1; let M_lim := z.2.1.2.2.1
      let env' := z.1.1; let candCard := z.1.2.1.2; let candPart := z.1.2.2
      (((rem - 1, fsMin (2 * M') M_lim, M_lim, 1, fsMin candCard env'.1.1),
        (candPart, env')) : FSDyadState)))
    (verified_moving_action (fun z : FSDyadStepMid =>
      let rem := z.2.1.1; let M' := z.2.1.2.1; let M_lim := z.2.1.2.2.1
      let bf := z.2.1.2.2.2.1; let bc := z.2.1.2.2.2.2; let bp := z.2.2
      (((rem - 1, fsMin (2 * M') M_lim, M_lim, bf, bc), (bp, z.1.1)) : FSDyadState)))).congr
    (fun _ => rfl)

noncomputable def fsDyadStepReg : VerifiedRegion fsDyadStep :=
  ((verified_moving_action (fun s : FSDyadState => ((s.2.2, s.1.2.1), (s.1, s.2.1))))
    |>.thenDo (fsDyadRunOneReg.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ)))
    |>.thenDo fsDyadUpdateReg).congr (fun _ => rfl)

private noncomputable def fsDyadProbe : CheckedProbe (Countdown.more fsDyadRem fsDyadFlag) :=
  compile_checked_probe(Countdown.more fsDyadRem fsDyadFlag)

theorem fsDyadRunOne_props (x : FSGraphEnv × ℕ) :
    let res := fsDyadRunOneFn x
    res.1 = x.1 ∧
    (res.2.1.1 = 1 →
      res.2.2.length = x.1.1.1 ∧
      ∀ p ∈ res.2.2, p.1 ≤ 1 ∧ p.2 ≤ 1) := by
  have henv_pres : (farSetsRun x).1 = x.1 := by
    have haux : ∀ t (s : FarSetsState), (Countdown.run farSetsFlag farSetsStep t s).2.1 = s.2.1 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro s; simp only [Countdown.run]; split_ifs
        · exact (ih (farSetsStep s)).trans (farSetsStep_pres s).1
        · rfl
    unfold farSetsRun Countdown.output farSetsRem; dsimp only
    exact haux _ (farSetsInit x)
  have hsw_part : ∀ u : FSSweepIn, (fsSweepRun u).2.length = u.1.1 ∧
      ∀ p ∈ (fsSweepRun u).2, p.1 ≤ 1 ∧ p.2 ≤ 1 := fun u => by
    unfold fsSweepRun; dsimp only
    refine ⟨by simp, fun p hp => ?_⟩
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨v, _, rfl⟩ := hp
    unfold fsSweepPartWord; dsimp only; split_ifs <;> exact ⟨by omega, by omega⟩
  unfold fsDyadRunOneFn fsDyadDispFn fsDyadDisp23Fn; dsimp only
  split_ifs
  · unfold fsDyadSt1Fn fsSweepKeepEnvFn; dsimp only; rw [henv_pres]
    exact ⟨rfl, fun _ => hsw_part _⟩
  · unfold fsDyadSt2Fn fsSweepKeepEnvFn; dsimp only; rw [henv_pres]
    exact ⟨rfl, fun _ => hsw_part _⟩
  · unfold fsDyadSt3Fn; dsimp only; rw [henv_pres]
    exact ⟨rfl, fun h => by omega⟩

private def fsDyadBound : IterationBound (Kernel.call fsDyadStep fsDyadStepReg.plan.cost) where
  cap := (Envelope.plus.thenDo Envelope.plus).thenDo (Envelope.linear 2)
  inv m t s :=
    0 < m ∧
    SizeOK (m + t) s.1.1 ∧ SizeOK m s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
    SizeOK (2 * m) s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧
    SizeOK (2 * m) s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121, h1221, h12221.widen (by omega), h12222,
      h21.widen (by omega), h22⟩
  step := by
    intro m t s y j ⟨hm, hrem, hM', hMlim, hbf, hbc, hbp, henv⟩ hrun
    obtain ⟨rfl, _⟩ := hrun
    have hremv := SizeOK.nat_iff.mp hrem
    have hMlimv := SizeOK.nat_iff.mp hMlim
    have hn_lt : s.2.2.1.1 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp henv).1).1
    have hprops := fsDyadRunOne_props (s.2.2, s.1.2.1)
    dsimp only at hprops
    have hM'_next : fsMin (2 * s.1.2.1) s.1.2.2.1 < m := by
      rw [fsMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hMlimv
    unfold fsDyadStep; dsimp only
    split_ifs with htake
    · have hcand_part := hprops.2 htake.1
      have hcard_lt : fsMin (fsDyadRunOneFn (s.2.2, s.1.2.1)).2.1.2 (fsDyadRunOneFn (s.2.2, s.1.2.1)).1.1.1 < m := by
        rw [fsMin_eq, hprops.1]; exact lt_of_le_of_lt (min_le_right _ _) hn_lt
      have hpart_ok : SizeOK (2 * m) (fsDyadRunOneFn (s.2.2, s.1.2.1)).2.2 :=
        fsSizeOK_pairList (by rw [hcand_part.1]; omega) (by rw [hcand_part.1]; omega)
          (fun p hp => ⟨by have := (hcand_part.2 p hp).1; omega, by have := (hcand_part.2 p hp).2; omega⟩)
      rw [hprops.1]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hM'_next, hMlim,
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by simpa [hprops.1] using hcard_lt),
        hpart_ok, henv⟩
    · rw [hprops.1]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hM'_next, hMlim,
        hbf, hbc, hbp, henv⟩
  fits := by
    intro m t s _ ⟨_, hrem, hM', hMlim, hbf, hbc, hbp, henv⟩
    change SizeOK (m + m + (m + m) + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hM'.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hMlim.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hbf.widen (by omega), hbc.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hbp.widen (by omega), henv.widen (by omega)⟩⟩

private instance : Growth fsDyadRem := by unfold fsDyadRem; infer_instance

noncomputable def fsDyadLoopReg :
    VerifiedRegion (Countdown.output fsDyadRem fsDyadFlag fsDyadStep) :=
  VerifiedRegion.countdown fsDyadRem fsDyadFlag fsDyadStep fsDyadStepReg fsDyadProbe
    (fun s _ => by unfold fsDyadRem fsDyadStep; dsimp only; split_ifs <;> rfl) fsDyadBound

private def fsDyadInitFn (env : FSGraphEnv) : FSDyadState :=
  let n := env.1.1
  let ln := Nat.clog 2 n
  let M_cap := fsMax 4 (ln * ln)
  let T_dyad := Nat.clog 2 M_cap + 1
  let M_lim := 4 * M_cap
  let initPart := (List.range n).map (fsSepPairWord n)
  ((T_dyad, 2, M_lim, 0, n), (initPart, env))

private noncomputable def fsDyadInitReg : VerifiedRegion fsDyadInitFn :=
  ((verified_moving_action (fun env : FSGraphEnv => (env.1.1, env)))
    |>.thenDo (ceilLogRegion.first FSGraphEnv)
    |>.thenDo (verified_moving_action (fun z : ℕ × FSGraphEnv =>
      let M_cap := fsMax 4 (z.1 * z.1)
      (M_cap, (M_cap, z.2))))
    |>.thenDo (ceilLogRegion.first (ℕ × FSGraphEnv))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × FSGraphEnv) =>
      (z.2.2.1.1, (z.1, z.2.1, z.2.2))))
    |>.thenDo (fsSepPairFillReg.first (ℕ × ℕ × FSGraphEnv))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ × FSGraphEnv) =>
      let n := z.1.1; let initPart := z.1.2
      let cl := z.2.1; let M_cap := z.2.2.1; let env := z.2.2.2
      (((cl + 1, 2, 4 * M_cap, 0, n), (initPart, env)) : FSDyadState)))).congr (fun _ => rfl)

def fsDyadPostFn (s : FSDyadState) : Output :=
  (1, s.1.2.2.2.2, s.2.1, [])

noncomputable def fsDyadPostReg : VerifiedRegion fsDyadPostFn :=
  ((verified_moving_action (fun s : FSDyadState => ((0 : ℕ), (s.1.2.2.2.2, s.2.1))))
    |>.thenDo (fsSepPairFillReg.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ)) =>
      ((1, z.2.1, z.2.2, z.1.2) : Output)))).congr (fun _ => rfl)

/-- Top-level compiled deterministic `FarSets` + threshold-sweep rounding algorithm. -/
def farSetsRoundFullFn (p : List ℕ × List ℕ) : Output :=
  let env := buildFSGraphEnv (parseFarSetsRound p.1)
  fsDyadPostFn (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fsDyadInitFn env))

noncomputable def farSetsRoundFullReg : VerifiedRegion farSetsRoundFullFn :=
  ((verified_moving_action (fun p : List ℕ × List ℕ => p.1))
    |>.thenDo parseFarSetsRoundRegion
    |>.thenDo buildFSGraphEnvRegion
    |>.thenDo fsDyadInitReg
    |>.thenDo fsDyadLoopReg
    |>.thenDo fsDyadPostReg).congr (fun _ => rfl)

/-! ### 6.3 Genuine `O((n + m + 1) · (logScale x)^4)` Word-RAM Cost Bound -/

theorem fsDyadStepReg_cost (s : FSDyadState) :
    fsDyadStepReg.plan.cost s = fsDyadRunOneReg.plan.cost (s.2.2, s.1.2.1) + 3 := by
  dsimp only [fsDyadStepReg, fsDyadUpdateReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
  split_ifs <;> omega

theorem fsLog2_le_clog (k : ℕ) : k.log2 ≤ Nat.clog 2 k := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 k

/-- Factored per-`M'` cost bound for `fsDyadRunOneReg` (holds for any `M'` with `clog 2 (4*M') ≤ 4*L`
or more generally `clog 2 (4*M') ≤ L_J`). -/
theorem fsDyadRunOne_cost_bound {d : FarSetsRoundData} (hd : d.Valid)
    {env : FSGraphEnv} (henv_sp : FSGraphEnvSpec d env)
    {L M' : ℕ} (hL2 : 2 ≤ L) (hM'1 : 1 ≤ M')
    (hcl_nm2 : Nat.clog 2 (d.n + d.m + 2) ≤ L)
    (hlog_2eD : (2 * d.ellDen).log2 ≤ L)
    (hJ_le : Nat.clog 2 (4 * M') ≤ 4 * L) :
    fsDyadRunOneReg.plan.cost (env, M') + 5 ≤
      15000 * M' * (d.n + d.m + 1) * L ^ 2 := by
  set n := d.n; set m := d.m; set S := n + m + 1
  set SL := S * L; set SL2 := S * L ^ 2; set MSL2 := M' * S * L ^ 2
  have hL1 : 1 ≤ L := by omega
  have hL_sq : L ≤ L ^ 2 := by nlinarith
  have hcl_n1 : Nat.clog 2 (n + 1) ≤ L := le_trans (Nat.clog_mono_right 2 (by omega)) hcl_nm2
  have h1 := fsDyadRunOneReg_cost (env, M')
  have h2 := farSetsKeepReg_cost (env, M')
  dsimp only at h1 h2
  rw [henv_sp.n_eq, henv_sp.m_eq, henv_sp.ellDen_eq, henv_sp.piNum_len, henv_sp.ellNum_len] at h1
  rw [henv_sp.n_eq, henv_sp.m_eq] at h2
  have hS1 : 1 ≤ S := by omega
  have hSL_le : SL ≤ MSL2 := by
    calc SL = 1 * S * L := by dsimp only [SL]; ring
      _ ≤ M' * S * L ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right S hM'1) hL_sq
  have hS_le_SL2 : S ≤ SL2 := Nat.le_mul_of_pos_right S (Nat.one_le_pow 2 L hL1)
  have hL_le_SL2 : L ≤ SL2 := by
    calc L = 1 * L := (Nat.one_mul L).symm
      _ ≤ S * L ^ 2 := Nat.mul_le_mul hS1 hL_sq
  have hS_le_MSL2 : S ≤ MSL2 := by
    calc S = 1 * S * 1 := by ring
      _ ≤ M' * S * L ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right S hM'1) (Nat.one_le_pow 2 L hL1)
  have hL_le_MSL2 : L ≤ MSL2 := by
    calc L = 1 * 1 * L := by ring
      _ ≤ M' * S * L ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hM'1 hS1) hL_sq
  have ha : Nat.clog 2 (n + 1) + 7 ≤ 5 * L := by omega
  have hb : Nat.clog 2 (n + m + 2) + 8 ≤ 5 * L := by omega
  have h7 : 7 * S * (Nat.clog 2 (n + m + 2) + 8) ≤ 35 * SL := by
    calc 7 * S * (Nat.clog 2 (n + m + 2) + 8) ≤ 7 * S * (5 * L) := Nat.mul_le_mul_left _ hb
      _ = 35 * SL := by dsimp only [SL]; ring
  have h18 : 18 * n + 95 ≤ 115 * SL := by
    have : 18 * n + 95 ≤ 115 * S := by omega
    exact this.trans (by
      calc 115 * S = 115 * (S * 1) := by ring
        _ ≤ 115 * SL := Nat.mul_le_mul_left 115 (Nat.mul_le_mul_left S hL1))
  have hc : 7 * S * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95 ≤ 150 * SL := by omega
  have hprod : (Nat.clog 2 (n + 1) + 7) * (7 * S * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) ≤
      750 * SL2 := by
    calc _ ≤ (5 * L) * (150 * SL) := Nat.mul_le_mul ha hc
      _ = 750 * SL2 := by dsimp only [SL, SL2]; ring
  have htail0 : 128 * n + 4 * m + 615 ≤ 300 * SL2 := by
    have h4 : 4 ≤ L ^ 2 := by nlinarith
    have h0 : 128 * n + 4 * m + 615 ≤ 750 * S := by omega
    calc 128 * n + 4 * m + 615 ≤ 750 * S := h0
      _ ≤ 300 * S * 4 := by omega
      _ ≤ 300 * (S * L ^ 2) := by
          have := Nat.mul_le_mul_left (300 * S) h4
          have hr : 300 * S * L ^ 2 = 300 * (S * L ^ 2) := by ring
          omega
  have hterm_inner :
      (Nat.clog 2 (n + 1) + 7) * (7 * S * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
        128 * n + 4 * m + 9 * Nat.clog 2 (4 * M') + 615 ≤ 1100 * SL2 := by omega
  have h10 : 10 * M' + 2 ≤ 12 * M' := by omega
  have hmain : (10 * M' + 2) *
      ((Nat.clog 2 (n + 1) + 7) * (7 * S * (Nat.clog 2 (n + m + 2) + 8) + 18 * n + 95) +
        128 * n + 4 * m + 9 * Nat.clog 2 (4 * M') + 615) ≤ 13200 * MSL2 := by
    calc _ ≤ (12 * M') * (1100 * SL2) := Nat.mul_le_mul h10 hterm_inner
      _ = 13200 * MSL2 := by dsimp only [SL2, MSL2]; ring
  have hfar_bd : farSetsKeepReg.plan.cost (env, M') ≤ 13500 * MSL2 := by
    dsimp only [n, m, S] at hmain hS_le_MSL2 hL_le_MSL2 ⊢
    omega
  have hlog1 : (2 * d.ellDen).log2 + 1 ≤ 2 * L := by omega
  have h11 : 11 * n + 20 ≤ 31 * S := by omega
  have hsort : 2 * (((2 * d.ellDen).log2 + 1) * (11 * n + 20)) ≤ 124 * SL := by
    calc _ ≤ 2 * ((2 * L) * (31 * S)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hlog1 h11)
      _ = 124 * SL := by dsimp only [SL]; ring
  have hlin : 33 * n + 3 * n + 3 * n + 151 ≤ 200 * SL := by
    have : 33 * n + 3 * n + 3 * n + 151 ≤ 200 * S := by omega
    exact this.trans (by
      calc 200 * S = 200 * (S * 1) := by ring
        _ ≤ 200 * SL := Nat.mul_le_mul_left 200 (Nat.mul_le_mul_left S hL1))
  have hfinal : fsDyadRunOneReg.plan.cost (env, M') + 5 ≤ 15000 * MSL2 := by
    dsimp only [n, m, S] at h7 hsort hlin hfar_bd hSL_le ⊢
    omega
  simpa [MSL2, S, n, m, Nat.mul_assoc] using hfinal

theorem fsFarSetsRoundFull_cost (x : FarSetsRoundInput) (xs : List ℕ) :
    farSetsRoundFullReg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      1200000 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 4 := by
  set d := x.1
  have hd : d.Valid := x.2
  set n := d.n; set m := d.m
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hparse := parseFarSetsRound_eq d
  have henv_sp : FSGraphEnvSpec d (buildFSGraphEnv (parseFarSetsRound raw)) := buildFSGraphEnv_spec d
  set env := buildFSGraphEnv (parseFarSetsRound raw)
  have hS_eq : PublicInput.size x = n + m + 1 := rfl
  have hR_eq : PublicInput.R x = 2 * (2 + n + m + d.U) := rfl
  set L := logScale x
  have hL_ge2 : 2 ≤ L := by
    unfold L logScale
    have hR4 : 4 ≤ PublicInput.R x := by rw [hR_eq]; omega
    have : 1 ≤ Nat.clog 2 (PublicInput.R x) := Nat.clog_pos (by decide) (by omega)
    omega
  have hL1 : 1 ≤ L := by omega
  have hL_sq : L ≤ L ^ 2 := by nlinarith
  have hL_cu : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hL_4 : L ^ 3 ≤ L ^ 4 := by nlinarith
  have hL4_pos : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL1
  have hSz_pos : 1 ≤ n + m + 1 := by omega
  have hnm2_le_R : n + m + 2 ≤ PublicInput.R x := by rw [hR_eq]; omega
  have hcl_nm2 : Nat.clog 2 (n + m + 2) ≤ L := by
    unfold L logScale; exact le_trans (Nat.clog_mono_right 2 hnm2_le_R) (Nat.le_add_right _ _)
  have hcl_n : Nat.clog 2 n ≤ L := le_trans (Nat.clog_mono_right 2 (by omega)) hcl_nm2
  have h2eD_le_R : 2 * d.ellDen ≤ PublicInput.R x := by
    have := hd.ellDen_le; rw [hR_eq]; omega
  have hlog_2eD : (2 * d.ellDen).log2 ≤ L :=
    (fsLog2_le_clog (2 * d.ellDen)).trans
      (le_trans (Nat.clog_mono_right 2 h2eD_le_R) (by unfold L logScale; omega))
  set ln := Nat.clog 2 n
  set M_cap := fsMax 4 (ln * ln)
  have hM_cap_eq : M_cap = max 4 (ln * ln) := fsMax_eq 4 (ln * ln)
  have hM_cap_le : M_cap ≤ 4 * L ^ 2 := by
    rw [hM_cap_eq]
    have hln2 : ln * ln ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hcl_n hcl_n
    exact max_le (by nlinarith) (by omega)
  have h2T_le : 2 ^ (Nat.clog 2 M_cap + 1) ≤ 4 * M_cap := by
    have h1 : 1 ≤ Nat.clog 2 M_cap := Nat.clog_pos (by decide) (by rw [hM_cap_eq]; omega)
    have h2 : 2 ^ (Nat.clog 2 M_cap - 1) < M_cap :=
      Nat.pow_pred_clog_lt_self (by decide) (by rw [hM_cap_eq]; omega)
    have h3 : 2 ^ (Nat.clog 2 M_cap + 1) = 4 * 2 ^ (Nat.clog 2 M_cap - 1) := by
      have : Nat.clog 2 M_cap + 1 = (Nat.clog 2 M_cap - 1) + 2 := by omega
      rw [this, pow_add]; ring
    omega
  have hM_lim_le : 4 * M_cap ≤ 16 * L ^ 2 := by omega
  have hT_le : Nat.clog 2 M_cap + 1 ≤ 4 * L := by
    have hpow : M_cap ≤ 2 ^ (2 * L + 2) := by
      have hL2 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
      calc M_cap ≤ 4 * L ^ 2 := hM_cap_le
        _ ≤ 2 ^ 2 * (2 ^ L) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hL2 2)
        _ = 2 ^ (2 * L + 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcl := Nat.clog_le_of_le_pow hpow
    omega
  have hone_bd : ∀ M' : ℕ, 1 ≤ M' → M' ≤ 4 * M_cap →
      fsDyadRunOneReg.plan.cost (env, M') + 5 ≤
        15000 * M' * (n + m + 1) * L ^ 2 := by
    intro M' hM'1 hM'le
    have hJ_le : Nat.clog 2 (4 * M') ≤ 4 * L := by
      have h4M : 4 * M' ≤ 2 ^ (4 * L) := by
        by_cases hL3 : 3 ≤ L
        · have hL2 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
          have h64 : 64 ≤ 2 ^ (2 * L) := by
            have : 64 = 2 ^ 6 := by decide
            rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
          calc 4 * M' ≤ 64 * L ^ 2 := by omega
            _ ≤ 2 ^ (2 * L) * (2 ^ L) ^ 2 := Nat.mul_le_mul h64 (Nat.pow_le_pow_left hL2 2)
            _ = 2 ^ (4 * L) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        · have hL_eq : L = 2 := by omega
          have h1 : 4 * M' ≤ 256 := by rw [hL_eq] at hM_lim_le; omega
          have h2 : 2 ^ (4 * L) = 256 := by rw [hL_eq]; decide
          omega
      exact Nat.clog_le_of_le_pow h4M
    exact fsDyadRunOne_cost_bound hd henv_sp hL_ge2 hM'1 hcl_nm2 hlog_2eD hJ_le
  -- Sum dyadic loop cost using the exact geometric sum `s.1.2.1 * (2^k - 1)`!
  have hdyad_geom : ∀ (k : ℕ) (s : FSDyadState),
      s.2.2 = env → 1 ≤ s.1.2.1 → s.1.2.2.1 = 4 * M_cap →
      s.1.2.1 * 2 ^ k ≤ 8 * M_cap →
      Countdown.charge fsDyadFlag fsDyadStep fsDyadStepReg.plan.cost k s ≤
        15000 * (s.1.2.1 * (2 ^ k - 1)) * (n + m + 1) * L ^ 2 + 1 := by
    intro k
    induction k with
    | zero => intro s _ _ _ _; simp [Countdown.charge]
    | succ k ih =>
      intro s hs_env hM1 hMlim hpow_le
      simp only [Countdown.charge, fsDyadFlag, ↓reduceIte]
      have hM_le_lim : s.1.2.1 ≤ 4 * M_cap := by
        have : 2 ≤ 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          rw [pow_succ]; omega
        have : s.1.2.1 * 2 ≤ s.1.2.1 * 2 ^ (k + 1) := Nat.mul_le_mul_left _ this
        omega
      have hstep_c : fsDyadStepReg.plan.cost s + 2 ≤ 15000 * s.1.2.1 * (n + m + 1) * L ^ 2 := by
        rw [fsDyadStepReg_cost, hs_env]; exact hone_bd s.1.2.1 hM1 hM_le_lim
      have hnext_props : (fsDyadStep s).2.2 = env ∧ (fsDyadStep s).1.2.2.1 = 4 * M_cap ∧
          (fsDyadStep s).1.2.1 = min (2 * s.1.2.1) (4 * M_cap) := by
        unfold fsDyadStep; dsimp only
        set r := fsDyadRunOneFn (s.2.2, s.1.2.1)
        have hp : r.1 = env := (fsDyadRunOne_props (s.2.2, s.1.2.1)).1.trans hs_env
        rw [hMlim, fsMin_eq]
        by_cases hc : r.2.1.1 = 1 ∧ (s.1.2.2.2.1 = 0 ∨ r.2.1.2 < s.1.2.2.2.2)
        · rw [if_pos hc]; exact ⟨hp, rfl, rfl⟩
        · rw [if_neg hc]; exact ⟨hp, rfl, rfl⟩
      have hM'_next_pos : 1 ≤ (fsDyadStep s).1.2.1 := by
        rw [hnext_props.2.2]; rw [hM_cap_eq]; omega
      have hM'_le_2M : (fsDyadStep s).1.2.1 ≤ 2 * s.1.2.1 := by
        rw [hnext_props.2.2]; exact min_le_left _ _
      have hM'_pow : (fsDyadStep s).1.2.1 * 2 ^ k ≤ 8 * M_cap :=
        (Nat.mul_le_mul_right _ hM'_le_2M).trans (by rw [show 2 * s.1.2.1 * 2 ^ k = s.1.2.1 * 2 ^ (k + 1) by rw [pow_succ]; ring]; exact hpow_le)
      have hih := ih (fsDyadStep s) hnext_props.1 hM'_next_pos hnext_props.2.1 hM'_pow
      have hgeom : s.1.2.1 + (fsDyadStep s).1.2.1 * (2 ^ k - 1) ≤ s.1.2.1 * (2 ^ (k + 1) - 1) := by
        have h1 : (fsDyadStep s).1.2.1 * (2 ^ k - 1) ≤ (2 * s.1.2.1) * (2 ^ k - 1) :=
          Nat.mul_le_mul_right _ hM'_le_2M
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have h2 : s.1.2.1 + 2 * s.1.2.1 * (2 ^ k - 1) = s.1.2.1 * (2 ^ (k + 1) - 1) := by
          zify [h2k, (show 1 ≤ 2 ^ (k + 1) from Nat.one_le_pow _ 2 (by decide))]
          rw [pow_succ]; ring
        omega
      have hmul := Nat.mul_le_mul_right ((n + m + 1) * L ^ 2) (Nat.mul_le_mul_left 15000 hgeom)
      have hdist : 15000 * (s.1.2.1 + (fsDyadStep s).1.2.1 * (2 ^ k - 1)) * ((n + m + 1) * L ^ 2) =
          15000 * s.1.2.1 * (n + m + 1) * L ^ 2 +
          15000 * ((fsDyadStep s).1.2.1 * (2 ^ k - 1)) * (n + m + 1) * L ^ 2 := by ring
      have hdist2 : 15000 * (s.1.2.1 * (2 ^ (k + 1) - 1)) * ((n + m + 1) * L ^ 2) =
          15000 * (s.1.2.1 * (2 ^ (k + 1) - 1)) * (n + m + 1) * L ^ 2 := by ring
      omega
  -- Combine all phases of `farSetsRoundFullReg`
  have hfull_eq : farSetsRoundFullReg.plan.cost (raw, xs) =
      1 + parseFarSetsRoundRegion.plan.cost raw +
      buildFSGraphEnvRegion.plan.cost (parseFarSetsRound raw) +
      fsDyadInitReg.plan.cost env +
      fsDyadLoopReg.plan.cost (fsDyadInitFn env) +
      fsDyadPostReg.plan.cost (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fsDyadInitFn env)) := by
    dsimp only [farSetsRoundFullReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
    rfl
  rw [show Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x) = raw from rfl, hfull_eq]
  have hpc : parseFarSetsRoundRegion.plan.cost raw ≤ 6 * n + 6 * m + 25 := by
    have h0 := parseFarSetsRoundRegion_cost raw
    have hhdr : raw.getD 3 0 = n ∧ raw.getD 4 0 = m := by
      have h1 := congrArg (fun f : FSFlatIn => (f.1.1, f.1.2.1)) hparse
      simpa [parseFarSetsRound, Prod.mk.injEq] using h1
    rw [hhdr.1, hhdr.2] at h0; exact h0
  have hbc : buildFSGraphEnvRegion.plan.cost (parseFarSetsRound raw) ≤ 29 * n + 19 * m + 55 := by
    have h0 := buildFSGraphEnvRegion_cost (parseFarSetsRound raw)
    have h1 : (parseFarSetsRound raw).1.1 = n ∧ (parseFarSetsRound raw).1.2.1 = m := by
      rw [hparse]; exact ⟨rfl, rfl⟩
    rw [h1.1, h1.2] at h0; exact h0
  have hic : fsDyadInitReg.plan.cost env ≤ 3 * n + 2 * L + 2 * (4 * L) + 30 := by
    dsimp only [fsDyadInitReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    have hcl1 : ceilLogRegion.plan.cost n = 2 * n.log2 + 6 := rfl
    have hcl2 : ceilLogRegion.plan.cost M_cap = 2 * M_cap.log2 + 6 := rfl
    have hlg1 : n.log2 ≤ L := (fsLog2_le_clog n).trans hcl_n
    have hlg2 : M_cap.log2 ≤ 4 * L := (fsLog2_le_clog M_cap).trans (by omega)
    change (((((1 + ceilLogRegion.plan.cost env.1.1) + 1) +
      ceilLogRegion.plan.cost (fsMax 4 (Nat.clog 2 env.1.1 * Nat.clog 2 env.1.1))) + 1) +
      fsSepPairWork env.1.1) + 1 ≤ _
    rw [henv_sp.n_eq]
    change (((((1 + ceilLogRegion.plan.cost n) + 1) + ceilLogRegion.plan.cost M_cap) + 1) +
      (3 * n + 4)) + 1 ≤ _
    rw [hcl1, hcl2]; omega
  have hpost : fsDyadPostReg.plan.cost
      (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fsDyadInitFn env)) = 6 := by
    dsimp only [fsDyadPostReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    change (1 + fsSepPairWork 0) + 1 = 6; rfl
  have hloop : fsDyadLoopReg.plan.cost (fsDyadInitFn env) ≤ 480000 * (n + m + 1) * L ^ 4 + 1 := by
    have hloop_eq : fsDyadLoopReg.plan.cost (fsDyadInitFn env) =
        Countdown.charge fsDyadFlag fsDyadStep fsDyadStepReg.plan.cost
          (fsDyadInitFn env).1.1 (fsDyadInitFn env) := rfl
    rw [hloop_eq]
    have hrem_init : (fsDyadInitFn env).1.1 = Nat.clog 2 M_cap + 1 := by
      unfold fsDyadInitFn; dsimp only; rw [henv_sp.n_eq]
    rw [hrem_init]
    have hinit_p : (fsDyadInitFn env).2.2 = env ∧ 1 ≤ (fsDyadInitFn env).1.2.1 ∧
        (fsDyadInitFn env).1.2.2.1 = 4 * M_cap := by
      unfold fsDyadInitFn; dsimp only; rw [henv_sp.n_eq]; exact ⟨rfl, by omega, rfl⟩
    have hpow_init : (fsDyadInitFn env).1.2.1 * 2 ^ (Nat.clog 2 M_cap + 1) ≤ 8 * M_cap := by
      unfold fsDyadInitFn; dsimp only; omega
    have hg := hdyad_geom (Nat.clog 2 M_cap + 1) (fsDyadInitFn env)
      hinit_p.1 hinit_p.2.1 hinit_p.2.2 hpow_init
    refine hg.trans ?_
    have h2M_le : (fsDyadInitFn env).1.2.1 * (2 ^ (Nat.clog 2 M_cap + 1) - 1) ≤ 32 * L ^ 2 := by
      unfold fsDyadInitFn; dsimp only
      have : 2 * (2 ^ (Nat.clog 2 M_cap + 1) - 1) ≤ 8 * M_cap := by omega
      omega
    have hprod : 15000 * ((fsDyadInitFn env).1.2.1 * (2 ^ (Nat.clog 2 M_cap + 1) - 1)) *
        (n + m + 1) * L ^ 2 ≤ 480000 * (n + m + 1) * L ^ 4 := by
      calc _ ≤ 15000 * (32 * L ^ 2) * (n + m + 1) * L ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2M_le))
        _ = 480000 * (n + m + 1) * L ^ 4 := by ring
    omega
  set SL4 := (n + m + 1) * L ^ 4
  set XL4 := (PublicInput.size x + xs.length + 1) * L ^ 4
  have hS_le : n + m + 1 ≤ PublicInput.size x + xs.length + 1 := by rw [hS_eq]; omega
  have hSL4 : SL4 ≤ XL4 := Nat.mul_le_mul_right _ hS_le
  have hlin_all : 1 + (6 * n + 6 * m + 25) + (29 * n + 19 * m + 55) + (3 * n + 2 * L + 2 * (4 * L) + 30) + 6 + 1 ≤
      500 * SL4 := by
    have hSL : L ≤ SL4 := by
      calc L = 1 * L := (Nat.one_mul L).symm
        _ ≤ (n + m + 1) * L ^ 4 := Nat.mul_le_mul hSz_pos (hL_sq.trans (hL_cu.trans hL_4))
    have hS1 : n + m + 1 ≤ SL4 := Nat.le_mul_of_pos_right _ hL4_pos
    omega
  have hloop' : fsDyadLoopReg.plan.cost (fsDyadInitFn env) ≤ 480000 * SL4 + 1 := by
    simpa [SL4, Nat.mul_assoc] using hloop
  have hgoal_eq : 1200000 * (PublicInput.size x + xs.length + 1) * L ^ 4 = 1200000 * XL4 := by
    dsimp only [XL4]; ring
  rw [hgoal_eq]
  omega

/-! ### 6.4 Unconditional Deterministic Soundness & `tFarSetsRound` (`SolvesNearLinear`) -/

/-- Exact helper: `FarInTrunc Γ ℓ (1/48) (1/(96*J)) A W` (`3 ≤ J`) implies full-graph
`vertexDist Γ ℓ a w > 1 / (96 * J)` for every `a ∈ A, w ∈ W`. -/
private theorem fsFarInTrunc_to_full {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {J : ℕ} (hJ3 : 3 ≤ J) {A W : Finset (Fin n)}
    (hfar : FarInTrunc Γ ℓ (1 / 48) (1 / (96 * (J : ℝ))) A W)
    {a w : Fin n} (ha : a ∈ A) (hw : w ∈ W) (hreach : Γ.Reachable a w) :
    1 / (96 * (J : ℝ)) < vertexDist Γ ℓ a w := by
  by_contra hle
  push Not at hle
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlt_half : vertexDist Γ ℓ a w ≤ 1 / 96 := by
    refine hle.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 96)]
    have hJ3R : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ3
    linarith
  obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ hreach
  have hlift : ∀ {u v : Fin n} (q : Γ.Walk u v), vertexPathLen ℓ q ≤ 1 / 96 →
      ∃ q' : (truncGraph Γ ℓ (1 / 48)).Walk u v, vertexPathLen ℓ q' = vertexPathLen ℓ q := by
    intro u v q
    induction q with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons x y z hxy q' ih =>
      intro hlen
      simp only [vertexPathLen] at hlen
      have hq'nn := vertexPathLen_nonneg hℓ q'
      have hx : ℓ x ≤ 1 / 48 := by linarith [hℓ y]
      have hy : ℓ y ≤ 1 / 48 := by linarith [hℓ x]
      have hq'le : vertexPathLen ℓ q' ≤ 1 / 96 := by linarith [hℓ x, hℓ y]
      obtain ⟨r', hr'⟩ := ih hq'le
      exact ⟨.cons ⟨hxy, hx, hy⟩ r', by simp only [vertexPathLen, hr']⟩
  obtain ⟨q', hq'⟩ := hlift p.1 (hp ▸ hlt_half)
  have htr_le : vertexDist (truncGraph Γ ℓ (1 / 48)) ℓ a w ≤ vertexDist Γ ℓ a w := by
    rw [← hp, ← hq']; exact vertexDist_le_walkLen (truncGraph Γ ℓ (1 / 48)) hℓ q'
  have hgt := hfar a ha w hw ⟨q'⟩
  linarith

/-- Part 1 of dyadic soundness: basic partition validity, edge separation, balance invariant, and
optimality across every visited dyadic `M' = 2 * 2^j` (`j < T_dyad`), parameterized by ANY
dyadic bound `M_cap ≥ 4` and `T_dyad` with `2 * 2^T_dyad ≤ 8 * M_cap`. -/
theorem fsDyad_basic_run {d : FarSetsRoundData} (hd : d.Valid)
    {env : FSGraphEnv} (henv_sp : FSGraphEnvSpec d env)
    {M_cap T_dyad : ℕ} (h2T_le : 2 * 2 ^ T_dyad ≤ 8 * M_cap) :
    let initPart := (List.range d.n).map (fsSepPairWord d.n)
    let initSt : FSDyadState := ((T_dyad, 2, 4 * M_cap, 0, d.n), (initPart, env))
    let finSt := Countdown.run fsDyadFlag fsDyadStep T_dyad initSt
    finSt.2.2 = env ∧ finSt.2.1.length = d.n ∧
    (∀ v : Fin d.n, finSt.2.1.getD v.val (0, 0) = (0, 1) ∨
      finSt.2.1.getD v.val (0, 0) = (1, 0) ∨ finSt.2.1.getD v.val (0, 0) = (0, 0)) ∧
    (∀ {Γ : SimpleGraph (Fin d.n)}, IsBidirectedOf d.toDigraph Γ →
      ∀ u ∈ FarSetsRoundData.leftSet d.n finSt.2.1,
        ∀ v ∈ FarSetsRoundData.rightSet d.n finSt.2.1, ¬ Γ.Adj u v) ∧
    (finSt.1.2.2.2.1 = 0 ∨ finSt.1.2.2.2.1 = 1) ∧
    (finSt.1.2.2.2.1 = 1 →
      finSt.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n finSt.2.1).card ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal) ∧
    (∀ j < T_dyad, (fsDyadRunOneFn (env, 2 * 2 ^ j)).2.1.1 = 1 →
      finSt.1.2.2.2.1 = 1 ∧ finSt.1.2.2.2.2 ≤ (fsDyadRunOneFn (env, 2 * 2 ^ j)).2.1.2) := by
  classical
  have hstep_basic : ∀ (s : FSDyadState), s.2.2 = env →
      s.2.1.length = d.n ∧
      (∀ v : Fin d.n, s.2.1.getD v.val (0, 0) = (0, 1) ∨
        s.2.1.getD v.val (0, 0) = (1, 0) ∨ s.2.1.getD v.val (0, 0) = (0, 0)) ∧
      (∀ {Γ : SimpleGraph (Fin d.n)}, IsBidirectedOf d.toDigraph Γ →
        ∀ u ∈ FarSetsRoundData.leftSet d.n s.2.1,
          ∀ v ∈ FarSetsRoundData.rightSet d.n s.2.1, ¬ Γ.Adj u v) ∧
      (s.1.2.2.2.1 = 0 ∨ s.1.2.2.2.1 = 1) ∧
      (s.1.2.2.2.1 = 1 →
        s.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n s.2.1).card ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n s.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n s.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal) →
      let s' := fsDyadStep s
      s'.2.2 = env ∧ s'.2.1.length = d.n ∧
      (∀ v : Fin d.n, s'.2.1.getD v.val (0, 0) = (0, 1) ∨
        s'.2.1.getD v.val (0, 0) = (1, 0) ∨ s'.2.1.getD v.val (0, 0) = (0, 0)) ∧
      (∀ {Γ : SimpleGraph (Fin d.n)}, IsBidirectedOf d.toDigraph Γ →
        ∀ u ∈ FarSetsRoundData.leftSet d.n s'.2.1,
          ∀ v ∈ FarSetsRoundData.rightSet d.n s'.2.1, ¬ Γ.Adj u v) ∧
      (s'.1.2.2.2.1 = 0 ∨ s'.1.2.2.2.1 = 1) ∧
      (s'.1.2.2.2.1 = 1 →
        s'.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n s'.2.1).card ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n s'.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n s'.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal) ∧
      (s.1.2.2.2.1 = 1 → s'.1.2.2.2.1 = 1 ∧ s'.1.2.2.2.2 ≤ s.1.2.2.2.2) ∧
      ((fsDyadRunOneFn (env, s.1.2.1)).2.1.1 = 1 →
        s'.1.2.2.2.1 = 1 ∧ s'.1.2.2.2.2 ≤ (fsDyadRunOneFn (env, s.1.2.1)).2.1.2) := by
    intro s hs_env ⟨hlen, hvals, hsep, hbf01, hbf1⟩
    have hrun_props := fsDyadRunOne_props (env, s.1.2.1)
    have hcand_spec :
        let res := fsDyadRunOneFn (env, s.1.2.1)
        res.2.1.1 = 1 →
        res.2.2.length = d.n ∧
        (∀ v : Fin d.n, res.2.2.getD v.val (0, 0) = (0, 1) ∨
          res.2.2.getD v.val (0, 0) = (1, 0) ∨ res.2.2.getD v.val (0, 0) = (0, 0)) ∧
        (∀ {Γ : SimpleGraph (Fin d.n)}, IsBidirectedOf d.toDigraph Γ →
          ∀ u ∈ FarSetsRoundData.leftSet d.n res.2.2,
            ∀ v ∈ FarSetsRoundData.rightSet d.n res.2.2, ¬ Γ.Adj u v) ∧
        res.2.1.2 = (FarSetsRoundData.sepSet d.n res.2.2).card ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n res.2.2, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n res.2.2, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal := by
      intro res hcf1
      have hfs_env : (farSetsRun (env, s.1.2.1)).1 = env := by
        have haux : ∀ t (st : FarSetsState), (Countdown.run farSetsFlag farSetsStep t st).2.1 = st.2.1 := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro st; simp only [Countdown.run]; split_ifs
            · exact (ih (farSetsStep st)).trans (farSetsStep_pres st).1
            · rfl
        unfold farSetsRun Countdown.output farSetsRem; dsimp only; exact haux _ (farSetsInit _)
      have hpi_sum : (∑ v : Fin d.n, env.2.2.2.2.1.getD v.val 0) = d.piTotal := by
        rw [Finset.sum_congr rfl fun v _ => henv_sp.piNum_eq v]; rfl
      have hkD_le : d.kappaDen ≤ 8 * d.kappaNum := by have := hd.kappa_ge_one; omega
      have hsw_helper : ∀ (scale a_sc b_sc : ℕ) (src : List ℕ),
          let sw := fsSweepRun ((d.n, scale, a_sc, b_sc, d.piTotal, d.kappaNum, d.kappaDen),
            (env.2.2.2.2.1, msDijkstra (env, (0, src)), env.2.2.2.2.2.1))
          sw.1.1 = 1 →
          sw.2.length = d.n ∧
          (∀ v : Fin d.n, sw.2.getD v.val (0, 0) = (0, 1) ∨
            sw.2.getD v.val (0, 0) = (1, 0) ∨ sw.2.getD v.val (0, 0) = (0, 0)) ∧
          (∀ {Γ : SimpleGraph (Fin d.n)}, IsBidirectedOf d.toDigraph Γ →
            ∀ u ∈ FarSetsRoundData.leftSet d.n sw.2,
              ∀ v ∈ FarSetsRoundData.rightSet d.n sw.2, ¬ Γ.Adj u v) ∧
          sw.1.2 = (FarSetsRoundData.sepSet d.n sw.2).card ∧
          8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n sw.2, d.piNum v) ≤
            (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
          8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n sw.2, d.piNum v) ≤
            (8 * d.kappaNum - d.kappaDen) * d.piTotal := by
        intro scale a_sc b_sc src sw hsw1
        have hsp_bot := fsSweep_spec (Γ := ⊥) (scale := scale) (a_sc := a_sc) (b_sc := b_sc)
          (distList := msDijkstra (env, (0, src))) (ellList := env.2.2.2.2.2.1)
          hpi_sum hkD_le (fun _ _ h => False.elim h)
        obtain ⟨hslen, hsvals, _, _, hs1, _⟩ := hsp_bot
        obtain ⟨hscard, hsA, hsB⟩ := hs1 hsw1
        have hsum_eq : ∀ T : Finset (Fin d.n),
            (∑ v ∈ T, env.2.2.2.2.1.getD v.val 0) = ∑ v ∈ T, d.piNum v := fun T =>
          Finset.sum_congr rfl fun v _ => henv_sp.piNum_eq v
        rw [hsum_eq] at hsA
        rw [hsum_eq] at hsB
        refine ⟨hslen, hsvals, ?_, hscard, hsA, hsB⟩
        intro Γ hbi
        have hlip : ∀ u v : Fin d.n, Γ.Adj u v →
            (msDijkstra (env, (0, src))).getD v.val 0 ≤
              (msDijkstra (env, (0, src))).getD u.val 0 +
              env.2.2.2.2.2.1.getD u.val 0 + env.2.2.2.2.2.1.getD v.val 0 := by
          intro u v huv
          rw [henv_sp.ellNum_eq u, henv_sp.ellNum_eq v]
          exact msDijkstra_full_edgeLip hd hbi henv_sp src u v huv
        exact (fsSweep_spec (Γ := Γ) (scale := scale) (a_sc := a_sc) (b_sc := b_sc)
          hpi_sum hkD_le hlip).2.2.1
      dsimp only [res, fsDyadRunOneFn, fsDyadDispFn, fsDyadDisp23Fn] at hcf1 ⊢
      split_ifs at hcf1 ⊢
      · unfold fsDyadSt1Fn fsSweepKeepEnvFn at hcf1 ⊢; dsimp only at hcf1 ⊢
        rw [hfs_env, henv_sp.n_eq, henv_sp.ellDen_eq, henv_sp.piTotal_eq,
            henv_sp.kappaNum_eq, henv_sp.kappaDen_eq] at hcf1 ⊢
        exact hsw_helper 2 d.ellDen (2 * d.ellDen) _ hcf1
      · unfold fsDyadSt2Fn fsSweepKeepEnvFn at hcf1 ⊢; dsimp only at hcf1 ⊢
        rw [hfs_env, henv_sp.n_eq, henv_sp.ellDen_eq, henv_sp.piTotal_eq,
            henv_sp.kappaNum_eq, henv_sp.kappaDen_eq] at hcf1 ⊢
        exact hsw_helper (48 * (farSetsRun (env, s.1.2.1)).2.1.2.2) 0 d.ellDen _ hcf1
      · unfold fsDyadSt3Fn at hcf1; dsimp only at hcf1; omega
    unfold fsDyadStep; dsimp only
    rw [hs_env]
    set res := fsDyadRunOneFn (env, s.1.2.1)
    have hres_env : res.1 = env := hrun_props.1
    split_ifs with htake
    · obtain ⟨hclen, hcvals, hcsep, hccard, hcA, hcB⟩ := hcand_spec htake.1
      have hcard_le_n : res.2.1.2 ≤ env.1.1 := by
        rw [hccard, henv_sp.n_eq]
        exact (Finset.card_le_univ _).trans (by simp)
      rw [hres_env]; dsimp only
      rw [fsMin_eq, Nat.min_eq_left hcard_le_n]
      refine ⟨rfl, hclen, hcvals, hcsep, Or.inr rfl, fun _ => ⟨hccard, hcA, hcB⟩, ?_, ?_⟩
      · intro hs1; rcases htake.2 with h0 | hlt
        · omega
        · exact ⟨rfl, le_of_lt hlt⟩
      · intro _; exact ⟨rfl, le_rfl⟩
    · rw [hres_env]; dsimp only
      refine ⟨rfl, hlen, hvals, hsep, hbf01, hbf1, fun hs1 => ⟨hs1, le_rfl⟩, ?_⟩
      intro hcf1
      have hnot : ¬ (s.1.2.2.2.1 = 0 ∨ res.2.1.2 < s.1.2.2.2.2) := fun h => htake ⟨hcf1, h⟩
      have hs1 : s.1.2.2.2.1 = 1 := by rcases hbf01 with h | h <;> omega
      exact ⟨hs1, by omega⟩
  have hrun_inv : ∀ (k : ℕ) (s : FSDyadState),
      s.2.2 = env → s.1.2.2.1 = 4 * M_cap → s.1.2.1 * 2 ^ k ≤ 8 * M_cap →
      s.2.1.length = d.n ∧
      (∀ v : Fin d.n, s.2.1.getD v.val (0, 0) = (0, 1) ∨
        s.2.1.getD v.val (0, 0) = (1, 0) ∨ s.2.1.getD v.val (0, 0) = (0, 0)) ∧
      (∀ {Γ : SimpleGraph (Fin d.n)}, IsBidirectedOf d.toDigraph Γ →
        ∀ u ∈ FarSetsRoundData.leftSet d.n s.2.1,
          ∀ v ∈ FarSetsRoundData.rightSet d.n s.2.1, ¬ Γ.Adj u v) ∧
      (s.1.2.2.2.1 = 0 ∨ s.1.2.2.2.1 = 1) ∧
      (s.1.2.2.2.1 = 1 →
        s.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n s.2.1).card ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n s.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n s.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal) →
      let fin := Countdown.run fsDyadFlag fsDyadStep k s
      fin.2.2 = env ∧ fin.2.1.length = d.n ∧
      (∀ v : Fin d.n, fin.2.1.getD v.val (0, 0) = (0, 1) ∨
        fin.2.1.getD v.val (0, 0) = (1, 0) ∨ fin.2.1.getD v.val (0, 0) = (0, 0)) ∧
      (∀ {Γ : SimpleGraph (Fin d.n)}, IsBidirectedOf d.toDigraph Γ →
        ∀ u ∈ FarSetsRoundData.leftSet d.n fin.2.1,
          ∀ v ∈ FarSetsRoundData.rightSet d.n fin.2.1, ¬ Γ.Adj u v) ∧
      (fin.1.2.2.2.1 = 0 ∨ fin.1.2.2.2.1 = 1) ∧
      (fin.1.2.2.2.1 = 1 →
        fin.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n fin.2.1).card ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n fin.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
        8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n fin.2.1, d.piNum v) ≤
          (8 * d.kappaNum - d.kappaDen) * d.piTotal) ∧
      (s.1.2.2.2.1 = 1 → fin.1.2.2.2.1 = 1 ∧ fin.1.2.2.2.2 ≤ s.1.2.2.2.2) ∧
      (∀ j < k, (fsDyadRunOneFn (env, s.1.2.1 * 2 ^ j)).2.1.1 = 1 →
        fin.1.2.2.2.1 = 1 ∧ fin.1.2.2.2.2 ≤ (fsDyadRunOneFn (env, s.1.2.1 * 2 ^ j)).2.1.2) := by
    intro k
    induction k with
    | zero =>
      intro s hs_env _ _ ⟨hlen, hvals, hsep, hbf01, hbf1⟩
      simp only [Countdown.run]
      exact ⟨hs_env, hlen, hvals, hsep, hbf01, hbf1, fun h => ⟨h, le_rfl⟩, fun _ h => by omega⟩
    | succ k ih =>
      intro s hs_env hlim hpow hbasic
      simp only [Countdown.run, fsDyadFlag, ↓reduceIte]
      have hst := hstep_basic s hs_env hbasic
      have hlim' : (fsDyadStep s).1.2.2.1 = 4 * M_cap := by
        unfold fsDyadStep; dsimp only; split_ifs <;> exact hlim
      have hM'_eq : (fsDyadStep s).1.2.1 = min (2 * s.1.2.1) (4 * M_cap) := by
        unfold fsDyadStep; dsimp only; rw [hlim, fsMin_eq]; split_ifs <;> rfl
      have hpow' : (fsDyadStep s).1.2.1 * 2 ^ k ≤ 8 * M_cap := by
        rw [hM'_eq]
        calc min (2 * s.1.2.1) (4 * M_cap) * 2 ^ k
            ≤ (2 * s.1.2.1) * 2 ^ k := Nat.mul_le_mul_right _ (min_le_left _ _)
          _ = s.1.2.1 * 2 ^ (k + 1) := by rw [pow_succ]; ring
          _ ≤ 8 * M_cap := hpow
      have hih := ih (fsDyadStep s) hst.1 hlim' hpow'
        ⟨hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1⟩
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, ?_, ?_⟩
      · intro hs1
        obtain ⟨hs'1, hs'le⟩ := hst.2.2.2.2.2.2.1 hs1
        obtain ⟨hf1, hfle⟩ := hih.2.2.2.2.2.2.1 hs'1
        exact ⟨hf1, hfle.trans hs'le⟩
      · intro j hj hcand
        cases j with
        | zero =>
          simp only [pow_zero, Nat.mul_one] at hcand ⊢
          obtain ⟨hs'1, hs'le⟩ := hst.2.2.2.2.2.2.2 hcand
          obtain ⟨hf1, hfle⟩ := hih.2.2.2.2.2.2.1 hs'1
          exact ⟨hf1, hfle.trans hs'le⟩
        | succ j =>
          have h2M_le : 2 * s.1.2.1 ≤ 4 * M_cap := by
            have h4 : 4 ≤ 2 ^ (k + 1) := by
              have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have : s.1.2.1 * 4 ≤ s.1.2.1 * 2 ^ (k + 1) := Nat.mul_le_mul_left _ h4
            omega
          have hM'_2 : (fsDyadStep s).1.2.1 = 2 * s.1.2.1 := by
            rw [hM'_eq, Nat.min_eq_left h2M_le]
          have hmul_eq : s.1.2.1 * 2 ^ (j + 1) = (fsDyadStep s).1.2.1 * 2 ^ j := by
            rw [hM'_2, pow_succ]; ring
          rw [hmul_eq] at hcand ⊢
          exact hih.2.2.2.2.2.2.2 j (by omega) hcand
  set initPart := (List.range d.n).map (fsSepPairWord d.n)
  have hget0 : ∀ v : Fin d.n, initPart.getD v.val (0, 0) = (0, 1) := fun v => by
    dsimp only [initPart]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]; rfl
  have hres := hrun_inv T_dyad ((T_dyad, 2, 4 * M_cap, 0, d.n), (initPart, env))
    rfl rfl h2T_le
    ⟨by simp [initPart], fun v => Or.inl (hget0 v),
     fun _ u hu _ _ => by
       have h1 : initPart.getD u.val (0, 0) = (1, 0) := (Finset.mem_filter.mp hu).2
       rw [hget0 u] at h1; exact absurd h1 (by decide),
     Or.inl rfl, fun h => by dsimp only at h; omega⟩
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2⟩

/-- Part 2 of dyadic soundness: for ANY visited `M' = 2 * 2^j` (`j < T_dyad`) where
`farSetsRun (env, M')` does not return `status = 3`, the final output `finSt` is
`(1 - 1 / (8 * κ))`-balanced with `|S| ≤ 192 * Real.log (4 * M') * ∑ ℓ`. -/
private theorem fsDyad_visited_bound {d : FarSetsRoundData} (hd : d.Valid)
    {env : FSGraphEnv} (henv_sp : FSGraphEnvSpec d env)
    {finSt : FSDyadState}
    (hfin_b1 : finSt.1.2.2.2.1 = 1 →
      finSt.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n finSt.2.1).card ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal)
    {M' : ℕ} (hM'2 : 2 ≤ M')
    (hfin_opt : (fsDyadRunOneFn (env, M')).2.1.1 = 1 →
      finSt.1.2.2.2.1 = 1 ∧ finSt.1.2.2.2.2 ≤ (fsDyadRunOneFn (env, M')).2.1.2)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ) (hconn : Γ.Connected)
    {k : ℕ} {f : Fin d.n → Fin k → ℝ}
    (hcent : IsCentred (d.toMeasure hd) f) (hnorm : (3 / 4 : ℝ) ≤ normSq (d.toMeasure hd) f)
    (hbound : ∀ v : Fin d.n, vecNormSq (f v) ≤ d.kappaReal)
    (hflip : ∀ u v : Fin d.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (d.ellReal u + d.ellReal v) / 2)
    (hne3 : (farSetsRun (env, M')).2.1.1 ≠ 3) :
    (d.toMeasure hd).measure (FarSetsRoundData.leftSet d.n finSt.2.1) ≤ 1 - 1 / (8 * d.kappaReal) ∧
    (d.toMeasure hd).measure (FarSetsRoundData.rightSet d.n finSt.2.1) ≤ 1 - 1 / (8 * d.kappaReal) ∧
    ((FarSetsRoundData.sepSet d.n finSt.2.1).card : ℝ) ≤
      192 * Real.log (4 * (M' : ℝ)) * ∑ v : Fin d.n, d.ellReal v := by
  classical
  have hfs := farSets_spec hd hbi henv_sp hM'2
  dsimp only at hfs
  obtain ⟨hfs_env, hJ_eq, hst_cases, hst1, hst2, _⟩ := hfs
  set out := farSetsRun (env, M')
  set J := out.2.1.2.2
  have hJ3 : 3 ≤ J := by
    rw [hJ_eq]
    have hpow : 4 * M' ≤ 2 ^ Nat.clog 2 (4 * M') := Nat.le_pow_clog (by decide) (4 * M')
    by_contra hlt
    have h1 : Nat.clog 2 (4 * M') ≤ 2 := by omega
    have h2 : 2 ^ Nat.clog 2 (4 * M') ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) h1
    omega
  have hJ_log : (J : ℝ) ≤ 2 * Real.log (4 * (M' : ℝ)) := by
    rw [hJ_eq]
    have he1 : Real.exp 1 ≤ 2.72 := by
      have h := Real.exp_one_lt_d9; linarith
    have he_pow : ∀ k : ℕ, 4 ≤ k → Real.exp (k : ℝ) ≤ (4 : ℝ) ^ (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk4 : 4 ≤ k
        · have h1 := ih hk4
          have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [hsub, pow_succ, Nat.cast_add, Nat.cast_one, Real.exp_add]
          exact mul_le_mul h1 (by linarith) (Real.exp_pos _).le (by positivity)
        · have hk3 : k = 3 := by omega
          subst hk3
          have h4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [show ((3 + 1 : ℕ) : ℝ) = 4 by norm_num, h4, show (3 + 1 - 1 : ℕ) = 3 by decide]
          have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
          nlinarith [show (2.72 : ℝ) ^ 4 = 54.73632256 by norm_num]
    have h4M_pos : (0 : ℝ) < 4 * (M' : ℝ) := by positivity
    rw [← Real.exp_le_exp, mul_comm 2, Real.exp_mul, Real.exp_log h4M_pos]
    have h4M8 : (8 : ℝ) ≤ 4 * (M' : ℝ) := by
      have h2 : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'2
      linarith
    by_cases hJ4 : 4 ≤ Nat.clog 2 (4 * M')
    · have hlt : (2 : ℝ) ^ (Nat.clog 2 (4 * M') - 1) < 4 * (M' : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self (by decide) (by omega : 1 < 4 * M')
      have hsq : (4 : ℝ) ^ (Nat.clog 2 (4 * M') - 1) ≤ (4 * (M' : ℝ)) ^ 2 := by
        have h4eq : (4 : ℝ) ^ (Nat.clog 2 (4 * M') - 1) = ((2 : ℝ) ^ (Nat.clog 2 (4 * M') - 1)) ^ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
        rw [h4eq]; exact pow_le_pow_left₀ (by positivity) hlt.le 2
      have hsq2 : (4 * (M' : ℝ)) ^ (2 : ℝ) = (4 * (M' : ℝ)) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hsq2]; exact (he_pow _ hJ4).trans hsq
    · have hJ3' : Nat.clog 2 (4 * M') = 3 := by rw [← hJ_eq]; omega
      rw [hJ3']
      have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq2 : (4 * (M' : ℝ)) ^ (2 : ℝ) = (4 * (M' : ℝ)) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, h3, hsq2]
      have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
      nlinarith [show (2.72 : ℝ) ^ 3 = 20.123648 by norm_num]
  have hπ_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast hd.piTotal_pos
  have hkD_pos : (0 : ℝ) < (d.kappaDen : ℝ) := by exact_mod_cast (by have := hd.kappaDen_pos; omega : 0 < d.kappaDen)
  have hkN_pos : (0 : ℝ) < (d.kappaNum : ℝ) := by exact_mod_cast (by have := hd.kappaDen_pos; have := hd.kappa_ge_one; omega : 0 < d.kappaNum)
  have hden_pos : (0 : ℝ) < (d.ellDen : ℝ) := by exact_mod_cast (by have := hd.ellDen_pos; omega : 0 < d.ellDen)
  have hκ1 : 1 ≤ d.kappaReal := hd.kappaReal_ge_one
  have hL_nn : 0 ≤ ∑ v : Fin d.n, d.ellReal v :=
    Finset.sum_nonneg fun v _ => FarSetsRoundData.Valid.ellReal_nonneg v
  have hpi_sum : (∑ v : Fin d.n, env.2.2.2.2.1.getD v.val 0) = d.piTotal := by
    rw [Finset.sum_congr rfl fun v _ => henv_sp.piNum_eq v]; rfl
  have hkD_le : d.kappaDen ≤ 8 * d.kappaNum := by have := hd.kappa_ge_one; omega
  have hbal_from_int : ∀ T : Finset (Fin d.n),
      8 * d.kappaNum * (∑ v ∈ T, d.piNum v) ≤ (8 * d.kappaNum - d.kappaDen) * d.piTotal →
      (d.toMeasure hd).measure T ≤ 1 - 1 / (8 * d.kappaReal) := by
    intro T hle
    have hcast : (8 * d.kappaNum : ℝ) * (∑ v ∈ T, (d.piNum v : ℝ)) ≤
        ((8 * d.kappaNum : ℝ) - (d.kappaDen : ℝ)) * (d.piTotal : ℝ) := by
      have h1 : ((8 * d.kappaNum * ∑ v ∈ T, d.piNum v : ℕ) : ℝ) ≤
          (((8 * d.kappaNum - d.kappaDen) * d.piTotal : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast [hkD_le] at h1
      exact h1
    change (∑ v ∈ T, (d.piNum v : ℝ) / (d.piTotal : ℝ)) ≤
      1 - 1 / (8 * ((d.kappaNum : ℝ) / (d.kappaDen : ℝ)))
    rw [← Finset.sum_div]
    have h1 : (∑ v ∈ T, (d.piNum v : ℝ)) / (d.piTotal : ℝ) ≤
        ((8 * (d.kappaNum : ℝ) - (d.kappaDen : ℝ)) / (8 * (d.kappaNum : ℝ))) := by
      rw [div_le_div_iff₀ hπ_pos (by positivity)]; linarith
    have h2 : ((8 * (d.kappaNum : ℝ) - (d.kappaDen : ℝ)) / (8 * (d.kappaNum : ℝ))) =
        1 - 1 / (8 * ((d.kappaNum : ℝ) / (d.kappaDen : ℝ))) := by
      field_simp [ne_of_gt hkN_pos, ne_of_gt hkD_pos]
    linarith
  have hbal_to_int : ∀ T : Finset (Fin d.n),
      1 / (8 * d.kappaReal) ≤ (d.toMeasure hd).measure T →
      8 * d.kappaNum * (d.piTotal - ∑ v ∈ T, env.2.2.2.2.1.getD v.val 0) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal := by
    intro T hge
    have hsum_eq : (∑ v ∈ T, env.2.2.2.2.1.getD v.val 0) = ∑ v ∈ T, d.piNum v :=
      Finset.sum_congr rfl fun v _ => henv_sp.piNum_eq v
    rw [hsum_eq]
    have hT_le : ∑ v ∈ T, d.piNum v ≤ d.piTotal :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    change 1 / (8 * ((d.kappaNum : ℝ) / (d.kappaDen : ℝ))) ≤
      ∑ v ∈ T, (d.piNum v : ℝ) / (d.piTotal : ℝ) at hge
    rw [← Finset.sum_div] at hge
    have h1 : (d.kappaDen : ℝ) * (d.piTotal : ℝ) ≤
        (8 * (d.kappaNum : ℝ)) * (∑ v ∈ T, (d.piNum v : ℝ)) := by
      have hrew : 1 / (8 * ((d.kappaNum : ℝ) / (d.kappaDen : ℝ))) =
          (d.kappaDen : ℝ) / (8 * (d.kappaNum : ℝ)) := by
        field_simp [ne_of_gt hkN_pos, ne_of_gt hkD_pos]
      rw [hrew, div_le_div_iff₀ (by positivity) hπ_pos] at hge; linarith
    have h2 : (8 * (d.kappaNum : ℝ)) * ((d.piTotal : ℝ) - ∑ v ∈ T, (d.piNum v : ℝ)) ≤
        (8 * (d.kappaNum : ℝ) - (d.kappaDen : ℝ)) * (d.piTotal : ℝ) := by linarith
    have h3 : ((8 * d.kappaNum * (d.piTotal - ∑ v ∈ T, d.piNum v) : ℕ) : ℝ) ≤
        (((8 * d.kappaNum - d.kappaDen) * d.piTotal : ℕ) : ℝ) := by
      push_cast [hT_le, hkD_le]; exact h2
    exact_mod_cast h3
  have hquarter_bal : ∀ T : Finset (Fin d.n), d.piTotal ≤ 4 * ∑ v ∈ T, d.piNum v →
      8 * d.kappaNum * (d.piTotal - ∑ v ∈ T, env.2.2.2.2.1.getD v.val 0) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal := by
    intro T hq
    apply hbal_to_int T
    have hqR : (d.piTotal : ℝ) ≤ 4 * ∑ v ∈ T, (d.piNum v : ℝ) := by
      have h1 : (d.piTotal : ℝ) ≤ ((4 * ∑ v ∈ T, d.piNum v : ℕ) : ℝ) := by exact_mod_cast hq
      rw [Nat.cast_mul, Nat.cast_sum] at h1; simpa using h1
    change 1 / (8 * d.kappaReal) ≤ ∑ v ∈ T, (d.piNum v : ℝ) / (d.piTotal : ℝ)
    rw [← Finset.sum_div]
    have h1 : (1 / 4 : ℝ) ≤ (∑ v ∈ T, (d.piNum v : ℝ)) / (d.piTotal : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hπ_pos]; linarith
    have h2 : 1 / (8 * d.kappaReal) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hell_sum_eq : ((∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 : ℕ) : ℝ) / (d.ellDen : ℝ) =
      ∑ v : Fin d.n, d.ellReal v := by
    rw [Finset.sum_congr rfl fun v _ => henv_sp.ellNum_eq v, Nat.cast_sum, Finset.sum_div]; rfl
  rcases hst_cases with h1 | h2 | h3
  · obtain ⟨hq_lt, hq_heavy⟩ := hst1 h1
    let q : Fin d.n := ⟨out.2.1.2.1, hq_lt⟩
    set src := fsSingleMask (d.n, q.val)
    set dist := msDijkstra (env, (0, src))
    have hd_sp := msDijkstra_spec hd hbi henv_sp 0 src
    have hG0 : dijkActiveGraph Γ d.ellNum d.ellDen 0 = Γ := by ext a b; simp [dijkActiveGraph]
    rw [hG0] at hd_sp
    have hsrc_eq : (Finset.univ.filter fun s : Fin d.n => src.getD s.val 0 = 1) = {q} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, src]
      rw [fsSingleMask_getD d.n q.val v.val hq_lt]
      constructor
      · intro h; split_ifs at h with heq
        exact Fin.ext heq
      · intro hv; rw [hv, if_pos rfl]
    have hlip : ∀ u v : Fin d.n, Γ.Adj u v →
        dist.getD v.val 0 ≤ dist.getD u.val 0 +
          env.2.2.2.2.2.1.getD u.val 0 + env.2.2.2.2.2.1.getD v.val 0 := fun u v huv => by
      rw [henv_sp.ellNum_eq u, henv_sp.ellNum_eq v]
      exact msDijkstra_full_edgeLip hd hbi henv_sp src u v huv
    have hsw := fsSweep_spec (Γ := Γ) (scale := 2) (a_sc := d.ellDen) (b_sc := 2 * d.ellDen)
      hpi_sum hkD_le hlip
    let K : Finset (Fin d.n) := truncBall Γ d.ellReal (1 / 48) {q} (1 / 4)
    let M : Finset (Fin d.n) := Finset.univ.filter fun u => (1 / 2 : ℝ) ≤ Real.sqrt (sqDist f q u)
    have hK_eq : ∀ v ∈ K, max d.ellDen (min (2 * d.ellDen) (2 * dist.getD v.val 0)) = d.ellDen := by
      intro v hv
      obtain ⟨u, hu, htr, hdtr⟩ := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_singleton] at hu; subst hu
      have hfull_le : vertexDist Γ d.ellReal q v ≤ 1 / 4 := by
        obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable (fun w => FarSetsRoundData.Valid.ellReal_nonneg w) htr
        have hmap : ∀ {x y : Fin d.n} (r : (truncGraph Γ d.ellReal (1 / 48)).Walk x y),
            ∃ r' : Γ.Walk x y, vertexPathLen d.ellReal r' = vertexPathLen d.ellReal r := by
          intro x y r; induction r with
          | nil => exact ⟨.nil, rfl⟩
          | cons hxy r' ih =>
            obtain ⟨s', hs'⟩ := ih
            exact ⟨.cons hxy.1 s', by simp only [vertexPathLen, hs']⟩
        obtain ⟨p', hp'⟩ := hmap p.1
        have hle := vertexDist_le_walkLen Γ (fun w => FarSetsRoundData.Valid.ellReal_nonneg w) p'
        linarith
      have hdv := (hd_sp.2.2 v (1 / 4) (by norm_num) (by norm_num)).mpr
        ⟨q, by rw [hsrc_eq]; exact Finset.mem_singleton_self q, hconn q v, hfull_le⟩
      have hdv2 : (2 * dist.getD v.val 0 : ℝ) ≤ (d.ellDen : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)] at hdv; linarith
      have hdvN : 2 * dist.getD v.val 0 ≤ d.ellDen := by exact_mod_cast hdv2
      omega
    have hM_eq : ∀ v ∈ M, max d.ellDen (min (2 * d.ellDen) (2 * dist.getD v.val 0)) = 2 * d.ellDen := by
      intro v hv
      have hge_half : (1 / 2 : ℝ) ≤ vertexDist Γ d.ellReal q v :=
        (Finset.mem_filter.mp hv).2.trans (sqrt_sqDist_le_vertexDist hflip (hconn q v))
      have hdv_ge : d.ellDen ≤ dist.getD v.val 0 := by
        by_contra hlt; push Not at hlt
        set tv : ℝ := (dist.getD v.val 0 : ℝ) / (2 * (d.ellDen : ℝ))
        have htv_lt : tv < 1 / 2 := by
          dsimp only [tv]; rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          have : (dist.getD v.val 0 : ℝ) < (d.ellDen : ℝ) := by exact_mod_cast hlt
          linarith
        obtain ⟨s, hs, _, hdsv⟩ := (hd_sp.2.2 v tv (by positivity) (le_of_lt htv_lt)).mp le_rfl
        rw [hsrc_eq, Finset.mem_singleton] at hs; subst hs
        linarith
      omega
    have hM_bal : 8 * d.kappaNum * (d.piTotal - ∑ v ∈ M, env.2.2.2.2.1.getD v.val 0) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal :=
      hbal_to_int M (farSet_measure_ge (d.toMeasure hd) hκ1 hcent hnorm hbound q)
    have hK_bal := hquarter_bal K hq_heavy
    obtain ⟨hsw_f1, hsw_card⟩ := hsw.2.2.2.2.2 (by have := hd.ellDen_pos; omega) K M hK_eq hM_eq hK_bal hM_bal
    have hsw_c_eq : (fsSweepRun ((d.n, 2, d.ellDen, 2 * d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
        (env.2.2.2.2.1, dist, env.2.2.2.2.2.1))).1.2 =
        (FarSetsRoundData.sepSet d.n (fsSweepRun ((d.n, 2, d.ellDen, 2 * d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
        (env.2.2.2.2.1, dist, env.2.2.2.2.2.1))).2).card := (hsw.2.2.2.2.1 hsw_f1).1
    have hrun_eq : (fsDyadRunOneFn (env, M')).2 =
        fsSweepRun ((d.n, 2, d.ellDen, 2 * d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
          (env.2.2.2.2.1, dist, env.2.2.2.2.2.1)) := by
      unfold fsDyadRunOneFn fsDyadDispFn; rw [if_pos h1]
      unfold fsDyadSt1Fn fsSweepKeepEnvFn; dsimp only
      rw [hfs_env, henv_sp.n_eq, henv_sp.ellDen_eq, henv_sp.piTotal_eq,
          henv_sp.kappaNum_eq, henv_sp.kappaDen_eq]
    obtain ⟨hfin1, hfin_le⟩ := hfin_opt (by rw [hrun_eq]; exact hsw_f1)
    obtain ⟨hfin_card, hfin_A, hfin_B⟩ := hfin_b1 hfin1
    refine ⟨hbal_from_int _ hfin_A, hbal_from_int _ hfin_B, ?_⟩
    rw [hrun_eq, hsw_c_eq] at hfin_le
    have hcard_mul : (FarSetsRoundData.sepSet d.n finSt.2.1).card * d.ellDen ≤
        4 * ∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 := by
      have h1' : (FarSetsRoundData.sepSet d.n finSt.2.1).card ≤
          (FarSetsRoundData.sepSet d.n (fsSweepRun ((d.n, 2, d.ellDen, 2 * d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
            (env.2.2.2.2.1, dist, env.2.2.2.2.2.1))).2).card := by omega
      have hsub : 2 * d.ellDen - d.ellDen = d.ellDen := by omega
      rw [hsub] at hsw_card
      calc (FarSetsRoundData.sepSet d.n finSt.2.1).card * d.ellDen
          ≤ _ * d.ellDen := Nat.mul_le_mul_right _ h1'
        _ ≤ 2 * 2 * ∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 := hsw_card
        _ = 4 * ∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 := by ring
    have hcard4 : ((FarSetsRoundData.sepSet d.n finSt.2.1).card : ℝ) ≤ 4 * ∑ v : Fin d.n, d.ellReal v := by
      rw [← hell_sum_eq, mul_div_assoc', le_div_iff₀ hden_pos]
      exact_mod_cast hcard_mul
    have h4_le : (4 : ℝ) ≤ 192 * Real.log (4 * (M' : ℝ)) := by
      have hJ3R : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ3
      linarith
    exact hcard4.trans (mul_le_mul_of_nonneg_right h4_le hL_nn)
  · obtain ⟨hA_heavy, hW_heavy, hAW_far⟩ := hst2 h2
    set AMask := out.2.2.1
    set WMask := out.2.2.2
    set A := Finset.univ.filter fun v : Fin d.n => AMask.getD v.val 0 = 1
    set W := Finset.univ.filter fun v : Fin d.n => WMask.getD v.val 0 = 1
    set dist := msDijkstra (env, (0, AMask))
    have hd_sp := msDijkstra_spec hd hbi henv_sp 0 AMask
    have hG0 : dijkActiveGraph Γ d.ellNum d.ellDen 0 = Γ := by ext a b; simp [dijkActiveGraph]
    rw [hG0] at hd_sp
    have hlip : ∀ u v : Fin d.n, Γ.Adj u v →
        dist.getD v.val 0 ≤ dist.getD u.val 0 +
          env.2.2.2.2.2.1.getD u.val 0 + env.2.2.2.2.2.1.getD v.val 0 := fun u v huv => by
      rw [henv_sp.ellNum_eq u, henv_sp.ellNum_eq v]
      exact msDijkstra_full_edgeLip hd hbi henv_sp AMask u v huv
    have hsw := fsSweep_spec (Γ := Γ) (scale := 48 * J) (a_sc := 0) (b_sc := d.ellDen)
      hpi_sum hkD_le hlip
    have hA_eq : ∀ v ∈ A, max 0 (min d.ellDen (48 * J * dist.getD v.val 0)) = 0 := by
      intro v hv
      have hdv := (hd_sp.2.2 v 0 le_rfl (by norm_num)).mpr
        ⟨v, hv, SimpleGraph.Reachable.refl v, by
          rw [vertexDist_self _ (fun w => FarSetsRoundData.Valid.ellReal_nonneg w)]⟩
      have hdv0 : dist.getD v.val 0 = 0 := by
        have : (dist.getD v.val 0 : ℝ) ≤ 0 := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d.ellDen : ℝ))).mp hdv
          linarith
        have : dist.getD v.val 0 ≤ 0 := by exact_mod_cast this
        omega
      rw [hdv0]; simp
    have hW_eq : ∀ v ∈ W, max 0 (min d.ellDen (48 * J * dist.getD v.val 0)) = d.ellDen := by
      intro v hv
      have hdv_ge : d.ellDen ≤ 48 * J * dist.getD v.val 0 := by
        by_contra hlt; push Not at hlt
        have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
        set tv : ℝ := (dist.getD v.val 0 : ℝ) / (2 * (d.ellDen : ℝ))
        have htv_lt : tv < 1 / (96 * (J : ℝ)) := by
          dsimp only [tv]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have : ((48 * J * dist.getD v.val 0 : ℕ) : ℝ) < (d.ellDen : ℝ) := by exact_mod_cast hlt
          rw [Nat.cast_mul, Nat.cast_mul] at this
          push_cast at this; linarith
        have htv_half : tv ≤ 1 / 2 := by
          refine (le_of_lt htv_lt).trans ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hJ3R : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ3
          linarith
        obtain ⟨a, ha, hreach, hdav⟩ := (hd_sp.2.2 v tv (by positivity) htv_half).mp le_rfl
        have hgt := fsFarInTrunc_to_full (fun w => FarSetsRoundData.Valid.ellReal_nonneg w) hJ3 hAW_far ha hv hreach
        linarith
      omega
    have hA_bal := hquarter_bal A hA_heavy
    have hW_bal := hquarter_bal W (le_of_lt hW_heavy)
    obtain ⟨hsw_f1, hsw_card⟩ := hsw.2.2.2.2.2 hd.ellDen_pos A W hA_eq hW_eq hA_bal hW_bal
    have hsw_c_eq : (fsSweepRun ((d.n, 48 * J, 0, d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
        (env.2.2.2.2.1, dist, env.2.2.2.2.2.1))).1.2 =
        (FarSetsRoundData.sepSet d.n (fsSweepRun ((d.n, 48 * J, 0, d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
        (env.2.2.2.2.1, dist, env.2.2.2.2.2.1))).2).card := (hsw.2.2.2.2.1 hsw_f1).1
    have hrun_eq : (fsDyadRunOneFn (env, M')).2 =
        fsSweepRun ((d.n, 48 * J, 0, d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
          (env.2.2.2.2.1, dist, env.2.2.2.2.2.1)) := by
      unfold fsDyadRunOneFn fsDyadDispFn fsDyadDisp23Fn
      rw [if_neg (by rw [h2]; decide), if_pos h2]
      unfold fsDyadSt2Fn fsSweepKeepEnvFn; dsimp only
      rw [hfs_env, henv_sp.n_eq, henv_sp.ellDen_eq, henv_sp.piTotal_eq,
          henv_sp.kappaNum_eq, henv_sp.kappaDen_eq]
    obtain ⟨hfin1, hfin_le⟩ := hfin_opt (by rw [hrun_eq]; exact hsw_f1)
    obtain ⟨hfin_card, hfin_A, hfin_B⟩ := hfin_b1 hfin1
    refine ⟨hbal_from_int _ hfin_A, hbal_from_int _ hfin_B, ?_⟩
    rw [hrun_eq, hsw_c_eq] at hfin_le
    have hcard_mul : (FarSetsRoundData.sepSet d.n finSt.2.1).card * d.ellDen ≤
        96 * J * ∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 := by
      have h1' : (FarSetsRoundData.sepSet d.n finSt.2.1).card ≤
          (FarSetsRoundData.sepSet d.n (fsSweepRun ((d.n, 48 * J, 0, d.ellDen, d.piTotal, d.kappaNum, d.kappaDen),
            (env.2.2.2.2.1, dist, env.2.2.2.2.2.1))).2).card := by omega
      simp only [Nat.sub_zero] at hsw_card
      calc (FarSetsRoundData.sepSet d.n finSt.2.1).card * d.ellDen
          ≤ _ * d.ellDen := Nat.mul_le_mul_right _ h1'
        _ ≤ 2 * (48 * J) * ∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 := hsw_card
        _ = 96 * J * ∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 := by ring
    have hcardJ : ((FarSetsRoundData.sepSet d.n finSt.2.1).card : ℝ) ≤
        (96 * (J : ℝ)) * ∑ v : Fin d.n, d.ellReal v := by
      rw [← hell_sum_eq, mul_div_assoc', le_div_iff₀ hden_pos]
      have hcast : (((FarSetsRoundData.sepSet d.n finSt.2.1).card * d.ellDen : ℕ) : ℝ) ≤
          ((96 * J * ∑ v : Fin d.n, env.2.2.2.2.2.1.getD v.val 0 : ℕ) : ℝ) := by exact_mod_cast hcard_mul
      simpa [Nat.cast_mul] using hcast
    have hfac : 96 * (J : ℝ) ≤ 192 * Real.log (4 * (M' : ℝ)) := by linarith
    exact hcardJ.trans (mul_le_mul_of_nonneg_right hfac hL_nn)
  · exact absurd h3 hne3

/-- Factored Clause 1 (arbitrary `H`-induced-minor-free, `h, |E(H)| ≤ M_cap`, `2 ≤ M_cap`,
`Nat.clog 2 M_cap + 1 ≤ T_dyad`). Reusable for BOTH genuine near-linear and almost-linear drivers! -/
theorem fsDyad_clause1_minorFree {d : FarSetsRoundData} (hd : d.Valid)
    {env : FSGraphEnv} (henv_sp : FSGraphEnvSpec d env)
    {finSt : FSDyadState} {M_cap T_dyad : ℕ}
    (hM_cap_ge4 : 4 ≤ M_cap) (hT_ge : Nat.clog 2 M_cap + 1 ≤ T_dyad)
    (hfin_b1 : finSt.1.2.2.2.1 = 1 →
      finSt.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n finSt.2.1).card ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal)
    (hfin_opt : ∀ j < T_dyad, (fsDyadRunOneFn (env, 2 * 2 ^ j)).2.1.1 = 1 →
      finSt.1.2.2.2.1 = 1 ∧ finSt.1.2.2.2.2 ≤ (fsDyadRunOneFn (env, 2 * 2 ^ j)).2.1.2)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ) (hconn : Γ.Connected)
    {k : ℕ} {f : Fin d.n → Fin k → ℝ}
    (hcent : IsCentred (d.toMeasure hd) f) (hnorm : (3 / 4 : ℝ) ≤ normSq (d.toMeasure hd) f)
    (hbound : ∀ v : Fin d.n, vecNormSq (f v) ≤ d.kappaReal)
    (hflip : ∀ u v : Fin d.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (d.ellReal u + d.ellReal v) / 2)
    {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hfree : IsInducedMinorFree H Γ)
    (hh_le : h ≤ M_cap) (he_le : H.edgeFinset.card ≤ M_cap) :
    (d.toMeasure hd).measure (FarSetsRoundData.leftSet d.n finSt.2.1) ≤ 1 - 1 / (8 * d.kappaReal) ∧
    (d.toMeasure hd).measure (FarSetsRoundData.rightSet d.n finSt.2.1) ≤ 1 - 1 / (8 * d.kappaReal) ∧
    ((FarSetsRoundData.sepSet d.n finSt.2.1).card : ℝ) ≤
      288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
        ∑ v : Fin d.n, d.ellReal v := by
  set M0 : ℕ := max h (max H.edgeFinset.card 2)
  have hM0_ge2 : 2 ≤ M0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0_le : M0 ≤ M_cap := max_le hh_le (max_le he_le (by omega))
  set c0 := Nat.clog 2 M0
  have hc0_pos : 1 ≤ c0 := Nat.clog_pos (by decide) (by omega)
  have hc0_le : c0 ≤ Nat.clog 2 M_cap := Nat.clog_mono_right 2 hM0_le
  set j := c0 - 1
  have hj_lt : j < T_dyad := by dsimp only [j]; omega
  have hM'_eq : 2 * 2 ^ j = 2 ^ c0 := by dsimp only [j]; rw [← pow_succ']; congr 1; omega
  have hM0_le_M' : M0 ≤ 2 * 2 ^ j := by rw [hM'_eq]; exact Nat.le_pow_clog (by decide) M0
  have hM'_le_2M0 : 2 * 2 ^ j ≤ 2 * M0 := by
    have hlt : 2 ^ j < M0 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    omega
  have hM'_ge2 : 2 ≤ 2 * 2 ^ j := le_trans hM0_ge2 hM0_le_M'
  have hne3 : (farSetsRun (env, 2 * 2 ^ j)).2.1.1 ≠ 3 := by
    intro h3
    have hminor := (farSets_spec hd hbi henv_sp hM'_ge2).2.2.2.2.2 h3
      (le_trans (le_max_left _ _) hM0_le_M')
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM0_le_M')
    exact hfree hminor
  obtain ⟨hbA, hbB, hcard⟩ := fsDyad_visited_bound hd henv_sp hfin_b1 hM'_ge2
    (hfin_opt j hj_lt) hbi hconn hcent hnorm hbound hflip hne3
  refine ⟨hbA, hbB, hcard.trans ?_⟩
  have hL_nn : 0 ≤ ∑ v : Fin d.n, d.ellReal v :=
    Finset.sum_nonneg fun v _ => FarSetsRoundData.Valid.ellReal_nonneg v
  have hM0_cast : (M0 : ℝ) = max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
    dsimp only [M0]; push_cast; rfl
  rw [← hM0_cast]
  have hlog_step : 192 * Real.log (4 * ((2 * 2 ^ j : ℕ) : ℝ)) ≤ 288 * Real.log (4 * (M0 : ℝ)) := by
    have hM0R2 : (2 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0_ge2
    have hleR : 4 * ((2 * 2 ^ j : ℕ) : ℝ) ≤ 2 * (4 * (M0 : ℝ)) := by
      have : ((2 * 2 ^ j : ℕ) : ℝ) ≤ 2 * (M0 : ℝ) := by exact_mod_cast hM'_le_2M0
      linarith
    have hlog1 : Real.log (4 * ((2 * 2 ^ j : ℕ) : ℝ)) ≤ Real.log 2 + Real.log (4 * (M0 : ℝ)) := by
      calc Real.log (4 * ((2 * 2 ^ j : ℕ) : ℝ))
          ≤ Real.log (2 * (4 * (M0 : ℝ))) := Real.log_le_log (by positivity) hleR
        _ = Real.log 2 + Real.log (4 * (M0 : ℝ)) := Real.log_mul (by norm_num) (by positivity)
    have hlog2_le : 2 * Real.log 2 ≤ Real.log (4 * (M0 : ℝ)) := by
      have h4le : (2 : ℝ) ^ 2 ≤ 4 * (M0 : ℝ) := by linarith
      have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 2) h4le
      rw [Real.log_pow] at this; push_cast at this; linarith
    linarith
  exact mul_le_mul_of_nonneg_right hlog_step hL_nn

/-- Factored Clause 2 (hereditary `L₁` average distortion `D ≥ 1`, `2 exp(2065 D) < M_cap / 32`).
Reusable for BOTH genuine near-linear and almost-linear drivers! -/
theorem fsDyad_clause2_L1AvgDistortion {d : FarSetsRoundData} (hd : d.Valid)
    {env : FSGraphEnv} (henv_sp : FSGraphEnvSpec d env)
    {finSt : FSDyadState} {M_cap T_dyad : ℕ}
    (hT_ge : Nat.clog 2 M_cap + 1 ≤ T_dyad)
    (hfin_b1 : finSt.1.2.2.2.1 = 1 →
      finSt.1.2.2.2.2 = (FarSetsRoundData.sepSet d.n finSt.2.1).card ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.leftSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal ∧
      8 * d.kappaNum * (∑ v ∈ FarSetsRoundData.rightSet d.n finSt.2.1, d.piNum v) ≤
        (8 * d.kappaNum - d.kappaDen) * d.piTotal)
    (hfin_opt : ∀ j < T_dyad, (fsDyadRunOneFn (env, 2 * 2 ^ j)).2.1.1 = 1 →
      finSt.1.2.2.2.1 = 1 ∧ finSt.1.2.2.2.2 ≤ (fsDyadRunOneFn (env, 2 * 2 ^ j)).2.1.2)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ) (hconn : Γ.Connected)
    {k : ℕ} {f : Fin d.n → Fin k → ℝ}
    (hcent : IsCentred (d.toMeasure hd) f) (hnorm : (3 / 4 : ℝ) ≤ normSq (d.toMeasure hd) f)
    (hbound : ∀ v : Fin d.n, vecNormSq (f v) ≤ d.kappaReal)
    (hflip : ∀ u v : Fin d.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (d.ellReal u + d.ellReal v) / 2)
    {D : ℝ} (hD : 1 ≤ D) (hL1 : HasHereditaryL1AvgDistortion Γ D)
    (hD_cap : 2 * Real.exp (2065 * D) < (M_cap : ℝ) / 32) :
    (d.toMeasure hd).measure (FarSetsRoundData.leftSet d.n finSt.2.1) ≤ 1 - 1 / (8 * d.kappaReal) ∧
    (d.toMeasure hd).measure (FarSetsRoundData.rightSet d.n finSt.2.1) ≤ 1 - 1 / (8 * d.kappaReal) ∧
    ((FarSetsRoundData.sepSet d.n finSt.2.1).card : ℝ) ≤
      596736 * D * ∑ v : Fin d.n, d.ellReal v := by
  classical
  let N₀ : ℕ := Nat.floor (2 * Real.exp (2065 * D)) + 1
  have hN₀_big : 2 * Real.exp (2065 * D) < (N₀ : ℝ) := by
    dsimp only [N₀]; push_cast; exact Nat.lt_floor_add_one _
  have hexp_ge2066 : (2066 : ℝ) ≤ Real.exp (2065 * D) := by
    have := Real.add_one_le_exp (2065 * D); linarith
  have hN₀_ge2 : 2 ≤ N₀ := by
    have : (2 : ℝ) < (N₀ : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  obtain ⟨F, instF, hconnF, hdegF, hedgeF, _, hexpF⟩ := exists_boundedDeg_expander N₀ hN₀_ge2
  letI : DecidableRel F.Adj := instF
  have hfree : IsInducedMinorFree (subdiv1Graph F) Γ :=
    subdiv1_inducedMinor_contradicts_L1AvgDistortion hD hL1 hN₀_ge2 hN₀_big hconnF hdegF hexpF
  set M0 : ℕ := max (N₀ + F.edgeFinset.card) (max (subdiv1Graph F).edgeFinset.card 2)
  have hM0_ge2 : 2 ≤ M0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0_le_32N : M0 ≤ 32 * N₀ := by
    have hE := subdiv1Graph_edgeFinset_card_le F
    dsimp only [M0]; omega
  have h32N_le : 32 * N₀ ≤ 2 * M_cap := by
    have hfl_le : (Nat.floor (2 * Real.exp (2065 * D)) : ℝ) ≤ 2 * Real.exp (2065 * D) :=
      Nat.floor_le (by positivity)
    have hcap_big : (4132 : ℝ) * 32 < (M_cap : ℝ) := by linarith
    have hN_cap : (32 * N₀ : ℝ) ≤ (M_cap : ℝ) + 32 := by
      dsimp only [N₀]; push_cast; linarith
    have h32_le : (32 * N₀ : ℝ) ≤ (2 * M_cap : ℝ) := by linarith
    exact_mod_cast h32_le
  have hM0_le_2T : M0 ≤ 2 ^ T_dyad := by
    have h1 : M_cap ≤ 2 ^ Nat.clog 2 M_cap := Nat.le_pow_clog (by decide) M_cap
    have h2 : 2 * 2 ^ Nat.clog 2 M_cap = 2 ^ (Nat.clog 2 M_cap + 1) := by rw [pow_succ]; ring
    have h3 : 2 ^ (Nat.clog 2 M_cap + 1) ≤ 2 ^ T_dyad := Nat.pow_le_pow_right (by decide) hT_ge
    omega
  set c0 := Nat.clog 2 M0
  have hc0_pos : 1 ≤ c0 := Nat.clog_pos (by decide) (by omega)
  have hc0_le : c0 ≤ T_dyad := Nat.clog_le_of_le_pow hM0_le_2T
  set j := c0 - 1
  have hj_lt : j < T_dyad := by dsimp only [j]; omega
  have hM'_eq : 2 * 2 ^ j = 2 ^ c0 := by dsimp only [j]; rw [← pow_succ']; congr 1; omega
  have hM0_le_M' : M0 ≤ 2 * 2 ^ j := by rw [hM'_eq]; exact Nat.le_pow_clog (by decide) M0
  have hM'_le_2M0 : 2 * 2 ^ j ≤ 2 * M0 := by
    have hlt : 2 ^ j < M0 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    omega
  have hM'_ge2 : 2 ≤ 2 * 2 ^ j := le_trans hM0_ge2 hM0_le_M'
  have hne3 : (farSetsRun (env, 2 * 2 ^ j)).2.1.1 ≠ 3 := by
    intro h3
    have hminor := (farSets_spec hd hbi henv_sp hM'_ge2).2.2.2.2.2 h3
      (le_trans (le_max_left _ _) hM0_le_M')
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM0_le_M')
    exact hfree hminor
  obtain ⟨hbA, hbB, hcard⟩ := fsDyad_visited_bound hd henv_sp hfin_b1 hM'_ge2
    (hfin_opt j hj_lt) hbi hconn hcent hnorm hbound hflip hne3
  refine ⟨hbA, hbB, hcard.trans ?_⟩
  have hL_nn : 0 ≤ ∑ v : Fin d.n, d.ellReal v :=
    Finset.sum_nonneg fun v _ => FarSetsRoundData.Valid.ellReal_nonneg v
  have hN₀_ub : (N₀ : ℝ) ≤ 3 * Real.exp (2065 * D) := by
    dsimp only [N₀]; push_cast
    have hfl : (Nat.floor (2 * Real.exp (2065 * D)) : ℝ) ≤ 2 * Real.exp (2065 * D) :=
      Nat.floor_le (by positivity)
    linarith
  have he7_ge : (768 : ℝ) ≤ Real.exp 7 := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h7]
    have hpow : (2.7 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
    have hnum : (768 : ℝ) ≤ (2.7 : ℝ) ^ 7 := by norm_num
    linarith
  have h4M'_le : 4 * ((2 * 2 ^ j : ℕ) : ℝ) ≤ Real.exp (2072 * D) := by
    have h1 : ((2 * 2 ^ j : ℕ) : ℝ) ≤ 64 * (N₀ : ℝ) := by
      have : 2 * 2 ^ j ≤ 64 * N₀ := by omega
      exact_mod_cast this
    calc 4 * ((2 * 2 ^ j : ℕ) : ℝ)
        ≤ 4 * (64 * (N₀ : ℝ)) := by linarith
      _ ≤ 4 * (64 * (3 * Real.exp (2065 * D))) := by linarith
      _ = 768 * Real.exp (2065 * D) := by ring
      _ ≤ Real.exp 7 * Real.exp (2065 * D) :=
          mul_le_mul_of_nonneg_right he7_ge (le_of_lt (Real.exp_pos _))
      _ = Real.exp (7 + 2065 * D) := (Real.exp_add 7 (2065 * D)).symm
      _ ≤ Real.exp (2072 * D) := Real.exp_le_exp.mpr (by linarith)
  have hlog_le : Real.log (4 * ((2 * 2 ^ j : ℕ) : ℝ)) ≤ 2072 * D := by
    calc Real.log (4 * ((2 * 2 ^ j : ℕ) : ℝ))
        ≤ Real.log (Real.exp (2072 * D)) := Real.log_le_log (by positivity) h4M'_le
      _ = 2072 * D := Real.log_exp _
  have hcoef : 192 * Real.log (4 * ((2 * 2 ^ j : ℕ) : ℝ)) ≤ 596736 * D := by linarith
  exact mul_le_mul_of_nonneg_right hcoef hL_nn

/-- Unconditional deterministic soundness of `farSetsRoundFullFn`: ALWAYS satisfies
`FarSetsRoundInput.accepts x` with ZERO random bits! -/
theorem fsFarSetsRoundFull_sound (x : FarSetsRoundInput) (xs : List ℕ) :
    FarSetsRoundInput.accepts x (farSetsRoundFullFn (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)) := by
  set d := x.1
  have hd : d.Valid := x.2
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have henv_sp : FSGraphEnvSpec d (buildFSGraphEnv (parseFarSetsRound raw)) := buildFSGraphEnv_spec d
  set env := buildFSGraphEnv (parseFarSetsRound raw)
  set ln := Nat.clog 2 d.n
  set M_cap := max 4 (ln ^ 2)
  have hM_cap_eq : fsMax 4 (ln * ln) = M_cap := by
    rw [fsMax_eq]; dsimp only [M_cap]; rw [sq]
  set T_dyad := Nat.clog 2 M_cap + 1
  have h2T_le : 2 * 2 ^ T_dyad ≤ 8 * M_cap := by
    have h1 : 1 ≤ Nat.clog 2 M_cap := Nat.clog_pos (by decide) (by dsimp only [M_cap]; omega)
    have h2 : 2 ^ (Nat.clog 2 M_cap - 1) < M_cap :=
      Nat.pow_pred_clog_lt_self (by decide) (by dsimp only [M_cap]; omega)
    have h3 : 2 ^ T_dyad = 4 * 2 ^ (Nat.clog 2 M_cap - 1) := by
      dsimp only [T_dyad]
      have : Nat.clog 2 M_cap + 1 = (Nat.clog 2 M_cap - 1) + 2 := by omega
      rw [this, pow_add]; ring
    omega
  have hinit_eq : fsDyadInitFn env =
      ((T_dyad, 2, 4 * M_cap, 0, d.n), ((List.range d.n).map (fsSepPairWord d.n), env)) := by
    unfold fsDyadInitFn; dsimp only; rw [henv_sp.n_eq, hM_cap_eq]
  have hfin_all := fsDyad_basic_run hd henv_sp h2T_le
  set finSt := Countdown.run fsDyadFlag fsDyadStep T_dyad
    ((T_dyad, 2, 4 * M_cap, 0, d.n), ((List.range d.n).map (fsSepPairWord d.n), env))
  have hout_eq : (farSetsRoundFullFn (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)).2.2.1 = finSt.2.1 := by
    change (fsDyadPostFn (Countdown.run fsDyadFlag fsDyadStep (fsDyadInitFn env).1.1 (fsDyadInitFn env))).2.2.1 = finSt.2.1
    rw [hinit_eq]; rfl
  unfold FarSetsRoundInput.accepts; dsimp only
  rw [hout_eq]
  refine ⟨hfin_all.2.1, hfin_all.2.2.1, fun {Γ} hbi hconn => ⟨hfin_all.2.2.2.1 hbi,
    fun {k} {f} hcent hnorm hbound hflip =>
      ⟨fun {h} {H} _ hfree hh he =>
        fsDyad_clause1_minorFree hd henv_sp (by dsimp only [M_cap]; omega) le_rfl
          hfin_all.2.2.2.2.2.1 hfin_all.2.2.2.2.2.2 hbi hconn hcent hnorm hbound hflip hfree hh he,
       fun {D} hD hL1 hD_cap =>
        fsDyad_clause2_L1AvgDistortion hd henv_sp le_rfl
          hfin_all.2.2.2.2.2.1 hfin_all.2.2.2.2.2.2 hbi hconn hcent hnorm hbound hflip hD hL1 hD_cap⟩⟩⟩

theorem fs_encode_len_le (x : FarSetsRoundInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      12 * (PublicInput.size x + 1) := by
  set d := x.1
  change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ 12 * (d.n + d.m + 1 + 1)
  rw [fs_code_encode_sections]
  unfold FarSetsRoundData.sections
  simp only [List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.length_append]
  rw [fs_flatMap_pair_len (fun e => (d.tail e).val) (fun e => (d.head e).val),
      fs_flatMap_pair_len d.piNum d.ellNum]
  omega

theorem fs_encode_metric_le (x : FarSetsRoundInput) :
    inputMetric (PublicInput.encode x) ≤
      12 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  set d := x.1
  have hd : d.Valid := x.2
  set M := 12 * (PublicInput.R x + PublicInput.size x + 2) ^ 2
  have hM_ge12 : 12 ≤ M := by
    have h1 : 1 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
      Nat.one_le_pow 2 _ (by omega)
    dsimp only [M]; omega
  have hfold : ∀ (L : List ℕ) (acc : ℕ), acc ≤ M → (∀ w ∈ L, w ≤ M) → L.foldr max acc ≤ M := by
    intro L; induction L with
    | nil => intro _ ha _; exact ha
    | cons a t ih =>
      intro acc ha hall
      simp only [List.foldr_cons]
      exact max_le (hall a (List.mem_cons_self ..)) (ih acc ha fun w hw => hall w (List.mem_cons_of_mem _ hw))
  have hlen_M : (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ M := by
    have h1 : (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ 12 * (PublicInput.size x + 1) :=
      fs_encode_len_le x
    have h2 : PublicInput.size x + 1 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
      le_trans (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    dsimp only [M]; omega
  have hU_le : d.U ≤ PublicInput.R x := by change d.U ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hn_le : d.n ≤ PublicInput.R x := by change d.n ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hm_le : d.m ≤ PublicInput.R x := by change d.m ≤ 2 * (2 + d.n + d.m + d.U); omega
  have hR_M : PublicInput.R x ≤ M := by
    have : PublicInput.R x ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
      le_trans (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    dsimp only [M]; omega
  have hU2_M : d.U ^ 2 ≤ M := by
    have : d.U ^ 2 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    dsimp only [M]; omega
  have hval : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) d.sections, w ≤ M := by
    intro w hw
    rw [fs_code_encode_sections] at hw
    unfold FarSetsRoundData.sections at hw
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_flatMap, List.mem_ofFn] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
    · omega
    · omega
    · omega
    · exact hn_le.trans hR_M
    · exact hm_le.trans hR_M
    · exact hU_le.trans hR_M
    · exact (hd.kappaNum_le.trans hU_le).trans hR_M
    · exact ((hd.kappa_ge_one.trans hd.kappaNum_le).trans hU_le).trans hR_M
    · exact (hd.ellDen_le.trans hU_le).trans hR_M
    · exact hm_le.trans hR_M
    · rcases hrest with ⟨_, ⟨e, rfl⟩, he⟩ | rfl | ⟨_, ⟨v, rfl⟩, hv⟩
      · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · omega
        · exact (le_of_lt (d.tail e).isLt).trans (hn_le.trans hR_M)
        · exact (le_of_lt (d.head e).isLt).trans (hn_le.trans hR_M)
      · exact hn_le.trans hR_M
      · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · omega
        · exact ((hd.piNum_le v).trans hU_le).trans hR_M
        · exact (hd.ellNum_le v).trans hU2_M
  unfold inputMetric
  exact hfold _ _ hlen_M hval

private theorem fs_solvesNearLinear_mono {α : Type} [PublicInput α]
    {accepts₁ accepts₂ : α → Output → Prop} {a : ℕ}
    (h : SolvesNearLinear α accepts₁ a) (himp : ∀ x y, accepts₁ x y → accepts₂ x y) :
    SolvesNearLinear α accepts₂ a := by
  obtain ⟨time, bits, bad, run, pSol, solBudget, hcert, hbt, hfail, hsol, hbud⟩ := h
  refine ⟨time, bits, bad, run, pSol, solBudget, hcert, hbt, hfail, fun t => ?_, hbud⟩
  exact (hsol t).elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, himp t.input _ h2⟩) Or.inr

/-- **Compiled Genuine `Õ(n + m)` Deterministic Word-RAM `FarSets` Rounding Theorem
(`tFarSetsRound`)**:
100% deterministic (zero random bits, zero failure probability, holds for every `a : ℕ`) in genuine
`O((n + m + 1) · (logScale x)^4)` Word-RAM time!
Always outputs a valid 3-way partition `(A, B, S)` with zero `Γ`-edges between `A` and `B`, AND
simultaneously achieves (with ZERO `√(log m)` factor!):
1. For EVERY finite simple graph `H : SimpleGraph (Fin h)` excluded as an induced minor with
   `h ≤ max 4 ((Nat.clog 2 n)^2)` and `|E(H)| ≤ max 4 ((Nat.clog 2 n)^2)`,
   `π(A), π(B) ≤ 1 - 1 / (8 κ)` and `|S| ≤ 288 · log(4 · max(h, |E(H)|, 2)) · ∑ ℓ`.
2. For EVERY `D ≥ 1` with `HasHereditaryL1AvgDistortion Γ D` (hence also
   `HasHereditaryLineAvgDistortion Γ D`) and `2 exp(2065 D) < max 4 ((Nat.clog 2 n)^2) / 32`,
   `π(A), π(B) ≤ 1 - 1 / (8 κ)` and `|S| ≤ 596736 · D · ∑ ℓ`. -/
theorem tFarSetsRound (a : ℕ) :
    SolvesNearLinear FarSetsRoundInput FarSetsRoundInput.accepts a :=
  solvesNearLinear_of_region farSetsRoundFullReg 0 0 1200000 4 12 2 1
    (fun x => by change 1 ≤ x.1.n + x.1.m + 1; omega)
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega)
    (fun x => by
      change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
      rw [pow_one]; omega)
    (fun x => by
      have h1 := fs_encode_len_le x
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      calc (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length
          ≤ 12 * (PublicInput.size x + 1) := h1
        _ ≤ 12 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.le_mul_of_pos_right _ hlog1)
    fs_encode_metric_le
    (fun x xs _ => fsFarSetsRoundFull_sound x xs)
    (fun _ _ => Or.inr rfl)
    fsFarSetsRoundFull_cost
    (fun x N _ => ⟨fun _ => False, by
      have h0 : tapeFraction N (fun _ => False) = 0 := by
        unfold tapeFraction
        have hempty : (Finset.univ.filter fun _ : Fin N → Bool => False) = ∅ := by ext; simp
        simp [hempty]
      rw [h0, Rat.cast_zero]
      exact div_nonneg (by norm_num) (by positivity),
      fun _ _ _ => rfl⟩)

/-- Standalone induced-minor-free projection of `tFarSetsRound`:
genuine `Õ(n + m)` deterministic Word-RAM rounding with ZERO `√(log m)` factor for EVERY excluded
induced minor `H` with `|V(H)|, |E(H)| ≤ max 4 ((Nat.clog 2 n)^2)`. -/
theorem tFarSetsRound_inducedMinorFree (a : ℕ) :
    SolvesNearLinear FarSetsRoundInput (fun x y =>
      let n := x.1.n; let part := y.2.2.1
      part.length = n ∧
      (∀ v : Fin n, part.getD v.val (0, 0) = (0, 1) ∨
        part.getD v.val (0, 0) = (1, 0) ∨ part.getD v.val (0, 0) = (0, 0)) ∧
      ∀ {Γ : SimpleGraph (Fin n)}, IsBidirectedOf x.1.toDigraph Γ → Γ.Connected →
        let π := x.1.toMeasure x.2; let ℓ := x.1.ellReal; let κ := x.1.kappaReal
        let A := FarSetsRoundData.leftSet n part
        let B := FarSetsRoundData.rightSet n part
        let S := FarSetsRoundData.sepSet n part
        (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
        ∀ {k : ℕ} {f : Fin n → Fin k → ℝ},
          IsCentred π f → (3 / 4 : ℝ) ≤ normSq π f →
          (∀ v : Fin n, vecNormSq (f v) ≤ κ) →
          (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) →
          ∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
            IsInducedMinorFree H Γ →
            h ≤ max 4 ((Nat.clog 2 n) ^ 2) →
            H.edgeFinset.card ≤ max 4 ((Nat.clog 2 n) ^ 2) →
            π.measure A ≤ 1 - 1 / (8 * κ) ∧
            π.measure B ≤ 1 - 1 / (8 * κ) ∧
            (S.card : ℝ) ≤
              288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
                ∑ v : Fin n, ℓ v) a :=
  fs_solvesNearLinear_mono (tFarSetsRound a) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun hbi hconn => ⟨(h3 hbi hconn).1, fun hcent hnorm hbound hflip =>
      (h3 hbi hconn).2 hcent hnorm hbound hflip |>.1⟩⟩

/-- Standalone hereditary `L₁` average-distortion projection of `tFarSetsRound`:
genuine `Õ(n + m)` deterministic Word-RAM rounding with ZERO `√(log m)` factor. -/
theorem tFarSetsRound_L1AvgDistortion (a : ℕ) :
    SolvesNearLinear FarSetsRoundInput (fun x y =>
      let n := x.1.n; let part := y.2.2.1
      part.length = n ∧
      (∀ v : Fin n, part.getD v.val (0, 0) = (0, 1) ∨
        part.getD v.val (0, 0) = (1, 0) ∨ part.getD v.val (0, 0) = (0, 0)) ∧
      ∀ {Γ : SimpleGraph (Fin n)}, IsBidirectedOf x.1.toDigraph Γ → Γ.Connected →
        let π := x.1.toMeasure x.2; let ℓ := x.1.ellReal; let κ := x.1.kappaReal
        let A := FarSetsRoundData.leftSet n part
        let B := FarSetsRoundData.rightSet n part
        let S := FarSetsRoundData.sepSet n part
        (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
        ∀ {k : ℕ} {f : Fin n → Fin k → ℝ},
          IsCentred π f → (3 / 4 : ℝ) ≤ normSq π f →
          (∀ v : Fin n, vecNormSq (f v) ≤ κ) →
          (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
            2 * Real.exp (2065 * D) < ((max 4 ((Nat.clog 2 n) ^ 2) : ℕ) : ℝ) / 32 →
            π.measure A ≤ 1 - 1 / (8 * κ) ∧
            π.measure B ≤ 1 - 1 / (8 * κ) ∧
            (S.card : ℝ) ≤ 596736 * D * ∑ v : Fin n, ℓ v) a :=
  fs_solvesNearLinear_mono (tFarSetsRound a) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun hbi hconn => ⟨(h3 hbi hconn).1, fun hcent hnorm hbound hflip =>
      (h3 hbi hconn).2 hcent hnorm hbound hflip |>.2⟩⟩

/-- Standalone hereditary line (`ℝ`) average-distortion projection of `tFarSetsRound`:
genuine `Õ(n + m)` deterministic Word-RAM rounding with ZERO `√(log m)` factor. -/
theorem tFarSetsRound_lineAvgDistortion (a : ℕ) :
    SolvesNearLinear FarSetsRoundInput (fun x y =>
      let n := x.1.n; let part := y.2.2.1
      part.length = n ∧
      (∀ v : Fin n, part.getD v.val (0, 0) = (0, 1) ∨
        part.getD v.val (0, 0) = (1, 0) ∨ part.getD v.val (0, 0) = (0, 0)) ∧
      ∀ {Γ : SimpleGraph (Fin n)}, IsBidirectedOf x.1.toDigraph Γ → Γ.Connected →
        let π := x.1.toMeasure x.2; let ℓ := x.1.ellReal; let κ := x.1.kappaReal
        let A := FarSetsRoundData.leftSet n part
        let B := FarSetsRoundData.rightSet n part
        let S := FarSetsRoundData.sepSet n part
        (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
        ∀ {k : ℕ} {f : Fin n → Fin k → ℝ},
          IsCentred π f → (3 / 4 : ℝ) ≤ normSq π f →
          (∀ v : Fin n, vecNormSq (f v) ≤ κ) →
          (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryLineAvgDistortion Γ D →
            2 * Real.exp (2065 * D) < ((max 4 ((Nat.clog 2 n) ^ 2) : ℕ) : ℝ) / 32 →
            π.measure A ≤ 1 - 1 / (8 * κ) ∧
            π.measure B ≤ 1 - 1 / (8 * κ) ∧
            (S.card : ℝ) ≤ 596736 * D * ∑ v : Fin n, ℓ v) a :=
  fs_solvesNearLinear_mono (tFarSetsRound_L1AvgDistortion a) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun hbi hconn => ⟨(h3 hbi hconn).1, fun {k} {f} hcent hnorm hbound hflip {D} hD hline hcap =>
      (h3 hbi hconn).2 hcent hnorm hbound hflip hD hline.toL1 hcap⟩⟩

/-! ## Section 6.5: Almost-Linear `O((n + m) · log² R · 2^{√(log n)}) = m^{1 + o(1)}` Companion

Reuses the EXACT SAME compiled `parseFarSetsRoundRegion`, `buildFSGraphEnvRegion`, `fsDyadLoopReg`,
and `fsDyadPostReg` core, sweeping dyadic `M'` up to `max 4 (2 ^ (Nat.sqrt (Nat.clog 2 n) + 1))`
instead of `max 4 ((Nat.clog 2 n)^2)`.
This lifts the excluded-minor threshold from `|V(H)|, |E(H)| ≤ log² n` all the way to
`2^{√(log n) + 1}` (beyond which oblivious sign projection already satisfies
`√(log m) ≤ log(|V(H)| + |E(H)|)`!). -/

/-- Almost-linear acceptance predicate (identical to `FarSetsRoundInput.accepts` with the
`M'` cap upgraded from `max 4 ((Nat.clog 2 n)^2)` to `max 4 (2 ^ (Nat.sqrt (Nat.clog 2 n) + 1))`). -/
def FarSetsRoundInput.acceptsAlmostLinear (x : FarSetsRoundInput) (y : Output) : Prop :=
  let d := x.1
  let n := d.n
  let part := y.2.2.1
  let M_cap := max 4 (2 ^ (Nat.sqrt (Nat.clog 2 n) + 1))
  part.length = n ∧
  (∀ v : Fin n, part.getD v.val (0, 0) = (0, 1) ∨
    part.getD v.val (0, 0) = (1, 0) ∨ part.getD v.val (0, 0) = (0, 0)) ∧
  ∀ {Γ : SimpleGraph (Fin n)}, IsBidirectedOf d.toDigraph Γ → Γ.Connected →
    let π := d.toMeasure x.2
    let ℓ := d.ellReal
    let κ := d.kappaReal
    let A := FarSetsRoundData.leftSet n part
    let B := FarSetsRoundData.rightSet n part
    let S := FarSetsRoundData.sepSet n part
    (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
    ∀ {k : ℕ} {f : Fin n → Fin k → ℝ},
      IsCentred π f → (3 / 4 : ℝ) ≤ normSq π f →
      (∀ v : Fin n, vecNormSq (f v) ≤ κ) →
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) →
      (∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
        IsInducedMinorFree H Γ → h ≤ M_cap → H.edgeFinset.card ≤ M_cap →
          π.measure A ≤ 1 - 1 / (8 * κ) ∧
          π.measure B ≤ 1 - 1 / (8 * κ) ∧
          (S.card : ℝ) ≤
            288 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              ∑ v : Fin n, ℓ v) ∧
      (∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
        2 * Real.exp (2065 * D) < (M_cap : ℝ) / 32 →
          π.measure A ≤ 1 - 1 / (8 * κ) ∧
          π.measure B ≤ 1 - 1 / (8 * κ) ∧
          (S.card : ℝ) ≤ 596736 * D * ∑ v : Fin n, ℓ v)

/-! ### Tiny compiled `O(x)` integer square-root region (`fsSqrtRegion`) -/

private abbrev FSSqrtState := ℕ × ℕ × ℕ
private def fsSqrtRem (s : FSSqrtState) : ℕ := s.1
private def fsSqrtFlag (_s : FSSqrtState) : ℕ := 0

private def fsSqrtPred (s : FSSqrtState) : Prop := (s.2.1 + 1) * (s.2.1 + 1) ≤ s.2.2
private instance : DecidablePred fsSqrtPred := fun s => by unfold fsSqrtPred; infer_instance
private noncomputable def fsSqrtProbe : CheckedProbe fsSqrtPred :=
  compile_checked_probe(fsSqrtPred)

private def fsSqrtStep (s : FSSqrtState) : FSSqrtState :=
  if (s.2.1 + 1) * (s.2.1 + 1) ≤ s.2.2 then (s.1 - 1, s.2.1 + 1, s.2.2)
  else (s.1 - 1, s.2.1, s.2.2)

private noncomputable def fsSqrtStepReg : VerifiedRegion fsSqrtStep :=
  (VerifiedRegion.branch fsSqrtPred fsSqrtProbe
    (verified_moving_action (fun s : FSSqrtState => ((s.1 - 1, s.2.1 + 1, s.2.2) : FSSqrtState)))
    (verified_moving_action (fun s : FSSqrtState => ((s.1 - 1, s.2.1, s.2.2) : FSSqrtState)))).congr
    (fun _ => rfl)

private noncomputable def fsSqrtLoopProbe : CheckedProbe (Countdown.more fsSqrtRem fsSqrtFlag) :=
  compile_checked_probe(Countdown.more fsSqrtRem fsSqrtFlag)

private def fsSqrtBound : IterationBound (Kernel.call fsSqrtStep fsSqrtStepReg.plan.cost) where
  cap := Envelope.linear 1
  inv m t s := SizeOK (m + t) s.1 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    exact ⟨h1.widen (by omega), h21, h22⟩
  step := by
    intro m t s y j ⟨h1, h21, h22⟩ hrun
    obtain ⟨rfl, _⟩ := hrun
    have hv1 := SizeOK.nat_iff.mp h1
    have hv22 := SizeOK.nat_iff.mp h22
    unfold fsSqrtStep
    split_ifs with hc
    · dsimp only
      have hle : s.2.1 + 1 ≤ (s.2.1 + 1) * (s.2.1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), h22⟩
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), h21, h22⟩
  fits := by
    intro m t s _ ⟨h1, h21, h22⟩
    change SizeOK (m + 1 * t) s
    exact SizeOK.pair_iff.mpr ⟨h1.widen (by omega),
      SizeOK.pair_iff.mpr ⟨h21.widen (by omega), h22.widen (by omega)⟩⟩

private instance : Growth fsSqrtRem := by unfold fsSqrtRem; infer_instance

private noncomputable def fsSqrtLoopReg :
    VerifiedRegion (Countdown.output fsSqrtRem fsSqrtFlag fsSqrtStep) :=
  VerifiedRegion.countdown fsSqrtRem fsSqrtFlag fsSqrtStep fsSqrtStepReg fsSqrtLoopProbe
    (fun s _ => by unfold fsSqrtRem fsSqrtStep; split_ifs <;> rfl) fsSqrtBound

private theorem fsSqrtLoop_spec (x : ℕ) :
    (Countdown.output fsSqrtRem fsSqrtFlag fsSqrtStep (x, 0, x)).2.1 = Nat.sqrt x := by
  have haux : ∀ k j : ℕ,
      Countdown.run fsSqrtFlag fsSqrtStep k (k, min j (Nat.sqrt x), x) =
        (0, min (j + k) (Nat.sqrt x), x) := by
    intro k
    induction k with
    | zero => intro j; simp [Countdown.run]
    | succ k ih =>
      intro j
      simp only [Countdown.run, fsSqrtFlag, ↓reduceIte, fsSqrtStep]
      by_cases hj : j < Nat.sqrt x
      · have hmin : min j (Nat.sqrt x) = j := min_eq_left (le_of_lt hj)
        have hsq : (j + 1) * (j + 1) ≤ x :=
          (Nat.mul_le_mul (by omega) (by omega)).trans (Nat.sqrt_le x)
        rw [hmin, if_pos hsq]
        have hmin2 : j + 1 = min (j + 1) (Nat.sqrt x) := (min_eq_left (by omega)).symm
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, hmin2, ih (j + 1)]
        congr 2; omega
      · have hmin : min j (Nat.sqrt x) = Nat.sqrt x := min_eq_right (by omega)
        have hgt : ¬ (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ x := by
          have := Nat.lt_succ_sqrt x; rw [Nat.succ_eq_add_one] at this; omega
        rw [hmin, if_neg hgt]
        have hmin2 : Nat.sqrt x = min (j + 1) (Nat.sqrt x) := (min_eq_right (by omega)).symm
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, hmin2, ih (j + 1)]
        congr 2; omega
  have h0 := haux x 0
  simp only [Nat.zero_min, Nat.zero_add, min_eq_right (Nat.sqrt_le_self x)] at h0
  change (Countdown.run fsSqrtFlag fsSqrtStep x (x, 0, x)).2.1 = Nat.sqrt x
  rw [h0]

private noncomputable def fsSqrtRegion : VerifiedRegion Nat.sqrt :=
  ((verified_moving_action (fun x : ℕ => ((x, 0, x) : FSSqrtState)))
    |>.thenDo fsSqrtLoopReg
    |>.thenDo (verified_moving_action (fun s : FSSqrtState => s.2.1))).congr fsSqrtLoop_spec

private theorem fsSqrtRegion_cost (x : ℕ) : fsSqrtRegion.plan.cost x ≤ 4 * x + 5 := by
  have hstep : ∀ s : FSSqrtState, fsSqrtStepReg.plan.cost s = 2 := by
    intro s; dsimp only [fsSqrtStepReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.action_cost]
    split_ifs <;> rfl
  have hchg : ∀ k s, Countdown.charge fsSqrtFlag fsSqrtStep fsSqrtStepReg.plan.cost k s ≤ 4 * k + 1 := by
    intro k; induction k with
    | zero => intro _; simp [Countdown.charge]
    | succ k ih =>
      intro s; simp only [Countdown.charge, fsSqrtFlag, ↓reduceIte]
      have hs := hstep s; have hih := ih (fsSqrtStep s); omega
  dsimp only [fsSqrtRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change (1 + Countdown.charge fsSqrtFlag fsSqrtStep fsSqrtStepReg.plan.cost x (x, 0, x)) + 1 ≤ _
  have := hchg x (x, 0, x); omega

/-! ### Tiny compiled `O(k)` capped power-of-2 region (`fsPow2CapRegion`) -/

private abbrev FSPow2State := ℕ × ℕ × ℕ
private def fsPow2Rem (s : FSPow2State) : ℕ := s.1
private def fsPow2Flag (_s : FSPow2State) : ℕ := 0

private def fsPow2Step (s : FSPow2State) : FSPow2State :=
  (s.1 - 1, fsMin (2 * s.2.1) s.2.2, s.2.2)

private noncomputable def fsPow2StepReg : VerifiedRegion fsPow2Step :=
  verified_moving_action (fun s : FSPow2State => ((s.1 - 1, fsMin (2 * s.2.1) s.2.2, s.2.2) : FSPow2State))

private noncomputable def fsPow2Probe : CheckedProbe (Countdown.more fsPow2Rem fsPow2Flag) :=
  compile_checked_probe(Countdown.more fsPow2Rem fsPow2Flag)

private def fsPow2Bound : IterationBound (Kernel.call fsPow2Step fsPow2StepReg.plan.cost) where
  cap := Envelope.linear 1
  inv m t s := SizeOK (m + t) s.1 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    exact ⟨h1.widen (by omega), h21, h22⟩
  step := by
    intro m t s y j ⟨h1, _, h22⟩ hrun
    obtain ⟨rfl, _⟩ := hrun
    have hv1 := SizeOK.nat_iff.mp h1
    have hv22 := SizeOK.nat_iff.mp h22
    unfold fsPow2Step; dsimp only
    exact ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by rw [fsMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hv22), h22⟩
  fits := by
    intro m t s _ ⟨h1, h21, h22⟩
    change SizeOK (m + 1 * t) s
    exact SizeOK.pair_iff.mpr ⟨h1.widen (by omega),
      SizeOK.pair_iff.mpr ⟨h21.widen (by omega), h22.widen (by omega)⟩⟩

private instance : Growth fsPow2Rem := by unfold fsPow2Rem; infer_instance

private noncomputable def fsPow2LoopReg :
    VerifiedRegion (Countdown.output fsPow2Rem fsPow2Flag fsPow2Step) :=
  VerifiedRegion.countdown fsPow2Rem fsPow2Flag fsPow2Step fsPow2StepReg fsPow2Probe
    (fun _ _ => rfl) fsPow2Bound

private def fsPow2CapFn (p : ℕ × ℕ) : ℕ :=
  (Countdown.output fsPow2Rem fsPow2Flag fsPow2Step (p.1, 1, p.2)).2.1

private noncomputable def fsPow2CapRegion : VerifiedRegion fsPow2CapFn :=
  ((verified_moving_action (fun p : ℕ × ℕ => ((p.1, 1, p.2) : FSPow2State)))
    |>.thenDo fsPow2LoopReg
    |>.thenDo (verified_moving_action (fun s : FSPow2State => s.2.1))).congr (fun _ => rfl)

private theorem fsPow2Cap_eq {k cap : ℕ} (hcap : 2 ^ k ≤ cap) :
    fsPow2CapFn (k, cap) = 2 ^ k := by
  have haux : ∀ m j : ℕ, 2 ^ (j + m) ≤ cap →
      Countdown.run fsPow2Flag fsPow2Step m (m, 2 ^ j, cap) = (0, 2 ^ (j + m), cap) := by
    intro m
    induction m with
    | zero => intro j _; simp [Countdown.run]
    | succ m ih =>
      intro j hle
      simp only [Countdown.run, fsPow2Flag, ↓reduceIte, fsPow2Step]
      have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      have hle1 : 2 ^ (j + 1) ≤ cap :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans hle
      rw [fsMin_eq, hpow, min_eq_left hle1]
      have hsub : m + 1 - 1 = m := by omega
      have hle' : 2 ^ (j + 1 + m) ≤ cap := by
        have : j + 1 + m = j + (m + 1) := by omega
        rw [this]; exact hle
      rw [hsub, ih (j + 1) hle']
      have hidx : j + 1 + m = j + (m + 1) := by omega
      rw [hidx]
  have h0 := haux k 0 (by simpa using hcap)
  simp only [pow_zero, Nat.zero_add] at h0
  change (Countdown.run fsPow2Flag fsPow2Step k (k, 1, cap)).2.1 = 2 ^ k
  rw [h0]

private theorem fsPow2CapRegion_cost (p : ℕ × ℕ) :
    fsPow2CapRegion.plan.cost p ≤ 3 * p.1 + 5 := by
  have hchg : ∀ k s, Countdown.charge fsPow2Flag fsPow2Step fsPow2StepReg.plan.cost k s ≤ 3 * k + 1 := by
    intro k; induction k with
    | zero => intro _; simp [Countdown.charge]
    | succ k ih =>
      intro s; simp only [Countdown.charge, fsPow2Flag, ↓reduceIte]
      have hs : fsPow2StepReg.plan.cost s = 1 := by
        dsimp only [fsPow2StepReg]; rw [VerifiedRegion.action_cost]
      have hih := ih (fsPow2Step s); omega
  dsimp only [fsPow2CapRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change (1 + Countdown.charge fsPow2Flag fsPow2Step fsPow2StepReg.plan.cost p.1 (p.1, 1, p.2)) + 1 ≤ _
  have := hchg p.1 (p.1, 1, p.2); omega

/-! ### Almost-linear init, compiled region, cost, soundness, and Word-RAM `TDAlgorithm` -/

private def fsDyadALInitFn (env : FSGraphEnv) : FSDyadState :=
  let n := env.1.1
  let sq := Nat.sqrt (Nat.clog 2 n)
  let T_al := fsMax 3 (sq + 2)
  let M_lim := fsPow2CapFn (T_al + 1, 16 * n + 16)
  let initPart := (List.range n).map (fsSepPairWord n)
  ((T_al, 2, M_lim, 0, n), (initPart, env))

private noncomputable def fsDyadALInitReg : VerifiedRegion fsDyadALInitFn :=
  ((verified_moving_action (fun env : FSGraphEnv => (env.1.1, env)))
    |>.thenDo (ceilLogRegion.first FSGraphEnv)
    |>.thenDo (fsSqrtRegion.first FSGraphEnv)
    |>.thenDo (verified_moving_action (fun z : ℕ × FSGraphEnv =>
      let T_al := fsMax 3 (z.1 + 2)
      ((T_al + 1, 16 * z.2.1.1 + 16), (T_al, z.2))))
    |>.thenDo (fsPow2CapRegion.first (ℕ × FSGraphEnv))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × FSGraphEnv) =>
      (z.2.2.1.1, (z.1, z.2.1, z.2.2))))
    |>.thenDo (fsSepPairFillReg.first (ℕ × ℕ × FSGraphEnv))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ × FSGraphEnv) =>
      let n := z.1.1; let initPart := z.1.2
      let M_lim := z.2.1; let T_al := z.2.2.1; let env := z.2.2.2
      (((T_al, 2, M_lim, 0, n), (initPart, env)) : FSDyadState)))).congr (fun _ => rfl)

/-- Top-level almost-linear `O((n + m) · log² R · 2^{√(log n)})` deterministic `FarSets` +
threshold-sweep rounding algorithm (reusing `fsDyadLoopReg` & `fsDyadPostReg` verbatim!). -/
def farSetsRoundAlmostLinearFn (p : List ℕ × List ℕ) : Output :=
  let env := buildFSGraphEnv (parseFarSetsRound p.1)
  fsDyadPostFn (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fsDyadALInitFn env))

noncomputable def farSetsRoundAlmostLinearReg : VerifiedRegion farSetsRoundAlmostLinearFn :=
  ((verified_moving_action (fun p : List ℕ × List ℕ => p.1))
    |>.thenDo parseFarSetsRoundRegion
    |>.thenDo buildFSGraphEnvRegion
    |>.thenDo fsDyadALInitReg
    |>.thenDo fsDyadLoopReg
    |>.thenDo fsDyadPostReg).congr (fun _ => rfl)

private theorem fsAL_pow_props (n : ℕ) :
    let sq := Nat.sqrt (Nat.clog 2 n)
    let T_al := fsMax 3 (sq + 2)
    let M_cap := max 4 (2 ^ (sq + 1))
    3 ≤ T_al ∧ T_al = max 3 (sq + 2) ∧
    M_cap = 2 ^ (T_al - 1) ∧
    2 ^ (T_al + 1) = 4 * M_cap ∧
    2 ^ (T_al + 1) ≤ 16 * n + 16 ∧
    2 * 2 ^ T_al = 4 * M_cap ∧
    4 * M_cap ≤ 4 * 2 ^ (sq + 2) := by
  dsimp only
  set sq := Nat.sqrt (Nat.clog 2 n)
  set T_al := fsMax 3 (sq + 2)
  set M_cap := max 4 (2 ^ (sq + 1))
  have hTeq : T_al = max 3 (sq + 2) := fsMax_eq 3 (sq + 2)
  have hT3 : 3 ≤ T_al := by rw [hTeq]; exact le_max_left _ _
  have hMcap_eq : M_cap = 2 ^ (T_al - 1) := by
    rw [hTeq]
    by_cases hsq : sq ≤ 1
    · have hm : max 3 (sq + 2) = 3 := max_eq_left (by omega)
      rw [hm]
      have h2le : 2 ^ (sq + 1) ≤ 4 :=
        (Nat.pow_le_pow_right (by decide) (by omega : sq + 1 ≤ 2)).trans (by decide)
      dsimp only [M_cap]; rw [max_eq_left h2le]; decide
    · have hm : max 3 (sq + 2) = sq + 2 := max_eq_right (by omega)
      rw [hm]
      have h4le : 4 ≤ 2 ^ (sq + 1) :=
        (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
      dsimp only [M_cap]; rw [max_eq_right h4le]; rfl
  have h2Tp1 : 2 ^ (T_al + 1) = 4 * M_cap := by
    rw [hMcap_eq]
    have : T_al + 1 = (T_al - 1) + 2 := by omega
    rw [this, pow_add]; ring
  have h2T : 2 * 2 ^ T_al = 4 * M_cap := by
    rw [← h2Tp1, pow_succ]; ring
  have hcap_bound : 2 ^ (T_al + 1) ≤ 16 * n + 16 := by
    rw [hTeq]
    by_cases hsq : sq ≤ 1
    · have hm : max 3 (sq + 2) = 3 := max_eq_left (by omega)
      rw [hm]; norm_num
    · have hm : max 3 (sq + 2) = sq + 2 := max_eq_right (by omega)
      rw [hm]
      have hln_ge4 : 4 ≤ Nat.clog 2 n := by
        have h1 : 2 ≤ sq := by omega
        have h2 : sq * sq ≤ Nat.clog 2 n := Nat.sqrt_le (Nat.clog 2 n)
        nlinarith
      have hn_ge2 : 2 ≤ n := by
        by_contra hlt; push Not at hlt
        have : Nat.clog 2 n ≤ 0 := Nat.clog_le_of_le_pow (by omega)
        omega
      have hcl_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
      have hpred : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      have h2cl : 2 ^ Nat.clog 2 n ≤ 2 * n := by
        have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
        rw [this, pow_succ]; omega
      have hsq_le : sq ≤ Nat.clog 2 n := Nat.sqrt_le_self _
      have h2sq : 2 ^ sq ≤ 2 ^ Nat.clog 2 n := Nat.pow_le_pow_right (by decide) hsq_le
      have hsplit : 2 ^ (sq + 2 + 1) = 8 * 2 ^ sq := by rw [pow_add]; ring
      omega
  have h4M_le : 4 * M_cap ≤ 4 * 2 ^ (sq + 2) := by
    dsimp only [M_cap]
    have h4le : 4 ≤ 2 ^ (sq + 2) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2le : 2 ^ (sq + 1) ≤ 2 ^ (sq + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have : max 4 (2 ^ (sq + 1)) ≤ 2 ^ (sq + 2) := max_le h4le h2le
    omega
  exact ⟨hT3, hTeq, hMcap_eq, h2Tp1, hcap_bound, h2T, h4M_le⟩

theorem farSetsRoundAlmostLinear_cost (x : FarSetsRoundInput) (xs : List ℕ) :
    farSetsRoundAlmostLinearReg.plan.cost
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      100000 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ 2 *
        2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2) := by
  set d := x.1
  have hd : d.Valid := x.2
  set n := d.n; set m := d.m
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hparse := parseFarSetsRound_eq d
  have henv_sp : FSGraphEnvSpec d (buildFSGraphEnv (parseFarSetsRound raw)) := buildFSGraphEnv_spec d
  set env := buildFSGraphEnv (parseFarSetsRound raw)
  have hS_eq : PublicInput.size x = n + m + 1 := rfl
  have hR_eq : PublicInput.R x = 2 * (2 + n + m + d.U) := rfl
  set L := logScale x
  have hL_ge2 : 2 ≤ L := by
    unfold L logScale
    have hR4 : 4 ≤ PublicInput.R x := by rw [hR_eq]; omega
    have : 1 ≤ Nat.clog 2 (PublicInput.R x) := Nat.clog_pos (by decide) (by omega)
    omega
  have hL1 : 1 ≤ L := by omega
  have hL_sq : L ≤ L ^ 2 := by nlinarith
  have hL2_pos : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL1
  have hnm2_le_R : n + m + 2 ≤ PublicInput.R x := by rw [hR_eq]; omega
  have hcl_nm2 : Nat.clog 2 (n + m + 2) ≤ L := by
    unfold L logScale; exact le_trans (Nat.clog_mono_right 2 hnm2_le_R) (Nat.le_add_right _ _)
  have hcl_n : Nat.clog 2 n ≤ L := le_trans (Nat.clog_mono_right 2 (by omega)) hcl_nm2
  have h2eD_le_R : 2 * d.ellDen ≤ PublicInput.R x := by
    have := hd.ellDen_le; rw [hR_eq]; omega
  have hlog_2eD : (2 * d.ellDen).log2 ≤ L :=
    (fsLog2_le_clog (2 * d.ellDen)).trans
      (le_trans (Nat.clog_mono_right 2 h2eD_le_R) (by unfold L logScale; omega))
  let sq := Nat.sqrt (Nat.clog 2 n)
  let T_al := fsMax 3 (sq + 2)
  let M_cap := max 4 (2 ^ (sq + 1))
  obtain ⟨hT3, hTeq, hMcap_eq, h2Tp1, hcap_bound, h2T, h4M_le⟩ := fsAL_pow_props n
  change 3 ≤ T_al at hT3
  change T_al = max 3 (sq + 2) at hTeq
  change M_cap = 2 ^ (T_al - 1) at hMcap_eq
  change 2 ^ (T_al + 1) = 4 * M_cap at h2Tp1
  change 2 ^ (T_al + 1) ≤ 16 * n + 16 at hcap_bound
  change 2 * 2 ^ T_al = 4 * M_cap at h2T
  change 4 * M_cap ≤ 4 * 2 ^ (sq + 2) at h4M_le
  have hsq_le_L : sq ≤ L := (Nat.sqrt_le_self _).trans hcl_n
  have hT_le_4L : T_al + 3 ≤ 4 * L := by rw [hTeq]; omega
  have hMlim_eq : fsPow2CapFn (T_al + 1, 16 * n + 16) = 4 * M_cap := by
    rw [fsPow2Cap_eq hcap_bound, h2Tp1]
  have hone_bd : ∀ M' : ℕ, 1 ≤ M' → M' ≤ 4 * M_cap →
      fsDyadRunOneReg.plan.cost (env, M') + 5 ≤
        15000 * M' * (n + m + 1) * L ^ 2 := by
    intro M' hM'1 hM'le
    have hJ_le : Nat.clog 2 (4 * M') ≤ 4 * L := by
      have h4M : 4 * M' ≤ 2 ^ (4 * L) := by
        have h1 : 4 * M' ≤ 2 ^ (T_al + 3) := by
          have : 2 ^ (T_al + 3) = 4 * 2 ^ (T_al + 1) := by rw [pow_add]; ring
          omega
        exact h1.trans (Nat.pow_le_pow_right (by decide) hT_le_4L)
      exact Nat.clog_le_of_le_pow h4M
    exact fsDyadRunOne_cost_bound hd henv_sp hL_ge2 hM'1 hcl_nm2 hlog_2eD hJ_le
  have hdyad_geom : ∀ (k : ℕ) (s : FSDyadState),
      s.2.2 = env → 1 ≤ s.1.2.1 → s.1.2.2.1 = 4 * M_cap →
      s.1.2.1 * 2 ^ k ≤ 8 * M_cap →
      Countdown.charge fsDyadFlag fsDyadStep fsDyadStepReg.plan.cost k s ≤
        15000 * (s.1.2.1 * (2 ^ k - 1)) * (n + m + 1) * L ^ 2 + 1 := by
    intro k
    induction k with
    | zero => intro s _ _ _ _; simp [Countdown.charge]
    | succ k ih =>
      intro s hs_env hM1 hMlim hpow_le
      simp only [Countdown.charge, fsDyadFlag, ↓reduceIte]
      have hM_le_lim : s.1.2.1 ≤ 4 * M_cap := by
        have : 2 ≤ 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          rw [pow_succ]; omega
        have : s.1.2.1 * 2 ≤ s.1.2.1 * 2 ^ (k + 1) := Nat.mul_le_mul_left _ this
        omega
      have hstep_c : fsDyadStepReg.plan.cost s + 2 ≤ 15000 * s.1.2.1 * (n + m + 1) * L ^ 2 := by
        rw [fsDyadStepReg_cost, hs_env]; exact hone_bd s.1.2.1 hM1 hM_le_lim
      have hnext_props : (fsDyadStep s).2.2 = env ∧ (fsDyadStep s).1.2.2.1 = 4 * M_cap ∧
          (fsDyadStep s).1.2.1 = min (2 * s.1.2.1) (4 * M_cap) := by
        unfold fsDyadStep; dsimp only
        set r := fsDyadRunOneFn (s.2.2, s.1.2.1)
        have hp : r.1 = env := (fsDyadRunOne_props (s.2.2, s.1.2.1)).1.trans hs_env
        rw [hMlim, fsMin_eq]
        by_cases hc : r.2.1.1 = 1 ∧ (s.1.2.2.2.1 = 0 ∨ r.2.1.2 < s.1.2.2.2.2)
        · rw [if_pos hc]; exact ⟨hp, rfl, rfl⟩
        · rw [if_neg hc]; exact ⟨hp, rfl, rfl⟩
      have hM'_next_pos : 1 ≤ (fsDyadStep s).1.2.1 := by
        rw [hnext_props.2.2]; dsimp only [M_cap]; omega
      have hM'_le_2M : (fsDyadStep s).1.2.1 ≤ 2 * s.1.2.1 := by
        rw [hnext_props.2.2]; exact min_le_left _ _
      have hM'_pow : (fsDyadStep s).1.2.1 * 2 ^ k ≤ 8 * M_cap :=
        (Nat.mul_le_mul_right _ hM'_le_2M).trans
          (by rw [show 2 * s.1.2.1 * 2 ^ k = s.1.2.1 * 2 ^ (k + 1) by rw [pow_succ]; ring]; exact hpow_le)
      have hih := ih (fsDyadStep s) hnext_props.1 hM'_next_pos hnext_props.2.1 hM'_pow
      have hgeom : s.1.2.1 + (fsDyadStep s).1.2.1 * (2 ^ k - 1) ≤ s.1.2.1 * (2 ^ (k + 1) - 1) := by
        have h1 : (fsDyadStep s).1.2.1 * (2 ^ k - 1) ≤ (2 * s.1.2.1) * (2 ^ k - 1) :=
          Nat.mul_le_mul_right _ hM'_le_2M
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have h2 : s.1.2.1 + 2 * s.1.2.1 * (2 ^ k - 1) = s.1.2.1 * (2 ^ (k + 1) - 1) := by
          zify [h2k, (show 1 ≤ 2 ^ (k + 1) from Nat.one_le_pow _ 2 (by decide))]
          rw [pow_succ]; ring
        omega
      have hmul := Nat.mul_le_mul_right ((n + m + 1) * L ^ 2) (Nat.mul_le_mul_left 15000 hgeom)
      have hdist : 15000 * (s.1.2.1 + (fsDyadStep s).1.2.1 * (2 ^ k - 1)) * ((n + m + 1) * L ^ 2) =
          15000 * s.1.2.1 * (n + m + 1) * L ^ 2 +
          15000 * ((fsDyadStep s).1.2.1 * (2 ^ k - 1)) * (n + m + 1) * L ^ 2 := by ring
      have hdist2 : 15000 * (s.1.2.1 * (2 ^ (k + 1) - 1)) * ((n + m + 1) * L ^ 2) =
          15000 * (s.1.2.1 * (2 ^ (k + 1) - 1)) * (n + m + 1) * L ^ 2 := by ring
      omega
  have hfull_eq : farSetsRoundAlmostLinearReg.plan.cost (raw, xs) =
      1 + parseFarSetsRoundRegion.plan.cost raw +
      buildFSGraphEnvRegion.plan.cost (parseFarSetsRound raw) +
      fsDyadALInitReg.plan.cost env +
      fsDyadLoopReg.plan.cost (fsDyadALInitFn env) +
      fsDyadPostReg.plan.cost (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fsDyadALInitFn env)) := by
    dsimp only [farSetsRoundAlmostLinearReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
    rfl
  rw [show Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x) = raw from rfl, hfull_eq]
  have hpc : parseFarSetsRoundRegion.plan.cost raw ≤ 6 * n + 6 * m + 25 := by
    have h0 := parseFarSetsRoundRegion_cost raw
    have hhdr : raw.getD 3 0 = n ∧ raw.getD 4 0 = m := by
      have h1 := congrArg (fun f : FSFlatIn => (f.1.1, f.1.2.1)) hparse
      simpa [parseFarSetsRound, Prod.mk.injEq] using h1
    rw [hhdr.1, hhdr.2] at h0; exact h0
  have hbc : buildFSGraphEnvRegion.plan.cost (parseFarSetsRound raw) ≤ 29 * n + 19 * m + 55 := by
    have h0 := buildFSGraphEnvRegion_cost (parseFarSetsRound raw)
    have h1 : (parseFarSetsRound raw).1.1 = n ∧ (parseFarSetsRound raw).1.2.1 = m := by
      rw [hparse]; exact ⟨rfl, rfl⟩
    rw [h1.1, h1.2] at h0; exact h0
  have hic : fsDyadALInitReg.plan.cost env ≤ 3 * n + 20 * L + 40 := by
    dsimp only [fsDyadALInitReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    have hcl1 : ceilLogRegion.plan.cost n = 2 * n.log2 + 6 := rfl
    have hlg1 : n.log2 ≤ L := (fsLog2_le_clog n).trans hcl_n
    have hsqc := fsSqrtRegion_cost (Nat.clog 2 n)
    have hpwc := fsPow2CapRegion_cost (T_al + 1, 16 * n + 16)
    change ((((((1 + ceilLogRegion.plan.cost env.1.1) +
      fsSqrtRegion.plan.cost (Nat.clog 2 env.1.1)) + 1) +
      fsPow2CapRegion.plan.cost (fsMax 3 (Nat.sqrt (Nat.clog 2 env.1.1) + 2) + 1, 16 * env.1.1 + 16)) + 1) +
      fsSepPairWork env.1.1) + 1 ≤ _
    rw [henv_sp.n_eq]
    change ((((((1 + ceilLogRegion.plan.cost n) +
      fsSqrtRegion.plan.cost (Nat.clog 2 n)) + 1) +
      fsPow2CapRegion.plan.cost (T_al + 1, 16 * n + 16)) + 1) + (3 * n + 4)) + 1 ≤ _
    rw [hcl1]; omega
  have hpost : fsDyadPostReg.plan.cost
      (Countdown.output fsDyadRem fsDyadFlag fsDyadStep (fsDyadALInitFn env)) = 6 := by
    dsimp only [fsDyadPostReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    change (1 + fsSepPairWork 0) + 1 = 6; rfl
  set P := 2 ^ (sq + 2)
  have hP4 : 4 ≤ P :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hloop : fsDyadLoopReg.plan.cost (fsDyadALInitFn env) ≤
      60000 * (n + m + 1) * L ^ 2 * P + 1 := by
    have hloop_eq : fsDyadLoopReg.plan.cost (fsDyadALInitFn env) =
        Countdown.charge fsDyadFlag fsDyadStep fsDyadStepReg.plan.cost
          (fsDyadALInitFn env).1.1 (fsDyadALInitFn env) := rfl
    rw [hloop_eq]
    have hrem_init : (fsDyadALInitFn env).1.1 = T_al := by
      unfold fsDyadALInitFn; dsimp only; rw [henv_sp.n_eq]
    rw [hrem_init]
    have hinit_p : (fsDyadALInitFn env).2.2 = env ∧ 1 ≤ (fsDyadALInitFn env).1.2.1 ∧
        (fsDyadALInitFn env).1.2.2.1 = 4 * M_cap := by
      unfold fsDyadALInitFn; dsimp only; rw [henv_sp.n_eq, hMlim_eq]; exact ⟨rfl, by omega, rfl⟩
    have hpow_init : (fsDyadALInitFn env).1.2.1 * 2 ^ T_al ≤ 8 * M_cap := by
      unfold fsDyadALInitFn; dsimp only; omega
    have hg := hdyad_geom T_al (fsDyadALInitFn env) hinit_p.1 hinit_p.2.1 hinit_p.2.2 hpow_init
    refine hg.trans ?_
    have h2M_le : (fsDyadALInitFn env).1.2.1 * (2 ^ T_al - 1) ≤ 4 * P := by
      unfold fsDyadALInitFn; dsimp only
      have : 2 * (2 ^ T_al - 1) ≤ 2 * 2 ^ T_al := Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)
      omega
    have hprod : 15000 * ((fsDyadALInitFn env).1.2.1 * (2 ^ T_al - 1)) *
        (n + m + 1) * L ^ 2 ≤ 60000 * (n + m + 1) * L ^ 2 * P := by
      calc _ ≤ 15000 * (4 * P) * (n + m + 1) * L ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2M_le))
        _ = 60000 * (n + m + 1) * L ^ 2 * P := by ring
    omega
  set W := (n + m + 1) * L ^ 2 * P
  set XW := (PublicInput.size x + xs.length + 1) * L ^ 2 * P
  have hS_le : n + m + 1 ≤ PublicInput.size x + xs.length + 1 := by rw [hS_eq]; omega
  have hW_le : W ≤ XW :=
    Nat.mul_le_mul_right P (Nat.mul_le_mul_right (L ^ 2) hS_le)
  have hS_W : n + m + 1 ≤ W := by
    dsimp only [W]
    calc n + m + 1 = (n + m + 1) * 1 * 1 := by ring
      _ ≤ (n + m + 1) * L ^ 2 * P :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL2_pos) (by omega)
  have hL_W : L ≤ W := by
    dsimp only [W]
    calc L = 1 * L * 1 := by ring
      _ ≤ (n + m + 1) * L ^ 2 * P :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hL_sq) (by omega)
  have h1_W : 1 ≤ W := le_trans (by omega) hS_W
  have hgoal_eq : 100000 * (PublicInput.size x + xs.length + 1) * L ^ 2 * P = 100000 * XW := by
    dsimp only [XW]; ring
  rw [hgoal_eq]
  have hloop' : fsDyadLoopReg.plan.cost (fsDyadALInitFn env) ≤ 60000 * W + 1 := by
    simpa [W, Nat.mul_assoc] using hloop
  omega

theorem farSetsRoundAlmostLinear_sound (x : FarSetsRoundInput) (xs : List ℕ) :
    FarSetsRoundInput.acceptsAlmostLinear x
      (farSetsRoundAlmostLinearFn (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)) := by
  set d := x.1
  have hd : d.Valid := x.2
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have henv_sp : FSGraphEnvSpec d (buildFSGraphEnv (parseFarSetsRound raw)) := buildFSGraphEnv_spec d
  set env := buildFSGraphEnv (parseFarSetsRound raw)
  let sq := Nat.sqrt (Nat.clog 2 d.n)
  let T_al := fsMax 3 (sq + 2)
  let M_cap := max 4 (2 ^ (sq + 1))
  obtain ⟨hT3, hTeq, hMcap_eq, h2Tp1, hcap_bound, h2T, _⟩ := fsAL_pow_props d.n
  change 3 ≤ T_al at hT3
  change T_al = max 3 (sq + 2) at hTeq
  change M_cap = 2 ^ (T_al - 1) at hMcap_eq
  change 2 ^ (T_al + 1) = 4 * M_cap at h2Tp1
  change 2 ^ (T_al + 1) ≤ 16 * d.n + 16 at hcap_bound
  change 2 * 2 ^ T_al = 4 * M_cap at h2T
  have hMlim_eq : fsPow2CapFn (T_al + 1, 16 * d.n + 16) = 4 * M_cap := by
    rw [fsPow2Cap_eq hcap_bound, h2Tp1]
  have hT_ge : Nat.clog 2 M_cap + 1 ≤ T_al := by
    rw [hMcap_eq, Nat.clog_pow _ _ (by decide : 1 < 2)]; omega
  have h2T_le : 2 * 2 ^ T_al ≤ 8 * M_cap := by omega
  have hinit_eq : fsDyadALInitFn env =
      ((T_al, 2, 4 * M_cap, 0, d.n), ((List.range d.n).map (fsSepPairWord d.n), env)) := by
    unfold fsDyadALInitFn; dsimp only; rw [henv_sp.n_eq, hMlim_eq]
  have hfin_all := fsDyad_basic_run hd henv_sp h2T_le
  set finSt := Countdown.run fsDyadFlag fsDyadStep T_al
    ((T_al, 2, 4 * M_cap, 0, d.n), ((List.range d.n).map (fsSepPairWord d.n), env))
  have hout_eq : (farSetsRoundAlmostLinearFn
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)).2.2.1 = finSt.2.1 := by
    change (fsDyadPostFn (Countdown.run fsDyadFlag fsDyadStep
      (fsDyadALInitFn env).1.1 (fsDyadALInitFn env))).2.2.1 = finSt.2.1
    rw [hinit_eq]; rfl
  unfold FarSetsRoundInput.acceptsAlmostLinear; dsimp only
  rw [hout_eq]
  refine ⟨hfin_all.2.1, hfin_all.2.2.1, fun {Γ} hbi hconn => ⟨hfin_all.2.2.2.1 hbi,
    fun {k} {f} hcent hnorm hbound hflip =>
      ⟨fun {h} {H} _ hfree hh he =>
        fsDyad_clause1_minorFree hd henv_sp (by dsimp only [M_cap]; omega) hT_ge
          hfin_all.2.2.2.2.2.1 hfin_all.2.2.2.2.2.2 hbi hconn hcent hnorm hbound hflip hfree hh he,
       fun {D} hD hL1 hD_cap =>
        fsDyad_clause2_L1AvgDistortion hd henv_sp hT_ge
          hfin_all.2.2.2.2.2.1 hfin_all.2.2.2.2.2.2 hbi hconn hcent hnorm hbound hflip hD hL1 hD_cap⟩⟩⟩

/-- **Compiled Deterministic Almost-Linear `m^{1 + o(1)}` Word-RAM `FarSets` Rounding Theorem
(`tFarSetsRoundAlmostLinear`)**:
Zero random bits, 100% deterministic `TDAlgorithm` on `tdWordRAM operations` halting within
`C · (n + m + 1) · (logScale x)^2 · 2^{√(log n) + 2}` steps with `O(logScale x)` word size,
eliminating the `√(log m)` factor for EVERY excluded induced minor `H` with
`|V(H)|, |E(H)| ≤ max 4 (2^{√(log n) + 1})` and every hereditary `L₁` average distortion
`2 exp(2065 D) < max 4 (2^{√(log n) + 1}) / 32`. -/
theorem tFarSetsRoundAlmostLinear :
    ∃ (C B : ℕ) (pc : Type) (_ : Fintype pc)
      (prog : TDAlgorithm Instruction pc (Trial FarSetsRoundInput (fun _ => 0)) Output),
      (∀ t : Trial FarSetsRoundInput (fun _ => 0),
        ∃ y, Outputs prog (tdWordRAM operations) t y ∧
          FarSetsRoundInput.acceptsAlmostLinear t.input y) ∧
      (∀ t : Trial FarSetsRoundInput (fun _ => 0),
        HaltsWithin prog (tdWordRAM operations) t
          (C * PublicInput.size t.input * (logScale t.input) ^ 2 *
            2 ^ (Nat.sqrt (Nat.clog 2 t.input.1.n) + 2))) ∧
      (∀ t : Trial FarSetsRoundInput (fun _ => 0),
        prog.wordSize t ≤ B * logScale t.input) := by
  obtain ⟨C_ld, pc, hfin, scale, prog, hbits, hOut, hHalt⟩ :=
    BlockFlow.Word.Program.CoreRawLoader.trial_tdWordRAM (α := FarSetsRoundInput) (r := fun _ => 0)
      farSetsRoundAlmostLinearReg
  let C : ℕ := C_ld * 200050 + 1
  let e_met : ℕ := 8
  let C_met : ℕ := 92 * 4 + 2 * e_met + 4
  let B : ℕ := prog.width + scale * (C_met + 1)
  refine ⟨C, B, pc, hfin, prog,
    fun t => ⟨_, hOut t, farSetsRoundAlmostLinear_sound t.input _⟩,
    fun t => ?_,
    fun t => ?_⟩
  · refine BlockFlow.Word.Program.CorePipeline.td_haltsWithin_mono prog t (hHalt t) ?_
    set x := t.input
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    set xs := (List.ofFn t.bits).map Fin.val
    have hxs0 : xs.length = 0 := by simp [xs]
    have hS1 : 1 ≤ PublicInput.size x := by change 1 ≤ x.1.n + x.1.m + 1; omega
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hlog2 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ hlog1
    set P := 2 ^ (Nat.sqrt (Nat.clog 2 x.1.n) + 2)
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    set W := PublicInput.size x * (logScale x) ^ 2 * P
    have hS_W : PublicInput.size x ≤ W := by
      dsimp only [W]
      calc PublicInput.size x = PublicInput.size x * 1 * 1 := by ring
        _ ≤ PublicInput.size x * (logScale x) ^ 2 * P :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog2) hP1
    have h1_W : 1 ≤ W := le_trans hS1 hS_W
    have hraw : raw.length ≤ 24 * W := by
      have h1 : raw.length ≤ 12 * (PublicInput.size x + 1) := fs_encode_len_le x
      omega
    have hcost : farSetsRoundAlmostLinearReg.plan.cost (raw, xs) ≤ 200000 * W := by
      have h1 := farSetsRoundAlmostLinear_cost x xs
      rw [hxs0] at h1
      have h2 : PublicInput.size x + 0 + 1 ≤ 2 * PublicInput.size x := by omega
      refine h1.trans ?_
      calc 100000 * (PublicInput.size x + 0 + 1) * (logScale x) ^ 2 * P
          ≤ 100000 * (2 * PublicInput.size x) * (logScale x) ^ 2 * P :=
            Nat.mul_le_mul_right P (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2))
        _ = 200000 * W := by dsimp only [W]; ring
    have hsum : raw.length + xs.length + farSetsRoundAlmostLinearReg.plan.cost (raw, xs) + 1 ≤
        200050 * W := by rw [hxs0]; omega
    calc C_ld * (raw.length + xs.length + farSetsRoundAlmostLinearReg.plan.cost (raw, xs) + 1)
        ≤ C_ld * (200050 * W) := Nat.mul_le_mul_left _ hsum
      _ = (C_ld * 200050) * PublicInput.size x * (logScale x) ^ 2 * P := by dsimp only [W]; ring
      _ ≤ C * PublicInput.size x * (logScale x) ^ 2 * P :=
          Nat.mul_le_mul_right P (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C]; omega)))
  · set x := t.input
    have hR2 : 2 ≤ PublicInput.R x := by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hmet_t : inputMetric t ≤
        inputMetric (PublicInput.encode x) + inputMetric ((List.ofFn t.bits).map Fin.val) := by
      have h1 : inputMetric t = inputMetric (Trial.data t) := by
        unfold inputMetric; rw [BlockFlow.Word.Program.CoreRawLoader.code_encode_trial]
      rw [h1]
      exact BlockFlow.Word.Program.CorePipeline.inputMetric_prod_le
        (PublicInput.encode x) ((List.ofFn t.bits).map Fin.val)
    have hxs_met : inputMetric ((List.ofFn t.bits).map Fin.val) ≤ 2 := by
      have h := BlockFlow.Word.Program.CorePipeline.inputMetric_listNat_le
        ((List.ofFn t.bits).map Fin.val) 1
        (fun v hv => by rw [List.mem_map] at hv; obtain ⟨c, _, rfl⟩ := hv; omega)
      simp only [List.length_map, List.length_ofFn] at h
      exact h
    have hsz_R : PublicInput.size x ≤ PublicInput.R x + 2 := by
      change x.1.n + x.1.m + 1 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U) + 2; omega
    have h1 : inputMetric (PublicInput.encode x) ≤ 48 * (PublicInput.R x + 2) ^ e_met := by
      refine (fs_encode_metric_le x).trans ?_
      have hsum : PublicInput.R x + PublicInput.size x + 2 ≤ 2 * (PublicInput.R x + 2) := by omega
      calc 12 * (PublicInput.R x + PublicInput.size x + 2) ^ 2
          ≤ 12 * (2 * (PublicInput.R x + 2)) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 2)
        _ = 48 * (PublicInput.R x + 2) ^ 2 := by ring
        _ ≤ 48 * (PublicInput.R x + 2) ^ e_met :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [e_met]; omega))
    have hmet_poly : inputMetric t ≤ (92 * 4) * (PublicInput.R x + 2) ^ e_met := by
      have h1p : 1 ≤ (PublicInput.R x + 2) ^ e_met := Nat.one_le_pow _ _ (by omega)
      omega
    have hmet_two : inputMetric t ≤ 2 ^ (C_met * logScale x) := by
      refine hmet_poly.trans ?_
      refine (pow_le_two_pow_logScale hR2 (92 * 4) e_met).trans ?_
      apply Nat.pow_le_pow_right (by decide)
      unfold logScale
      exact Nat.mul_le_mul_right _ (by dsimp only [C_met]; omega)
    refine (Engine.WordMetric.wordSize_le prog hbits t hmet_two).trans ?_
    have hw1 : prog.width ≤ prog.width * logScale x := Nat.le_mul_of_pos_right _ hlog1
    have hw2 : scale * (C_met * logScale x + 1) ≤
        scale * (C_met + 1) * logScale x := by
      have : C_met * logScale x + 1 ≤ (C_met + 1) * logScale x := by
        have : (C_met + 1) * logScale x = C_met * logScale x + logScale x := by ring
        omega
      calc scale * (C_met * logScale x + 1)
          ≤ scale * ((C_met + 1) * logScale x) := Nat.mul_le_mul_left _ this
        _ = scale * (C_met + 1) * logScale x := by ring
    calc prog.width + scale * (C_met * logScale x + 1)
        ≤ prog.width * logScale x + scale * (C_met + 1) * logScale x :=
          Nat.add_le_add hw1 hw2
      _ = B * logScale x := by dsimp only [B]; rw [Nat.add_mul]

end BlockFlow.Word.DirectedSpectral
