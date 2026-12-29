import BlockFlow.Word.Program.Types
import BlockFlow.Word.Program.Startup
import BlockFlow.Word.Program.RefineRegion
import BlockFlow.Word.Program.Core
import BlockFlow.Word.Program.CircuitCodec

/-!
# WP6: compiled block-convex flow program, internal `T-core`, and public `T-circ` (interface)

Top-level interface of WP6 (`C-BCIO`, `C-BCWidthPlan`, `C-BCFinite`, `C-BCWord`,
`C-BCStartup`, `C-BCPrecision`), factored into clean submodules under
`BlockFlow/Word/Program/`:

- `Program/Types.lean`: `ParsedCore`, `WideSeeds`, `SolverCfg`, `CoreInstance`,
  `CoreProvider` (generic interface for WP7 applications `T-lin`, `T-quad`, `T-pow`, `T-high`).
- `Program/Startup.lean`: `m = 0` direct handler (`emptyEdge_region`, `emptyEdge_accepts`),
  computable component collapse (`collapseGraph`, `collapse_region`, `Digraph.hubEquivOf`),
  joined `Problem` at public scale `R`, certified `StartTau` (`certTau L U`), exact grid
  startup (`S = U^2 * B^260`), and Stage 2 verification prep (`wideCheckPrep`).
- `Program/RefineRegion.lean`: compiled single-refinement `VerifiedRegion` composing
  `Prepare.call` + `WP4e.Params` + `WP4d.Setup` + `WP4.Trial` (with `WP3` lifted by `WP4d`,
  `WP4c.Residual`, and linear-in-length `copyFullCtx`) + `WP2c.Readout`, plus coupling to
  `WP4b.Refine.compiledSupply`, `StageLoop.Contract`, and `WP2c.StageRegion.stageLoop_region`.
- `Program/Core.lean`: two-stage wide-interpreter pipeline (`MachineKit.Wide`) giving
  unconditional halting within `WordSpec.Budget.eval`, unconditional soundness via Stage 2
  `Exit.exit_region` + `restoreWith_certified`, failure probability `≤ 1 / R^a`, and
  logarithmic word size `≤ B * logScale t.input`; exports `coreWitness` and `tCore`.
- `Program/CircuitCodec.lean`: tight `circuit_implements_tight` (linear in `sMax`, logarithmic
  in degree `Q`, proved without sorry), `CircInput` front codec building `CircuitStore` in
  ascending slot order (`WordSpec.member` = `Setup.ascOrder`), and `circProvider_exists`.

All large scales are passed as input words seeded once on the wide interpreter from `R`
(Protocol Rule 6). Satisfiability of `CoreProvider` and `SeedsValid` is demonstrated below
(Protocol Rule 7).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program

open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word BlockFlow.Word.Eval

/-! ## Public `T-circ` witness and theorem -/

/-- The compiled `TDAlgorithm` witness for `CircInput` at risk exponent `a`. -/
theorem circWitness (a : ℕ) :
    Nonempty (Witness CircInput CircInput.accepts a) := by
  obtain ⟨P, hP⟩ := circProvider_exists
  exact coreWitness P (fun x y hy => by
    obtain ⟨hi, he, hd⟩ := hP x
    unfold CircInput.accepts
    rwa [← hi, ← he, ← hd]) a

/-- **T-circ (finite Theorem 8.1 on the word RAM):**
for every risk exponent `a : ℕ`, one fixed logarithmic-word program solves every valid
rational-circuit block-convex flow instance in near-linear time with rejection probability
at most `R⁻ᵃ`. Derived directly from `circWitness` via `WordConsumer.tCirc_of_witness`. -/
theorem tCirc (a : ℕ) : TCirc a :=
  let ⟨w⟩ := circWitness a
  tCirc_of_witness w

/-! ## Satisfiability checks (Protocol Rule 7) -/

/-- `SeedsValid` is satisfiable for any valid public scale `Rpub ≥ 2`, precision constant
`κ ≥ 1`, base width `W₀`, and fixed region constants `a_hier, A_setup, C_w`. -/
theorem exists_seedsValid (a_hier A_setup C_w Rpub W₀ : ℕ) (κ : ℝ)
    (_hR : 2 ≤ Rpub) (_hκ : 1 ≤ κ) :
    ∃ w : WideSeeds, SeedsValid a_hier A_setup C_w Rpub κ W₀ w := by
  classical
  obtain ⟨ell, hell⟩ : ∃ x, x = BlockFlow.Gen.scaleBits (Rpub : ℝ) := ⟨_, rfl⟩
  obtain ⟨aκ, haκ⟩ : ∃ x, x = Nat.clog 2 ⌈κ⌉₊ := ⟨_, rfl⟩
  obtain ⟨unit, hunit⟩ : ∃ x,
      x = (BlockFlow.Ipm.Driver.cutDegree a_hier + 1) *
        (C_w * (BlockFlow.Ipm.Driver.cutDegree a_hier + 1) * (ell + aκ + W₀ + 1) +
          ell + aκ + W₀ + 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ x,
      x = BlockFlow.Approx.Level.qualityBound
        (BlockFlow.Ipm.Driver.cutSize (Rpub : ℝ))
        (BlockFlow.Approx.Level.gameExponent (a_hier + 1)) := ⟨_, rfl⟩
  obtain ⟨ov, hov⟩ : ∃ x, x = BlockFlow.Ipm.Driver.cutOverlap (Rpub : ℝ) := ⟨_, rfl⟩
  obtain ⟨hb, hhb⟩ : ∃ x,
      x = BlockFlow.Impl.Hierarchy.hierarchyPolynomial
        (BlockFlow.Ipm.Driver.cutSize (Rpub : ℝ)) (a_hier + 1) := ⟨_, rfl⟩
  obtain ⟨hwPow, hhwPow⟩ : ∃ x,
      x = 2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width ell (a_hier + 1) := ⟨_, rfl⟩
  obtain ⟨hge, hhge⟩ : ∃ x,
      x = BlockFlow.Approx.Level.gameExponent (a_hier + 1) := ⟨_, rfl⟩
  obtain ⟨fl, hfl⟩ : ∃ x,
      x = 2 ^ (A_setup * (BlockFlow.Ipm.Driver.cutDegree a_hier + 1) * ell) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = 2 ^ ell := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ x, x = 2 ^ unit := ⟨_, rfl⟩
  obtain ⟨kP, hkP⟩ : ∃ x, x = 2 ^ aκ := ⟨_, rfl⟩
  obtain ⟨rp, hrp⟩ : ∃ x, x = a_hier * ell + 15 * ell + 2 := ⟨_, rfl⟩
  obtain ⟨fu, hfu⟩ : ∃ x,
      x = (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1 := ⟨_, rfl⟩
  refine ⟨((ell, unit, aκ, W₀), (B, Z, kP), (rp, fu, 0), (hb, hwPow, hge), (fl, q, ov)),
    { ell_eq := hell
      B_eq := hB
      kappa_le := by
        change κ ≤ (2 : ℝ) ^ aκ
        have h1 : κ ≤ (⌈κ⌉₊ : ℝ) := Nat.le_ceil κ
        have h2 : (⌈κ⌉₊ : ℕ) ≤ 2 ^ aκ := by
          rw [haκ]
          exact Nat.le_pow_clog (by decide) ⌈κ⌉₊
        exact h1.trans (by exact_mod_cast h2)
      kappaPow_eq := hkP
      widthBase_eq := rfl
      unit_ge := hunit.ge
      Z_eq := hZ
      hierBudget_eq := hhb
      hierWidthPow_eq := hhwPow
      hierGameExp_eq := hhge
      floorScale_eq := hfl
      quality_eq := by
        change (q : ℝ) = BlockFlow.Ipm.Driver.cutQuality (Rpub : ℝ) a_hier
        rw [hq, BlockFlow.Ipm.Driver.cutQuality]
      overlap_eq := hov
      reps_ge := hrp.ge
      fuel_eq := hfu }⟩

end BlockFlow.Word.Program
