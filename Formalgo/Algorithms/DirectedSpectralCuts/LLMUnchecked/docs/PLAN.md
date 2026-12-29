# Directed Spectral Cuts, Special Graph Classes & Near-Linear Multicommodity Flow — Plan & Status

Branch: `directed-spectral-cuts` (branched from `block-convex-flow` commit `011c218a`).
Reference theory & vetted proofs: [THEORY.md](THEORY.md).

## Engineering & Formalization Principles
- **Informal proofs first:** Every non-trivial theorem is fully proved and checked informally before formalizing, with clear modular interfaces so multiple `lean-mcp-worker` subagents execute in parallel on disjoint files.
- **No shifting draft theorem numbers:** Public definitions, theorems, and docstrings use self-contained mathematical names and statements rather than section/theorem numbers from drafts.
- **Zero shortcuts:** Every algorithm compiles to `tdWordRAM [.less, .add, .sub, .mul, .div]` with logarithmic word width `≤ B * logScale t.input`, fair bits, and zero `sorry` / `axiom` / `admit` / `native_decide` / `maxHeartbeats 0`. `AlgoFramework/Engine` and `AlgoFramework/MachineKit` remain untouched from `011c218a`.
- **Verification & regular pushes:** Every milestone is verified with `lake build`, `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), `#machine_check`, `not_always_reject`, forbidden-token grep, and regressions (`PublicBlockFlow`, `PublicMaxFlow`), then committed and pushed cleanly.

---

## Completed & Verified Stack (All Waves & Tracks DONE)

### Pure-Math Core & Extensions (`Formalgo/Algorithms/DirectedSpectralCuts/Math/`)
- `Cut.lean` — directed cut cost, expansion, balanced expansion, vertex expansion, edge conductance, bottleneck shadow graph `Γ_c`, boundary-to-contained ratio `M_{c/π}`.
- `Optimization.lean` — `c`-bounded circulations, `κ`-balanced spectral expansion `γ_κ(G, π, c)`, unbalanced `γ_∞ = 2 λ₂*`, LP dual `dualCost`, balanced-cut relaxation `γ_{1/α} ≤ 4 ψ⃗_α`.
- `BallEntropy.lean` — ball-entropy profile `Ξ_π(Γ)` and generic upper bounds (edgeless `O(1)`, average-degree `O(log(2 + d̄))`, Shannon-entropy `O((1 + H(π))/ln(2 + H(π)))`, polynomial ball growth `O(D + ln C)`).
- `DualCert.lean`, `Transfer.lean`, `Rounding.lean`, `SDDRefinement.lean`, `MMWU.lean`, `QOLReduction.lean` — complete mathematical analysis of dual certificates, hereditary unbalanced-to-balanced transfer (`γ_{5/3} ≤ 2 λ`), Rademacher + ball-entropy rounding, SDD refinement, MMWU regret, and QOL reduction.
- `SpecialClasses.lean` — ball-entropy specializations, unconditional separator-to-`λ₂*` bound (`≤ 12 s M`), forests/trees from `Γ.IsAcyclic` (centroid + `|E| < n` → `O(√n)` balanced separator), hereditary-`s`-separable sparse graphs, planar & bounded orientable genus `g` (`O(√(gn))`), `K_h`-minor-free (`O(h log h √n)`), uniform `√(log n / log log n)`, and polynomial ball-growth separator bounds.
- `MinorFreeEigen.lean` — self-contained proof of `lambda2Star_le_of_minorClosed_costWeightedSeparator` and `lambda2Star_le_minorFree_of_costWeightedSeparator` (`λ₂*(Γ, π) ≤ O(h² log h · ‖π‖_∞)` from minor-closed cost-weighted separators, with zero external eigenvalue hypotheses), plus self-contained `tDirectedSpectralCut_{minorFree,planar,boundedGenus}_of_costWeightedSeparator`.
- `MobiusCentering.lean` — inverse stereographic projection, conformal Möbius involutions, Douady–Earle centering on `S^d`, and radial-cone Euclidean ball packing with zero hidden `d`-dependence.
- `BallGraphs.lean` — bounded-`p`-ply ball graphs, kissing-sphere graphs (`p = 1`), and arbitrary/sparse ball graphs (no ply bound): degree-power `γ_{5/3}` bound for all `d ≥ 2`, blind hereditary `λ₂*` bound for `d ≥ 4`, and `tDirectedSpectralCut` separator bounds (zero `d`-dependence on `λ₂*`).
- `KNNGraphs.lean` — `k`-NN graphs in `ℝ^d` (`d ≥ 1`): sparsity (`∑ deg ≤ 2 k n`), cone-packing reduction to `(2 · 5^d (k + 1))`-ply ball graphs, hereditary `λ₂*` bound, and `tDirectedSpectralCut` separator bounds with **zero `d`-dependence**.
- `BallGraphGaussianSep.lean` — optimal `O(√d · L^{1/d} (2m + n)^{1/d} n^{1 - 2/d})` balanced `2/3`-component vertex separators for all `d ≥ 2` via 1D Gaussian great-sphere cuts and 3-term Hölder.
- `MixedSphereGraphs.lean` & `MixedSphereSeparators.lean` — arbitrary/sparse sphere and mixed ball–sphere graphs (no ply bound): `L`-nested Mirsky fractional-ply bounds (`mixedBallSphere_nested_hasComponentSeparator_optimal`, `tDirectedSpectralCut_mixedBallSphere_nested_thm`, `tDirectedSpectralCut_mixedBallSphere_nested_allDim_thm`) and unconditional arbitrary-nesting separators via Jordan sphere separation + chain peeling (`mixedBallSphere_unconditional_hasComponentSeparator`, `sphereGraph_unconditional_hasComponentSeparator`, `tDirectedSpectralCut_{mixedBallSphere,sphereGraph}_unconditional_thm`, sub-`√d`).
- `LineEmbeddingTransfer.lean` & `MetricRounding.lean` — line-embedding transfer (`IsEdgeVertexLip`, `avgVertexDist`, `lineSpread`) and unified metric Part III rounding (heavy-ball & quantile-gap Dijkstra sweep, vertex-weighted ball-growing, padded-decomposition bridge, and generic `unifiedRoundingParam`).
- `InducedMinorSeparators.lean` — inverse-degree line-embedding separator pipeline (`gamma_balanced_invDeg_of_lineAvgDistortion`, `hereditary_lineAvgDistortion_dualLength_and_sep`, `tSpectralSolve_invDeg_lineAvgDistortion_thm`) and all-dimension (`d ≥ 2`, zero `d`-dependence) ball-graph and `L`-nested mixed ball–sphere degree-power separators from `tSpectralSolve` with exact or factor-2 rational capacities.
- `InducedMinors.lean` — 100% self-contained textbook induced-minor formalization (`IsInducedMinorOf`, `IsInducedMinorFree`, `subdiv1Clique` $K_h^{(1)}$, `IsKSubdivInducedMinorFree`), Symmetric Lovász Local Lemma from scratch, self-contained Korhonen–Lokshtanov concurrent-flow dual-length bound (`kSubdivInducedMinorFree_exists_dualLengths_spread`), unconditional zero-hypothesis `O(h log n √(2m + n))` separator, `HasHereditaryLineAvgDistortion`, `kSubdivInducedMinorFree_gamma_balanced_le`, and `HasCutOrCluster` bridge to `tSpectralSolve_kSubdivInducedMinorFree_optimal_sep` (`O(h log² h √m)` for all `h ≥ 2`).
- `DualSignRounding.lean` — simultaneous Rademacher edge-Lipschitz concentration (`rademacher_all_edges_lip_prob`) and uniform-capacity dual-certificate rounding (`round_dualLen_trial_success_prob`) enabling zero-change reuse of `ROUND` for arbitrary vertex-cost embeddings.
- `RoundingObstructions.lean` — self-contained proof that weighted trees embed 1-Lipschitz into `ℝ` with average distortion `≤ 3` (`tree_lineAvgDistortion_le_three`, `tree_lineAvgDistortion_le_six`), star-graph unclipped infimal-convolution collapse (`star_infConv_collapse`, `star_unclipped_infConv_obstruction`), and star-graph unit-capacity LP dual lower bound (`star_rademacher_dualCost_lowerBound`).

### Compiled Word-RAM Stack (`AlgoFramework/BlockFlow/Word/` & `Formalgo/Algorithms/`)
- `Program/SolverRegion.lean` — reusable compiled block-convex flow solver region.
- `Applications/Direct/DualExports.lean` — dual-certifying `tSquareOverLinearDual` and `tMinCostDual`.
- **Genuine `Õ(k(n + m) / ε)` Multicommodity & Multiflow Suite (constant `ε_high = 1/2` in `tHigh`):**
  - `Applications/Multi/KComm{Math,Region,}.lean` (`tKCommodity`) — `Õ(k(n + m) / ε)` minimum-congestion `k`-commodity flow.
  - `Applications/Multi/KCommPair{Math,Region,}.lean` (`tKCommodityPair`) — `Õ(k(n + m) / ε)` general directed `(s_i, t_i)`-pair `k`-commodity flow (no `start_pos`, exact infeasibility detection).
  - `Applications/Multi/KMulti{BFS,Flow,Math,Region,}.lean` (`tKMultiflow`) — `Õ(k(n + m) / ε)` `(1 - ε)`-approximate maximum `k`-multiflow.
  - Verified against `MachineTests.PublicBlockFlow` (exit 0, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `DirectedSpectral/{FlatCSR,SCCTopo,SCC,SweepMath,SweepRegion}.lean` — shared CSR, SCC/topological sort, and sweep infrastructure.
- `DirectedSpectral/{DualCertMath,DualCertRegion,RoundMath,RoundRegion}.lean` — compiled `Õ((n + m) k)` rounding (`tSpectralRound`).
- `DirectedSpectral/{SDDMath,SDDRegion,QOLOracle*,Sketch*,SpectralSolve*}.lean` — modular SDD solver, QOL oracle, matrix-exponential JL sketch, MMWU, and outer binary search (`tSpectralSolve`, `Õ((n + m) / ε⁷)`).
- `DirectedSpectral/DirectedSpectralCutRegion.lean` — compiled `Õ(n + m)` balanced directed spectral cut algorithm (`tDirectedSpectralCut`).
- `DirectedSpectral/DualSignRoundRisk.lean` — compiled oblivious `roundCoreRegion_combined` simultaneously achieving ball-entropy and dual-length guarantees in `Õ((n + m) k)` time.
- `DirectedSpectral/DualCostCutRegion.lean` — compiled `Õ(n + m)` dual-cost spectral cut (`tDualCostSpectralCut`) and parameter-free unified vertex cut (`tUnifiedVertexCut`, taking only `(n, m, U, delta, tail, head)`).
- `DirectedSpectral/UnifiedCutCorollaries.lean` — compiled Word-RAM balanced vertex-cut corollaries for `tDualCostSpectralCut` (`K_h^{(1)}`-induced-minor-free + line average distortion, all-`d ≥ 2` ball & `L`-nested mixed ball–sphere graphs with zero `d`-dependence) and `tUnifiedVertexCut_simultaneous` (one single parameter-free `Õ(n + m)` algorithm simultaneously achieving all uniform-capacity special/geometric graph classes and `K_h^{(1)}`-induced-minor-free bounds).
- `Formalgo/Algorithms/DirectedSpectralCuts/WordApplications.lean` & `MachineTests/PublicDirectedSpectral.lean` — complete public export surface and machine-checked verification suite for all directed spectral cut, dual-cost cut, unified parameter-free cut, spectral solver, rounding, special-class, geometric-class, minor-free, and induced-minor/degree-power theorems.

---

## Completed Track & Wave Summary

| Track / Wave | Target Files | Status |
| --- | --- | --- |
| **W1: Public API Cleanup & Special Classes Export** | `SpecialClasses.lean`, `WordApplications.lean`, `PublicDirectedSpectral.lean`, `THEORY.md` | **DONE** |
| **W2a: Möbius Centering & Radial-Cone Packing** | `Math/MobiusCentering.lean` | **DONE** — zero hidden `d`-dependence. |
| **W2b: Ball Graphs (`IsPlyBallGraph`, `IsKissingSphereGraph`, `IsBallGraph`)** | `Math/BallGraphs.lean` | **DONE** — degree-power `γ_{5/3}` (all `d ≥ 2`), blind `tDirectedSpectralCut` (`d ≥ 4`), bounded-ply & kissing spheres (zero `d`-dep on `λ₂*`). |
| **W2c: `k`-NN Graphs in `ℝ^d`** | `Math/KNNGraphs.lean` | **DONE** — cone-packing ply reduction + Möbius centering (`ZERO d`-dependence). |
| **W2d: Optimal `O(√d)` Gaussian Ball/Fractional-Ply Separators (All `d ≥ 2`)** | `Math/BallGraphGaussianSep.lean` | **DONE** — `O(√d · L^{1/d} (2m + n)^{1/d} n^{1 - 2/d})` via 1D Gaussians + 3-term Hölder. |
| **W3: Self-Contained Minor-Closed `λ₂*` Proof** | `Math/MinorFreeEigen.lean` | **DONE** — `lambda2Star_le_minorFree_of_costWeightedSeparator` + self-contained planar, bounded-genus, and `K_h`-minor-free `tDirectedSpectralCut` corollaries. |
| **W4: `tKCommodity`, `tKCommodityPair`, `tKMultiflow` `Õ(k(n+m)/ε)` Upgrade & BlockFlow Exports** | `BlockConvexFlow/WordSpec.lean`, `WordApplications.lean`, `KComm*`, `KCommPair*`, `KMulti*`, `PublicBlockFlow` | **DONE** — constant `ε_high = 1/2`, all 12 compact + 12 `_expanded` public theorems verified (`PublicBlockFlow`, standard axioms only). |
| **W5a: Unified Metric Part III Rounding & Padded-Decomp Bridge** | `Math/MetricRounding.lean`, `Math/RoundingObstructions.lean` | **DONE** — heavy-ball/quantile Dijkstra sweep, ball-growing, padded-decomp bridge, `unifiedRoundingParam`, tree `D ≤ 3`, star collapse & dual lower bounds. |
| **W5b: Mixed Ball–Sphere Graphs (`L`-Nested & Unconditional)** | `Math/MixedSphereGraphs.lean`, `Math/MixedSphereSeparators.lean` | **DONE** — Mirsky fractional-ply `L` bounds + unconditional Jordan sphere separation & chain peeling (sub-`√d`), plus direct `tDirectedSpectralCut` and `tSpectralSolve` theorems. |
| **W6: Self-Contained Induced Minors (`K_h^{(1)}`), LLL, Concurrent-Flow Spread, & Cut-or-Cluster** | `Math/InducedMinors.lean`, `Math/InducedMinorSeparators.lean` | **DONE** — textbook `IsInducedMinorOf` / `IsKSubdivInducedMinorFree`, Symmetric LLL, self-contained concurrent-flow dual-length bound, unconditional `O(h log n √m)` sep, `HasHereditaryLineAvgDistortion`, `HasCutOrCluster`, and `tSpectralSolve` `O(h log² h √m)` optimal separator. |
| **W7: Compiled Word-RAM `tDualCostSpectralCut` & Parameter-Free `tUnifiedVertexCut`** | `Math/DualSignRounding.lean`, `DualSignRoundRisk.lean`, `DualCostCutRegion.lean`, `UnifiedCutCorollaries.lean`, `WordApplications.lean`, `PublicDirectedSpectral.lean` | **DONE** — compiled `Õ(n + m)` `tDualCostSpectralCut` (arbitrary vertex costs) and parameter-free `tUnifiedVertexCut` / `tUnifiedVertexCut_simultaneous` verified with `#print axioms` and `#machine_check`. |
