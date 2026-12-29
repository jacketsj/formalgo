# Directed Spectral Cuts & Special Graph Classes — Master Completion Plan

**Branch:** `directed-spectral-cuts` (remote `origin-slop`)  
**Policy:** Zero compromises, zero assumed intermediate hypotheses, zero `sorry` / `admit` / `axiom` / `native_decide` / `maxHeartbeats 0`, `AlgoFramework/Engine` and `AlgoFramework/MachineKit` strictly untouched. Theory verified completely before any Lean edits.

---

## Summary of Completed Foundation (Already Built & Verified on `d752dd48`)
- **Block-Convex Flow & Multicommodity/Multiflow Suite:** 12 compact + 12 `_expanded` public Word-RAM theorems — **100% DONE** (`#print axioms` standard only, `#machine_check` standard only).
- **Directed Spectral Cuts Core Engine:** `tSpectralRound`, `tSpectralSolve`, `tDirectedSpectralCut`, `tDualCostSpectralCut`, `tUnifiedVertexCut`, `Ξ_π(Γ)`, two-sided Directed Cheeger, balanced vertex expansion, directed edge conductance, single-`OPT_{2/3}` separator — **100% DONE**.
- **Unconditional Special Classes Already Done:** Forests, $p$-ply ball graphs, kissing spheres, directed & undirected $k$-NN graphs, $d \ge 4$ sparse ball graphs.

---

## Remaining Tracks & Parallel Git Worktree Architecture

We run **3 parallel git worktrees** so unrelated Lean modules compile and run `lean-lsp` MCP checks concurrently without `.lake` contention:

### Worktree 1 (`/tmp/formalgo-wt-im`, branch `dsc-induced-minors`) — Track A + Track B
Full proof detailed in [`INDUCED_MINOR_PLAN.md`](INDUCED_MINOR_PLAN.md).
- **Subtask 1.1 (`Subcubify.lean` + `SpreadLengths.lean`):** Port arbitrary-$H$ subcubification $\hat H$, 2-subdivision $\Gamma_H = \hat H^{(2)}$, KL24 LLL concurrent-flow obstruction ($\sum_v \deg(v)\nu(v)^2 > \frac{1}{2400(|V(H)|+|E(H)|+1)}$) from `formalized-induced-minor-free-separators`, and 5-line compact convex quadratic minimization for spread lengths.
- **Subtask 1.2 (`FarSetsMath.lean`):** Pure math formalization of `FatModel` (arbitrary $H$ with $|V(H)|, |E(H)| \le M'$), deterministic `Dichotomy(W, M')` and `FarSets(μ, ℓ, ρ, M')`, unbalanced $\gamma_\infty$, Hereditary Balancing ($\gamma_\infty \to \gamma_{5/3}$), and Corollary 3.3 ($\gamma_{5/3}(G, \pi, c) = O((|V(H)| + |E(H)| + 1)\log^2(|V(H)| + |E(H)| + 2)\max_v \deg(v) c(v))$).
- **Subtask 1.3 (`AvgDistortionGeneric.lean`):** Elementary 128-regular expander existence (`avg_distortion_l1_v2.txt` Lemma 6) + isometric induced-minor embedding $\implies$ Generic Part III average-distortion rounding theorem ($O(\kappa\, D \cdot L)$ for ANY graph class whose weighted shortest-path metrics embed 1-Lipschitz into $\mathbb{R}$ or $L_1$ with average distortion $\le D$).
- **Subtask 1.4 (`WordRAM/FarSetsRegion.lean` + `tUnifiedVertexCut` wiring + `PublicInducedMinors.lean`):** Word-RAM implementation of deterministic `FarSets` ($M' = 2, 4, \dots, 2^{\lceil\sqrt{\log_2 n}\rceil}$) + oblivious random-sign projection fallback, wired into `tUnifiedVertexCut`, yielding:
  - Unconditional arbitrary-$H$ induced-minor-free separator: $O(\sqrt{|V(H)| + |E(H)|}\log^2(|V(H)| + |E(H)| + 2)\sqrt{m + n})$ in $(n+m)^{1+o(1)}$ parameter-free Word-RAM time.
  - Generic average-distortion rounding theorem: $O(\kappa\, D \cdot L)$ in $(n+m)^{1+o(1)}$ time without an embedding oracle.
  - Corollary for region-intersection graphs over $K_t$-minor-free hosts.

### Worktree 2 (`/tmp/formalgo-wt-minor`, branch `dsc-minor-genus`) — Track C
Eliminate ALL intermediate hypotheses (`HasMinorClosedCostWeightedSeparator`, Euler density, Kostochka–Thomason density) from $K_h$-minor-free and bounded-genus theorems:
- **Subtask 2.1 (Unconditional $K_h$-Minor-Free):**
  - Port/adapt `SeparatorSource/` + `MinorFree/Entropy/` from `/tmp/jacketsj-repos/eigen-formal` (pure Mathlib, Lean 4.30 → 4.31) proving $\lambda_2^*(G, \pi) = O(h^2 \log(2h)\|\pi\|_\infty)$ unconditionally from `IsKhMinorFree G h`.
  - Prove edge density $m \le O(h^2 n)$ directly from `IsKhMinorFree G h` (e.g., elementary Mader / induction on minimum degree or `eigen-formal`'s density bound) so $\Xi(G) \le O(\log h)$ unconditionally.
  - Wire into Hereditary Balancing + `tUnifiedVertexCut` $\implies$ **unconditional $O(h\log h \sqrt{n})$** balanced vertex separator from `IsKhMinorFree G h` alone.
- **Subtask 2.2 (Unconditional Planar & Bounded Orientable Genus $g$):**
  - Port `OrientableGenusAtMost G g` + Euler's formula `∑ deg ≤ 6n + 12g` (hence $\Xi(G) = O(1)$ for $g < n$) + genus $\lambda_2^*(G, \pi) = O((g+1)\|\pi\|_\infty)$ from `eigen-formal` (pure Mathlib).
  - Wire into Hereditary Balancing + `tUnifiedVertexCut` $\implies$ **unconditional $O(\sqrt{(g+1)n})$** balanced vertex separator from `OrientableGenusAtMost G g` alone (with planar $g = 0$ as $O(\sqrt{n})$ corollary).

### Worktree 3 (`/tmp/formalgo-wt-geom`, branch `dsc-geometric`) — Track D
Eliminate ALL sub-optimal geometric bounds ($n^{3/4}, n^{5/6}$) and achieve optimal sparse ball & mixed ball–sphere bounds:
- **Subtask 3.1 (3-Branch `tUnifiedVertexCut` for $d = 2, 3$ Sparse Ball Graphs):**
  - Add Branch 3 ($c_3(v) = 2^{-\lfloor 2\lfloor\log_2(\deg(v)+1)\rfloor / 3\rfloor}$, $O(1)$ integer ops/vertex) to `tUnifiedVertexCut`.
  - Prove unconditional Word-RAM balanced vertex separators:
    - $d = 2$ sparse disk graphs: **$O(\sqrt{m + n})$** (exact optimal, ZERO $\sqrt{\log m}$ via Branch 2 + `FarSets` at $M' \le 16$ since disk graphs exclude $K_5^{(1)}$!).
    - $d = 3$ sparse ball graphs: **$\tilde O((m + n)^{1/3} n^{1/3})$** (eliminating $n^{5/6}$ completely!).
    - $d \ge 4$ sparse ball graphs: **$O(\sqrt{1 + \ln(1 + 2m/n)}\cdot (m + n)^{1/d} n^{1 - 2/d})$** (zero $d$-dependence!).
- **Subtask 3.2 (Unconditional Mixed Ball–Sphere Graphs):**
  - **$d = 2$ (disk–circle graphs, ZERO nesting height $L$):** Prove every 2D mixed disk–circle graph excludes $K_5^{(1)}$ as an induced minor (Kuratowski / Jordan curve embedding) $\implies$ unconditional **$O(\sqrt{m + n})$** balanced vertex separator with zero $L$!
  - **$d \ge 3$ (Spalding-Jamieson & Stock `arXiv:2612.05392`, ZERO nesting height $L$):** Fetch/verify the exact nesting-free construction of `arXiv:2612.05392` ($O(\sqrt{d}\, m^{1/d} n^{1-2/d})$ for ALL $d \ge 2$, removing $L$ completely!) before formalizing `MixedBallSphere.lean` — zero compromises!

---

## Verification Gate (Before Final Push)
1. Merge `dsc-induced-minors`, `dsc-minor-genus`, `dsc-geometric` cleanly into `directed-spectral-cuts`.
2. Run `lake build MachineTests.PublicDirectedSpectral MachineTests.PublicBlockFlow MachineTests.PublicMaxFlow` (exit code 0).
3. Audit every public theorem:
   - `#print axioms` shows ONLY `[propext, Classical.choice, Quot.sound]`.
   - `#machine_check` reports `(standard axioms only)`.
   - Zero `sorry`, `admit`, `axiom`, `native_decide`, `maxHeartbeats 0`, `implemented_by`, `@[extern`, `unsafe`, `csimp`.
   - `git diff 011c218a -- Formalgo/AlgoFramework/Engine Formalgo/AlgoFramework/MachineKit` is empty.
   - Zero assumed intermediate hypotheses (`HasMinorClosedCostWeightedSeparator`, `HasHereditaryLineAvgDistortion`, external density axioms, etc.) in any public theorem.
4. Push verified commits to `origin-slop/directed-spectral-cuts`.
