# Directed Spectral Cuts & General Multicommodity Flow on the Word RAM — Theory & Reduction Reference

This document records the complete, vetted mathematical definitions, reductions, exact constants,
sign conventions, and word-RAM bit/scale budgets for formalizing *Almost-Linear Time Convex Flows
and Directed Spectral Cuts* on top of our **near-linear** word-RAM block-convex flow suite
(`Formalgo/Algorithms/BlockConvexFlow/WordApplications.lean`) and exact integral maximum flow
(`Formalgo/Algorithms/MaxFlow/Statement.lean`).

Replacing an almost-linear $O(m^{1+o(1)}/\varepsilon^2)$ oracle with our near-linear
$\tilde O((n+m)/\sqrt{\varepsilon})$ word-RAM solvers eliminates the $m^{o(1)}$ factor completely,
yielding **genuine near-linear $\tilde O((n+m)/\varepsilon^7)$** for $\gamma_\kappa$ and
**$\tilde O(n+m)$** for balanced directed spectral cuts on $O(\log m)$-bit words.

---

## 0. Conventions (Lean `BlockFlow` Alignment)

- **Digraph incidence (`BlockFlow.Core.Graph`):** For `G : Digraph n m` with `tail head : Fin m → Fin n`,
  $$\operatorname{inflow}_G(f, v) := \sum_{e:\,\text{head } e = v} f(e) - \sum_{e:\,\text{tail } e = v} f(e).$$
  Hence for an $s \to t$ unit flow of value $d$, $\operatorname{inflow}(f, s) = -d$ and $\operatorname{inflow}(f, t) = +d$.
- **Lagrangian dual (`BlockFlow.Ipm.Certificate.dual`):** For a block-convex problem $I$ with box $[\ell, u]$ and demands $b$:
  $$\operatorname{dual}_I(p) = \inf_{h \in [\ell, u]} \Bigl(I.\text{objective}(h) + \sum_v p(v)\bigl(b(v) - \operatorname{inflow}_G(h, v)\bigr)\Bigr).$$
  Because $\sum_v p(v)(-\operatorname{inflow}_G(h, v)) = \sum_{a = (s \to t)} (p(s) - p(t)) h(a)$, the linear edge term in `Certificate.dual` has **positive sign $(p_{\text{tail}} - p_{\text{head}}) h_a$**.
- **Word-RAM machine model:** `tdWordRAM [.less, .add, .sub, .mul, .div]`, uniform `TDAlgorithm` per risk exponent `a : ℕ`, logarithmic word size `program.wordSize t ≤ B * logScale t.input`, fair bits `Fin (bits.eval x) → Fin 2`, failure probability `≤ 1 / (PublicInput.R x)^a`.
- **Available near-linear word-RAM primitives:**
  - `tCirc` (`AcceptsDual`): algebraic-circuit block-convex flow, `(1 + ε) · dual + δ`, time $\tilde O((n + m k^2(k^2+s) + K(k+s))\cdot D / \sqrt{\varepsilon})$ with $\log(1/\delta)$ dependence. Note `Circuit.Gate` has `.input, .constant (≥0), .add, .mul, .div` (no subtraction gate; all constants share one grid denominator $U$).
  - `tSquareOverLinearDual` (`AcceptsDual`): exposed directly from `Direct/SqOverLin.lean`'s `sqProvider_exists` + `tCore`, giving dual vertex potentials `y.price`.
  - `tHigh`: purely relative `(1 + ε)OPT` high-power flow ($\delta = 0$).
  - `maximumFlowInNearLinearTime`: exact integral directed max-flow + min-cut in $\tilde O(m)$ word-RAM time.

---

## 1. Real-Valued Optimization Problem & Bridge to Formalized Eigenvalue Bounds

### 1.1 Directed Cut Cost and Expansion
Given a digraph $G = (V, E)$ ($n = |V|, m = |E|$, parallel arcs allowed), positive vertex measure $\pi : V \to \mathbb{R}_{>0}$ ($\sum_v \pi(v) = 1$), and capacities $c : V \cup E \to (0, \infty]$ with $\min\{c(uv), c(v)\} < \infty$ for every $uv \in E$:
$$\operatorname{cut}_c(S) := \sum_{v \in \bar S} \min\bigl\{c(v),\, c(E(S, v))\bigr\}, \qquad \vec{\psi}_{\pi, c}(S) := \frac{\min\{\operatorname{cut}_c(S), \operatorname{cut}_c(\bar S)\}}{\min\{\pi(S), \pi(\bar S)\}}.$$
Define $\vec{\psi}(G, \pi, c) := \min_{\emptyset \ne S \subsetneq V} \vec{\psi}_{\pi, c}(S)$ and $\vec{\psi}_\alpha(G, \pi, c) := \min_{\pi(S), \pi(\bar S) \ge \alpha} \vec{\psi}_{\pi, c}(S)$ ($\alpha \in (0, 1/2]$).
- **Directed vertex expansion:** $c_V = \pi$, $c_E = \infty$.
- **Directed edge conductance:** $\pi_\omega(v) = d_\omega(v)/\operatorname{vol}_\omega(V)$, $c_E(e) = \omega(e)/\operatorname{vol}_\omega(V)$, $c_V = \infty$.
- **Bottleneck shadow graph $\Gamma_c$:** $b_c(v) := \min\{c(v), c(E(V, v))\}$, $H_c := \{v : c(v) < c(E(V, v))\}$, $M_{c/\pi} := \max_v b_c(v)/\pi(v)$, $\Gamma_c := (V, \{\{u, v\} : uv \in E, v \in H_c, u \ne v\})$.

### 1.2 $\kappa$-Balanced Reweighted Spectral Expansion $\gamma_\kappa(G, \pi, c)$
- **$c$-bounded circulations:**
  $$\mathcal{C}(G, c) := \Bigl\{x : E \to \mathbb{R}_{\ge 0} \;\Big|\; \forall v,\; \sum_{e \in \delta^+(v)} x(e) = \sum_{e \in \delta^-(v)} x(e) \le c(v),\;\; \forall e,\; x(e) \le c(e)\Bigr\}.$$
- **Embedding energy & $\kappa$-balance:** For $f : V \to \mathbb{R}^k$:
  $$\|f\|_\pi^2 := \sum_{v \in V} \pi(v)\|f(v)\|_2^2, \qquad \operatorname{cost}_c(f) := \max_{x \in \mathcal{C}(G, c)} \sum_{uv \in E} x(uv)\|f(u) - f(v)\|_2^2.$$
  $f$ is **$\kappa$-balanced** ($\kappa \in [1, \infty]$) iff $\sum_v \pi(v) f(v) = 0$, $\|f\|_\pi^2 = 1$, and $\forall v, \|f(v)\|_2^2 \le \kappa$.
- **Optimization value:** $\gamma_\kappa(G, \pi, c) := \inf\{\operatorname{cost}_c(f) : f : V \to \mathbb{R}^n \text{ is }\kappa\text{-balanced}\}$ (dimension-independent by Gram factorization).
- **Feasibility characterization:** $\gamma_\kappa(G, \pi, c) < \infty \iff n \ge 2 \text{ and } \max_v \pi(v) \le \frac{\kappa}{1 + \kappa}$.

### 1.3 Key Bridges to Cuts & Formalized Upper Bounds
1. **Cut relaxation (`gammaKappa_le_four_balancedExpansion`):** For $\alpha \in (0, 1/2]$, $\gamma_{1/\alpha}(G, \pi, c) \le 4 \vec{\psi}_\alpha(G, \pi, c)$.
2. **LP dual of $\operatorname{cost}_c(f)$ (`circCost_le_dualCost` / `dualCost_vertexCost_eq_two_inf_dualPair`):**
   $$\max_{x \in \mathcal{C}(G, c)} \sum_{uv} x(uv) \ell(uv) = \min\Bigl\{\langle c, y\rangle \;\Big|\; y \ge 0,\; y(a)=0\text{ if }c(a)=\infty,\; \ell(uv) \le y(v) + y(uv) + \phi(u) - \phi(v)\Bigr\}.$$
   On undirected `SimpleGraph` with $c_E = \infty$:
   $$\operatorname{cost}_c(f) = 2\min\Bigl\{\sum_v c(v) y(v) : y \ge 0,\; \forall u \sim v,\; \|f(u) - f(v)\|_2^2 \le y(u) + y(v)\Bigr\},$$
   matching `IsFeasibleDualPair` directly.
3. **Unbalanced reweighted eigenvalues (`gammaInfty_eq_two_lambda2Star`):** $\gamma_\infty(G, \pi) = 2\vec{\lambda}_2^{v*}(G, \pi)$, $\gamma_\infty(G, \pi_\omega, c_\omega) = 2\vec{\lambda}_2^{e*}(G, \omega)$, and on bidirected simple graphs $\gamma_\infty(G, \pi) = 2\lambda_2^*(\Gamma, \pi)$.
4. **Unbalanced-to-balanced spectral transfer (`gamma_balanced_le_two_of_hereditary_gammaInfty`):** On bidirected $\Gamma$, if $\gamma_\infty(\Gamma[U], \mu, c\mu/\pi) \le \lambda$ for all nonempty $U \subseteq V$ and probability measures $\mu \le 2\pi$ on $U$, then $\gamma_{5/3}(G, \pi, c) \le 2\lambda$. This transfers every hereditary $\lambda_2^*$ upper bound (forests, hereditary-separable sparse graphs, planar/bounded-genus, $K_h$-minor-free) directly to constant-fraction balanced vertex separators!
5. **Ball-entropy profile $\Xi_\pi(\Gamma)$ (`BallEntropy.lean`):**
   $$\Xi_\pi(\Gamma) := \inf_{r \ge 1} \frac{b_\pi^r(\Gamma) + (\frac{1}{2} + \ln 2)r}{H_r}, \qquad b_\pi^r(\Gamma) := \sum_{v \in V} \pi(v) \ln\frac{\pi(B_\Gamma(v, r))}{\pi(v)}.$$
   Satisfies $\Xi_\pi(\Gamma) \ge \frac{1}{2} + \ln 2 > 1$; $= \frac{1}{2} + \ln 2$ when $\Gamma$ is edgeless (directed edge conductance); $\le \ln(1 + \bar d_\Gamma) + \frac{1}{2} + \ln 2$ at $r = 1$; $\le \frac{3(1 + H(\pi))}{\ln(2 + H(\pi))} = O(\frac{\log n}{\log\log n})$ in general; and $\le \ln C + 3 D$ under polynomial ball growth $\pi(B_\Gamma(v, D)) \le C D^D \pi(v)$.

---

## 2. General $k$-Commodity Flow Without `start_pos`

### 2.1 $(s_i, t_i)$-Pair Minimum-Congestion Flow in Genuine $\tilde O(k(n+m)/\varepsilon)$ Time
For each commodity $i \in [k]$ with pair $(s_i, t_i)$ and demand $d_i > 0$:
1. **Forward/backward BFS pruning ($O(n+m)$ per commodity, reusing `KMultiBFS`):** Let $R_i$ be vertices reachable from $s_i$ and $B_i$ vertices that can reach $t_i$.
   - If $t_i \notin R_i$: certify infeasibility immediately via cut $R_i$ ($\delta^+(R_i) = \emptyset \implies -d_i = \sum_{v \in R_i} \operatorname{inflow}(f^{(i)}, v) = \sum_{e \in \delta^-(R_i)} f^{(i)}_e \ge 0$, contradiction).
   - Otherwise restrict to $E_i := \{e = (u, v) : u \in R_i \land v \in B_i\}$. Zeroing $E \setminus E_i$ on ANY feasible $g^{(i)}$ preserves exact flow conservation at every vertex (apply inflow sum on $W = R_i \setminus B_i$ with $\delta^+(W)=\emptyset$ and $W' = B_i \setminus R_i$ with $\delta^-(W')=\emptyset$) and never increases congestion!
2. **Equalized common-denominator interior starting flow (avoiding the $\operatorname{lcm}(|E_1|, \dots, |E_k|)$ trap):**
   - In `KMultiFlow.commStartFlow`, initialize `outAcc[t_i] := m - |E_i|` (instead of `0`) before the forward-BFS subtree sum. Since every edge on the forward tree path $s_i \leadsto t_i$ lies in $E_i$, the resulting integer flow $\tilde s^{(i)}$ satisfies $1 \le \tilde s^{(i)}_e \le 3m + 1$ on $E_i$ and has exact net inflow **$-m$ at $s_i$, $+m$ at $t_i$** for **every** commodity $i$.
   - Scaling by $d_i / (m U)$ uses a **single** factor $m$ in the grid denominator $U_h$ across all $k$ commodities.
3. **Constant-accuracy high-power reduction ($\varepsilon_{\text{high}} = 1/2$, eliminating the $1/\sqrt{\varepsilon}$ loss):**
   - For any $p \ge 1$ and any feasible flow $f$, $\operatorname{cong}(f) \le \Phi_p(f)^{1/p}$ where $\Phi_p(f) = \sum_{e=1}^m (\operatorname{load}_e(f) / c_e)^p$, while the optimal congestion satisfies $\Phi_p(f^*)^{1/p} \le m^{1/p}\operatorname{OPT}$.
   - Instead of calling the high-power solver `highSolverRegion` (`tHigh`) at relative accuracy $\varepsilon$, call it at **constant relative accuracy $\varepsilon_{\text{high}} = 1/2$** with exponent $p = \Theta(\varepsilon^{-1} \log m)$!
   - A $(3/2)$-approximate $\Phi_p$ minimizer satisfies
     $$\operatorname{cong}(f) \le \Phi_p(f)^{1/p} \le \bigl(\tfrac{3}{2} \Phi_p(f^*)\bigr)^{1/p} \le \bigl(\tfrac{3}{2} m\bigr)^{1/p} \operatorname{OPT}.$$
   - Choosing $p \ge \lceil \frac{2 \ln((3/2) m)}{\varepsilon} \rceil$ (for $\varepsilon \in (0, 1]$), Bernoulli's inequality / $\exp(x) \le 1 + \varepsilon$ gives $\bigl(\frac{3}{2} m\bigr)^{1/p} \le 1 + \varepsilon$ directly!
   - Since `tHigh` runs in $\tilde O(p \cdot |E_{\text{tot}}| / \sqrt{\varepsilon_{\text{high}}})$ and $\varepsilon_{\text{high}} = 1/2$ is a **constant**, the total word-RAM running time for `tKCommodity`, `tKCommodityPair`, and `tKMultiflow` improves from $\tilde O(k(n+m)/\varepsilon^{3/2})$ to genuine **$\tilde O(k(n+m)/\varepsilon)$** (pure multiplicative `(1 + ε)OPT`, $\delta = 0$)!

### 2.2 Arbitrary Multi-Source/Multi-Sink Demands $b^{(i)} \in \mathbb{Z}^V$ Without `start_pos`
For arbitrary $b^{(i)}$ with $\sum_v b^{(i)}_v = 0$ and $B_i := \sum_{b^{(i)}_v > 0} b^{(i)}_v \ge 1$:
1. **Per-commodity feasibility + integral flow $f_0$ via `maximumFlowInNearLinearTime`:**
   - Build auxiliary network $N_i$ on $V \cup \{s^*, t^*\}$ with arcs $(s^*, v)$ of cap $-b^{(i)}_v$ ($b^{(i)}_v < 0$), $(v, t^*)$ of cap $b^{(i)}_v$ ($b^{(i)}_v > 0$), and $e \in E$ of cap $B_i$.
   - Boost each max-flow call by $O(\log R)$ independent trials (stop on first `flag = 1`) so per-call failure is $\le R^{-(a+2)}$ even when $k \gg m$.
   - Max flow $= B_i \iff$ feasible. If $< B_i$, the min-cut $S$ yields $A = S \setminus \{s^*\}$ with $\delta^+_G(A) = \emptyset$ and $\sum_{v \in A} b^{(i)}_v < 0$ (exact infeasibility certificate). If $= B_i$, $f_0 := f|_{E}$ is an integral feasible $b^{(i)}$-flow in $\{0, \dots, B_i\}$.
2. **Exact Active Support via Unbounded Residual SCCs (no flow decomposition):**
   - Form $G_{f_0}$ with forward arc $(u, v)$ for every $e \in E$, and backward arc $(v, u)$ for every $e \in E$ with $f_0(e) > 0$.
   - Define $E_{\text{act}} := \{e = (u, v) \in E : u, v \text{ in the same SCC of } G_{f_0}\}$.
   - **Exactness:** If $e = (u, v) \notin E_{\text{act}}$ and $R_v$ is reachable from $v$ in $G_{f_0}$, then $u \notin R_v$, $\delta^+_G(R_v) = \emptyset$, and $f_0 = 0$ on $\delta^-_G(R_v)$, so for any feasible $g \ge 0$, $0 = \sum_{w \in R_v} \operatorname{inflow}(g - f_0, w) = \sum_{a \in \delta^-_G(R_v)} g_a \ge g_e \ge 0 \implies g_e = 0$.
3. **Explicit $O(n+m)$ interior start with uniform denominator $(2m+1)$:**
   - In each SCC $C$ of $G_{f_0}$, run forward/backward BFS trees from root $r_C$ and sum one closed walk $r_C \to u \xrightarrow{e} v \to r_C$ per $e \in E_{\text{act}}$ (forward $+1$, backward $-1$) via two subtree sums, getting circulation $h$ with $1 \le h(a) \le 2m+1$ when $f_0(a)=0$ and $-2m \le h(a) \le 2m+1$ when $f_0(a) \ge 1$.
   - Set $s^{(i)} := f_0 + \frac{1}{2m+1} h$. Then $\partial^\top s^{(i)} = b^{(i)}$ and $(2m+1) s^{(i)}(a) \in [1, (2m+1)(B_i+1)]$ on $E_{\text{act}}$.
   - Upper bound: any competing $g$ with $\operatorname{cong}(g) \le \operatorname{cong}(s)$ satisfies $g_{i,e} \le U \operatorname{cong}(s)$, so setting `upper` above $\max(\max s, U \operatorname{cong}(s))$ suffices without cycle decomposition.

---

## 3. Near-Linear Word-RAM Directed Spectral Rounding (`tSpectralRound`)

### 3.1 Near-Linear LP Dual Certificate via One `tCirc` Call at Constant Accuracy
**Why naive `tMinCostDual` fails near-linear time:** `MinCostData.shiftedCost` adds $C_{\text{shift}} = \sum \ell(uv) c_{\text{gate}}(uv) = \operatorname{poly}(n) \gg \operatorname{OPT}_\ell$, so achieving additive gap $\xi' = 1/\operatorname{poly}(n)$ from `(1 + ε_mc) · dual + δ_mc` would force $\varepsilon_{\text{mc}} = 1/\operatorname{poly}(n)$ and $\tilde O(m/\sqrt{\varepsilon_{\text{mc}}}) = \operatorname{poly}(n)$ time.

**Exact $\tilde O(n + m)$ replacement via ONE `tCirc` call at CONSTANT $\varepsilon_0 = 1/8$:**
1. **SCC & $G_{\text{gate}}$:** Decompose $G$ into topological SCCs $C_1, \dots, C_r$; let $E_{\text{in}}$ be intra-SCC arcs. If $E_{\text{in}} = \emptyset$ or $\ell \equiv 0$ on $E_{\text{in}}$, return $y \equiv 0$ and topological shift $\phi$.
   Otherwise build $G_{\text{gate}}$ (split each incident $v$ into $v^{\text{in}} \to v^{\text{out}}$) with capacities:
   $$c_{\text{gate}}(a) := \begin{cases} c(a) & \text{if } c(a) < \infty, \\ 5 \bar c & \text{if } c(a) = \infty, \end{cases} \qquad \bar c := \sum_{a:\, c(a) < \infty} c(a).$$
2. **Interior starting circulation ($O(m)$):** In each SCC of $G_{\text{gate}}$, forward/backward BFS trees + subtree sums give circulation $h(a) \in [1, 4m]$; scale to $z_0(a) := \frac{c_{\min}}{8m} h(a) \in (0, c_{\text{gate}}(a))$.
3. **One `tCirc` call at $\varepsilon_0 = \frac{1}{8}$:**
   - Group `0`: all arcs with $\ell(uv) > 0$, `coeff = ℓ_num(uv)` so `load(0) = ⟨ℓ, x⟩`.
   - Group `1` (dummy, same block `0`, `blockArity ≤ 2`): all zero-length arcs & gates, `coeff = 1`.
   - 5-gate circuit for block `0`: $F(x) := \frac{1}{\langle \ell, x \rangle + \gamma}$ with $\gamma := \delta > 0$ (`SafeAtZero = True`, formal degree $1$, convex, starting cost $\le 1/\delta \le U$).
   - Call `tCirc` with $\varepsilon_0 = 1/8$ and $\delta_0 := \frac{\varepsilon_0}{4(\bar c \ell_{\max} + \gamma)}$ ($\tilde O(n+m)$ time). Returns feasible circulation $z$ and prices $p$ with:
     $$\frac{1}{\langle \ell, z \rangle + \gamma} \le (1 + \varepsilon_0)\operatorname{dual}(p) + \delta_0 \le (1 + 2\varepsilon_0)\operatorname{dual}(p).$$
4. **Exact 1D Dual Extraction in $O(m \log m)$ time:**
   Let $h^* \in [0, c_{\text{gate}}]$ attain $\operatorname{dual}(p)$, $u^* := \langle \ell, h^* \rangle$, $\mu^* := (u^* + \gamma)^{-2} > 0$. By box optimality on every arc $a = (s \to t)$, $(\mu^* \ell_a - (p_s - p_t)) h^*_a = c_{\text{gate}}(a)\max\{\mu^* \ell_a - (p_s - p_t), 0\}$. Defining
   $$K(\tau) := \sum_{a = (s \to t)} c_{\text{gate}}(a) \max\bigl\{\ell_a - \tau(p_s - p_t),\, 0\bigr\},$$
   algebra gives $K(1/\mu^*) = (2 u^* + \gamma) - (u^* + \gamma)^2 \operatorname{dual}(p) \le \frac{1}{\operatorname{dual}(p)} - \gamma \le (1 + 2\varepsilon_0)(\langle \ell, z \rangle + \gamma) - \gamma$.
   Since $K(\tau)$ is piecewise-linear and non-decreasing past its largest breakpoint, its global minimum on $[0, \infty)$ is attained at one of the $\le m + 1$ breakpoints $B := \{0\} \cup \{\ell_a / (p_s - p_t) : \ell_a > 0,\, p_s - p_t > 0\}$. Sorting $B$ in $O(m \log m)$ finds the exact minimizer $\tau_{\text{opt}} \in B$ ($O(\log n)$-bit rational) with:
   $$K(\tau_{\text{opt}}) - \langle \ell, z \rangle \le 2\varepsilon_0(\operatorname{OPT}_\ell + \gamma).$$
   Set $\phi_0(v) := +\tau_{\text{opt}} p(v^{\text{out}})$ (positive sign in Lean's `inflow = in - out` convention) and $\tilde y(a) := \max\{\ell_a - \tau_{\text{opt}}(p_s - p_t), 0\}$.
5. **Zeroing infinite capacities & topological shift:** Every feasible circulation $z$ has $z_a \le \bar c$, so $c_{\text{gate}}(a) - z_a \ge 4\bar c$ on every $c(a) = \infty$ arc/gate. Hence
   $$4\bar c \sum_{a:\, c(a) = \infty} \tilde y(a) \le \sum_a (c_{\text{gate}}(a) - z_a)\tilde y(a) \le K(\tau_{\text{opt}}) - \langle \ell, z \rangle \le 2\varepsilon_0(\operatorname{OPT}_\ell + \gamma).$$
   Zeroing $\tilde y(a)$ on $c(a) = \infty$ and adding $\tilde y(a)$ to its finite partner in $\ell(uv) \le y(v) + y(uv) + \phi_0(u) - \phi_0(v)$ adds at most $2\bar c \cdot \frac{\varepsilon_0}{2\bar c}(\operatorname{OPT}_\ell + \gamma) = \varepsilon_0(\operatorname{OPT}_\ell + \gamma)$, yielding:
   $$\langle c, y \rangle \le (1 + 3\varepsilon_0)\operatorname{OPT}_\ell + 3\varepsilon_0\delta \le 2\operatorname{OPT}_\ell + \delta.$$
   Finally shift $\phi(u) := \phi_0(u) + K_{\text{top}}(r - i)$ for $u \in C_i$ ($K_{\text{top}} := \max_{uv} \max\{0, \ell(uv) + \phi_0(v) - \phi_0(u)\}$) to cover all inter-SCC arcs.

### 3.2 1D Balanced Threshold Cut & Ball-Entropy Rounding
- **1D sweep cut (`exists_balanced_sweep_cut`):** For nonzero centred $g : V \to \mathbb{R}$ ($F = \sum \pi |g|$, $Q = \sum \pi g^2$) and certificate $(y, \phi)$ for $|g(u) - g(v)|$, some prefix $S$ of $V$ sorted by $\phi + g$ or $\phi - g$ satisfies $\min\{\pi(S), \pi(\bar S)\} \ge \frac{F^2}{64 Q}$ and $\operatorname{cut}_c(S) \le \frac{4\langle c, y\rangle}{F} \min\{\pi(S), \pi(\bar S)\}$.
- **Rademacher moments & tails:** For $\xi \sim \operatorname{Unif}(\{\pm 1\}^k)$: $\mathbb{E}\langle\xi, a\rangle^2 = \|a\|_2^2$, $\mathbb{E}|\langle\xi, a\rangle| \ge \|a\|_2/\sqrt{3}$, $\mathbb{E}[(|\langle\xi, a\rangle| - \|a\|_2^2)_+] \le \frac{1}{2}\ln 3$, $\Pr[|\langle\xi, a\rangle| > t\|a\|_2] \le 2 e^{-t^2/2}$.
- **Ball-entropy telescoping inequality:** For any $\pi$-reversible kernels $K_\xi$ supported on $\Gamma$ (+ self-loops), $t := \mathbb{E}|\langle\xi, f(X_1) - f(X_0)\rangle|$ and $e := \mathbb{E}\|f(X_1) - f(X_0)\|_2^2$ satisfy $t^2 \le 4 e \cdot \Xi_\pi(\Gamma)$ ($r$-step walk, Gibbs/Donsker–Varadhan, $1 - \mu^i \le i(1 - \mu)$, telescoping $H(X_r | X_0) \le b_\pi^r(\Gamma)$).
- **Spectral rounding algorithm (`tSpectralRound`):** Normalize $f$ by a power-of-2 $N$ so $\|f\|_\pi^2 / N^2 \in [3/4, 5/4]$ (zero square roots). Repeat $\Theta(\log n)$ trials: sample $k$ fair bits $\xi \in \{\pm 1\}^k$, form exact rational $g(v) = \langle\xi, \tilde f(v)\rangle + \|\tilde f(v)\|_2^2 - \|\tilde f\|_\pi^2$, run §3.1 dual certificate (cost $\le 2 M_\xi + \delta$), sort by $\phi \pm g$ (`Engine/Library/MergeSort`), scan prefixes in $O(m)$ maintaining $\pi(S')$ and $\operatorname{cut}_c(S'), \operatorname{cut}_c(\bar S')$ (representing $c(a)=\infty$ as $\bar c + 1$, exact since $\min\{c(v), c(E(S,v))\} \le \bar c$). Each trial succeeds w.p. $\ge 1/4096$ (via $Z = F - Q/(64\kappa) - \langle c, y_g\rangle / (16\mu_C)$), giving w.h.p. in $\tilde O((n + m)k)$ time:
  $$\min\{\pi(S), \pi(\bar S)\} \ge \frac{1}{65536\,\kappa_{\text{eff}}}, \qquad \vec{\psi}_{\pi, c}(S) \le 896\sqrt{\operatorname{cost}_c(f / \|f\|_\pi) \cdot M_{c/\pi} \cdot \Xi_\pi(\Gamma_c)} + 64\,\delta.$$

---

## 4. Near-Linear Word-RAM Balanced Reweighted Spectral Solver (`tSpectralSolve`)

### 4.1 SDD Linear Solver via `tCirc` (`AcceptsDual`) + Iterative Refinement
To solve $M z = b$ where $M = \Pi + A_{x, d} = \operatorname{diag}(g) + L_w$ ($u^\top L_x u = \sum_{ab} x(ab)(u_a - u_b)^2$, $g_v = \pi(v) + \frac{\varepsilon_0}{\kappa} d(v) \ge \pi(v) > 0$, $w_e = x(e)/\sigma > 0$ on $E^+$, common denominator $D_M = m^{O(1)}$):
1. **Residual normalization:** Given iterate $z^{(t)}$, form $r^{(t)} = b - M z^{(t)}$. If $r^{(t)} = 0$, halt. Otherwise pick power-of-2 $S_r \in [\|r^{(t)}\|_\infty/2, \|r^{(t)}\|_\infty]$, set $\tilde r = r^{(t)}/S_r$ ($\|\tilde r\|_\infty \in [1, 2]$), and snap to grid step $\eta_r := \frac{1}{100\sqrt{n\Lambda_{\max}/g_{\min}}}$ ($\Lambda_{\max} = g_{\max} + 2m w_{\max}$). Then $\frac{9}{16\Lambda_{\max}} \le \|\tilde\Delta^*_{\text{grid}}\|_M^2 \le \frac{4n}{g_{\min}}$ always.
2. **Bidirected 4-gate `CircData` instance (avoiding subtraction & reciprocal LCM):**
   - Vertices $V \cup \{\star\}$, demands $\tilde r_{\text{grid}}(v)$ on $V$, $-\sum_v \tilde r_{\text{grid}}(v)$ on $\star$.
   - Opposite arcs $e_v^\pm = (\star \leftrightarrow v)$ (conductance $g_v$) and $e^\pm = (u \leftrightarrow v)$ (conductance $w_e$), all on $[0, M_{\text{box}}]$.
   - Per arc $a$, 4-gate `.div` circuit: `g0 = input 0`, `g1 = mul 0 0`, `g2 = constant (2 w_a)` (exact denominator $D_M$), `g3 = div 1 2` $= f_a^2/(2 w_a)$ (`SafeAtZero = True`, formal degree $\le 3$).
   - Explicit $O(m)$ interior start $f_0$: route $\tilde r_{\text{grid}}$ on grounded star arcs + $1$ on every 2-cycle $\implies f_0(a) \in [1, 3]$, cost $K_0 \le \frac{5n}{g_{\min}} + \frac{m}{w_{\min}}$.
   - Box bound $M_{\text{box}} := \max(12, \lceil \sqrt{4(K_0 + 1) w_{\max}^{\text{all}}} \rceil) = \operatorname{poly}(m)$ guarantees non-binding dual: $\operatorname{dual}(p) = \frac{1}{2}\|\tilde\Delta^*_{\text{grid}}\|_M^2 - \frac{1}{2}\|\tilde p - \tilde\Delta^*_{\text{grid}}\|_M^2$ ($\tilde p_v = p_v - p_\star$).
3. **One `tCirc` call at $\varepsilon_q = \frac{1}{16}$, $\delta_q = \frac{1}{32\Lambda_{\max}}$:** Gives $\|\tilde p - \tilde\Delta^*_{\text{grid}}\|_M \le \frac{1}{2}\|\tilde\Delta^*_{\text{grid}}\|_M$. Updating $z^{(t+1)} := \operatorname{round}_{\delta_{\text{grid}}}(z^{(t)} + S_r \tilde p)$ contracts $\|z^{(t+1)} - z^*\|_M \le \frac{3}{5}\|z^{(t)} - z^*\|_M + \delta_{\text{round}}$ in $O(\log(m/\delta_{\text{vec}}))$ steps and **$\tilde O(m \log(1/\delta_{\text{vec}}))$ total word-RAM time**.

### 4.2 Quadratic-Over-Linear Oracle via Path-Subdivided `tSquareOverLinearDual`
- **Path subdivision of $G_{\text{res}}$:** Subdivide each arc $a \in E(G_{\text{res}})$ with $d_a = |\varphi^{-1}(a)| \ge 1$ into a series path $a_1, \dots, a_{d_a}$ with demand-0 internal vertices and bounds $[\ell_a, u_a]$ (size $O(k(n+m))$). Put all uncosted resource arcs ($t_0 s_0$, gates $v^{\text{in}} v^{\text{out}}$, $v t_d$, $t_d s_d$) into ONE dummy group in block `0` (`blockArity ≤ 3`).
- **Exact dual preservation:** Any feasible circulation $\tilde g$ on original $G_{\text{res}}$ lifts to a feasible circulation $\tilde g^{\text{sub}}$ on $G_{\text{res}}^{\text{sub}}$ (internal vertex potentials telescope around every cycle), so `Certificate.dual(p, q^{\text{sub}})` is bounded above by the exact Lagrangian dual $\sum p_v b_v - \frac{1}{2}\sum w_e \tilde g_{\varphi(e)} \max\{0, p_u - p_v\}^2$ once box $M$ is non-binding.
- **Exact `SqOverLinData.Valid` parameters:**
  - Block cost: $\frac{f_e^2}{2 w_e g_a} = \frac{((U/U)(f_e - 0))^2}{(2 w_e U / U)(g_a - \ell_a) + (2 w_e \ell_a U)/U}$ (`c_num = U`, `c_den = 2 w_e U`, `offset = 2 w_e ℓ_a U`, exact).
  - Exact integer interior start $g_0$ on $G_{\text{gate}}$ ($D_{\text{gate}} = 8 m_{\text{gate}} \lceil 2/\theta \rceil$) & $G_{\text{star}}$ ($D_{\text{star}} = 2n \lceil 2/\theta \rceil$), half-integer $K_0 + 1/2$ on $G_{\text{fix}}$, and integer $f_0 \in [1, S_H + 1]$ on $H$.
  - $U = \operatorname{poly}(n)$ multiple of $\operatorname{lcm}(2 D_w, 4\varepsilon_{0,\text{den}})$ above $\max(M, \max u_a, \max |b_v|, \max 2 w_e \ell_a, \lceil K_0 \rceil, \lceil 64/\varepsilon_0 \rceil)$, `eps = (ε_0/4) U`, `delta = 1`.
  - Cost per QOL call: $\tilde O(m' / \sqrt{\varepsilon_1}) = \tilde O((n+m)/\varepsilon_0^{5/2})$.

### 4.3 MMWU Regret Without Golden–Thompson
For symmetric $A, B$, $g(t) = \operatorname{Tr}(\exp(A + t B))$, $h(t) = \ln g(t)$:
1. Power-series differentiation + cyclicity of trace + Mathlib's `Matrix.IsHermitian.spectral_theorem` on $A = U \operatorname{diag}(\lambda) U^\top$ ($\tilde B = U^\top B U$):
   $$g'(0) = \operatorname{Tr}(\exp(A) B), \qquad g''(0) = \sum_{i,j} \tilde B_{ij}^2 \, \psi(\lambda_i, \lambda_j), \qquad \psi(x, y) := \frac{e^x - e^y}{x - y}.$$
2. Elementary inequality $\frac{e^x - e^y}{x - y} \le \frac{e^x + e^y}{2}$ ($\iff (u-2)e^u + u + 2 = \sum_{m \ge 3} \frac{m-2}{m!} u^m \ge 0$ for $u = |x-y| \ge 0$) gives $g''(0) \le \operatorname{Tr}(\exp(A) B^2)$, hence $h''(t) \le \|B\|_{\text{op}}^2$.
3. Taylor's theorem gives $h(1) \le h(0) + h'(0) + \frac{1}{2}\|B\|_{\text{op}}^2$. Telescoping over $T = \lceil 32 \ln n / \varepsilon_0^2 \rceil$ rounds with $\eta = \varepsilon_0/4$, $\|M_t\|_{\text{op}} \le 1$:
   $$\frac{1}{T}\sum_{t=1}^T \langle M_t, Q_t \rangle \le \lambda_{\min}\!\left(\frac{1}{T}\sum_{t=1}^T M_t\right) + \frac{\eta}{2} + \frac{\ln n}{\eta T} \le \Bigl(\frac{1}{2} + \frac{1}{4}\varepsilon_0\Bigr) + \frac{1}{8}\varepsilon_0 + \frac{1}{8}\varepsilon_0 = \frac{1}{2} + \frac{1}{2}\varepsilon_0 < \frac{1}{2} + \frac{5}{8}\varepsilon_0.$$

### 4.4 Finite-Precision Matrix-Exponential Sketching (Zero $\sqrt{\Pi}$)
- Conjugate into $\Pi$-space: $\mathcal{P} = I - \mathbf{1}\pi^\top$, $\mathcal{M}_s = I - (\Pi + A_s)^{-1}\Pi$, $\tilde{\mathcal{M}}_s = \mathcal{P}\mathcal{M}_s\mathcal{P}$ (100% rational).
- Approximate $\pi(v)^{-1/2}$ once at startup to $q_v \in (1 \pm \delta_{\text{sqrt}})\pi(v)^{-1/2}$ by $O(\log n)$ Newton steps; start at $Y^{(0)} = \mathcal{P}(\operatorname{diag}(q) G)$ for Rademacher $G \in \{\pm 1\}^{V \times k}$.
- PSD shift $C_t = \frac{\eta}{2}\sum_{s < t} (P_U - \tilde M_s) \succeq 0$ with $0 \preceq C_t \preceq R_t P_U$, $R_t = O(\varepsilon_0^{-1}\log n)$, $b = \max(1, \lceil R_t \rceil)$, Taylor degree $d_{\text{Tay}} = O(\log n)$, rescaling the $V \times k$ matrix by ONE common power of 2 after each segment so $\Pi$-Frobenius norm $\in [1/2, 2]$ and snapping to dyadic grid.
- Paley–Zygmund + Chernoff guarantees $\|v^\top G\|_2^2 \ge k/48$ on top eigenvector $v$ w.h.p., so $\delta_{\text{seg}} = \frac{\zeta}{1000 b \sqrt{n}}$ gives $|\langle H_{x,d}, \hat F_t\rangle - \langle H_{x,d}, X_t\rangle| \le 4\zeta$ simultaneously for all $(x, d) \in \mathcal{D}$.
- **Total `tSpectralSolve` runtime:** $\tilde O((n + m) / \varepsilon^7)$ ($\tilde O(n + m)$ at $\varepsilon = 1/2$ for `tDirectedSpectralCut`).

### 4.5 Edge Cases (Handled Explicitly Up Front)
1. $n < 2$ or $\max_v \pi(v) > \frac{\kappa}{1 + \kappa}$: immediate infeasibility ($\gamma_\kappa = \infty$).
2. $\kappa \ge 1/\min_v \pi(v)$: replace $\kappa$ by $\infty$.
3. $E_{\text{in}} = \emptyset$: return exact 2-bin/3-bin zero-energy balanced embedding in $O(n)$ time (skip MMWU).
4. In `tDirectedSpectralCut`, choose $\delta_0, \delta_1$ below the minimum nonzero cut expansion $2 c_{\min}$ so $\vec{\psi} = 0 \implies \vec{\psi}_{\pi, c}(S) = 0$ exactly.

---

## 5. Special Graph Classes (`SpecialClasses.lean` & `WordApplications.lean`)

All results in this section are completely formalized in
`Formalgo/Algorithms/DirectedSpectralCuts/Math/SpecialClasses.lean` and lifted to
`tDirectedSpectralCut` in `Formalgo/Algorithms/DirectedSpectralCuts/WordApplications.lean`.

### 5.1 Generic Upper Bounds on the Ball-Entropy Profile $\Xi_\pi(\Gamma)$
For any probability measure $\pi$ on `Fin n` and simple graph $\Gamma$ (`BallEntropy.lean`, `SpecialClasses.lean`):
1. **Edgeless shadow graph / directed edge conductance (`ballEntropyProfile_edgeless`):**
   $\Gamma = \bot \implies \Xi_\pi(\Gamma) = \frac{1}{2} + \ln 2$.
2. **Weighted average degree (`ballEntropyProfile_le_log_avgDeg`):**
   $\Xi_\pi(\Gamma) \le \frac{1}{2} + \ln 2 + \ln\bigl(1 + \sum_v \pi(v)\deg_\Gamma(v)\bigr)$.
3. **Uniform edge-density bound (`ballEntropyProfile_uniform_le_of_edgeBound`):**
   For uniform $\pi(v) = 1/n$ ($n \ge 2$) and $\sum_v \deg_\Gamma(v) \le 2 d n$ ($d \ge 0$),
   $\Xi_\pi(\Gamma) \le \frac{1}{2} + \ln 2 + \ln(1 + 2 d) \le 2 + \ln(1 + 2 d)$.
4. **Shannon entropy & universal uniform bound (`ballEntropyProfile_le_entropy`, `ballEntropyProfile_uniform_logLog`):**
   $\Xi_\pi(\Gamma) \le \frac{3(1 + H(\pi))}{\ln(2 + H(\pi))}$; for uniform $\pi$, $H(\pi) = \ln n$, giving
   $\Xi_\pi(\Gamma) \le \frac{3(1 + \ln n)}{\ln(2 + \ln n)}$ (`tDirectedSpectralCut_uniform_logLog_thm`).
5. **Polynomial ball growth (`ballEntropyProfile_le_polyGrowth`, `ballEntropyProfile_le_of_polyBallGrowth`):**
   If $\pi(B_\Gamma(v, D)) \le C D^D \pi(v)$ for all $v$ ($C \ge 1, D \ge 1$), then $\Xi_\pi(\Gamma) \le \ln C + 3 D$ (`tDirectedSpectralCut_polyBallGrowth_thm`).

### 5.2 Unconditional Vertex-Separator Bound for $\lambda_2^*(\Gamma, \mu)$
1. **Balanced separator test vector (`lambda2Star_le_of_balancedSeparator`):**
   Suppose $(A, Z, B)$ partitions $V$ with no edges between $A$ and $B$, $|Z| \le s$, $\mu(A), \mu(B) \ge \beta > 0$, and $\max_v \mu(v) \le M$.
   Define the 1D centred vector $g(v) = 1/\mu(A)$ on $A$, $-1/\mu(B)$ on $B$, and $0$ on $Z$, normalized by $\sqrt{N}$ where $N := \sum_v \mu(v) g(v)^2 = \frac{1}{\mu(A)} + \frac{1}{\mu(B)}$.
   Every edge of $\Gamma$ with $g(u) \ne g(v)$ must touch $Z$, and for $z \in Z$ and $v \notin Z$, $(g(z) - g(v))^2 = g(v)^2 \le \max(\mu(A)^{-2}, \mu(B)^{-2}) \le N / \beta$.
   Charging each such edge to its endpoint in $Z$ and using $\mu$-admissibility ($\sum_u w(u, z) \le \mu(z)$) yields
   $$\mathcal{E}_w(g / \sqrt{N}) \le \frac{1}{2 N} \cdot \frac{2 N}{\beta} \sum_{z \in Z} \mu(z) = \frac{\mu(Z)}{\beta} \le \frac{s}{\beta} M \implies \lambda_2^*(\Gamma, \mu) \le \frac{s}{\beta} M.$$
2. **Greedy component bipartition (`exists_partition_of_component_separator`):**
   If $Z \subseteq V$ has $\mu(Z) \le 1/6$ and every connected component $C$ of $\Gamma - Z$ has $\mu(C) \le 2/3$, then grouping components yields $(A, Z, B)$ with $\mu(A), \mu(B) \ge 1/6$:
   - If some component $C$ has $\mu(C) \ge 1/6$, take $A = C$ and $B = V \setminus (Z \cup C)$, giving $\mu(B) \ge 5/6 - 2/3 = 1/6$.
   - Otherwise every component has mass $< 1/6$; taking a minimum-cardinality family of components of total mass $\ge 1/6$ gives $\mu(A) \in [1/6, 1/3)$ and $\mu(B) > 5/6 - 1/3 = 1/2 \ge 1/6$.
3. **Unconditional `2/3`-component separator bound (`lambda2Star_le_of_componentSeparator`):**
   Combining the above with the universal bound $\lambda_2^*(\Gamma, \mu) \le 2$ (`lambda2Star_le_two`, since $\mathcal{E}_w(f) \le 2 \|f\|_\mu^2$ for every $\mu$-admissible $w$, and $\lambda_2^* = 0$ for $k = 1$):
   - If $\mu(Z) \le 1/6$: $\lambda_2^*(\Gamma, \mu) \le 6 s M \le 12 s M$.
   - If $\mu(Z) > 1/6$: then $1/6 < \mu(Z) \le s M$, so $\lambda_2^*(\Gamma, \mu) \le 2 < 12 s M$.
   Hence **unconditionally** (with no restriction on $\mu(Z)$), any size-$s$ `2/3`-component separator implies $\lambda_2^*(\Gamma, \mu) \le 12 s M$.

### 5.3 Concrete Graph Families
- **Forests and trees (`forest_sum_deg_le`, `forest_exists_centroid_separator`, `forest_lambda2Star_le`, `tDirectedSpectralCut_forest_thm`):**
  100% self-contained from `Γ.IsAcyclic` with zero external hypotheses.
  1. Extending $\Gamma \le T$ to a spanning tree $T$ of $K_n$ gives $\sum_v \deg_\Gamma(v) \le \sum_v \deg_T(v) = 2(n - 1) \le 2 n$, hence $\Xi_\pi(\Gamma) \le \frac{1}{2} + \ln 2 + \ln 3 < 8/3$ under uniform $\pi$.
  2. Minimizing the maximum branch mass $\max_w \mu(\text{branch}_T(z, w))$ over $z \in V$ yields a weighted centroid $z^*$ whose branches all have mass $\le 1/2$ (otherwise stepping across the unique incident edge $z^* \sim u$ into the heavy branch strictly reduces every branch mass: the $z^*$-side drops to $1 - M < 1/2$, while every other branch of $T - \{u\}$ is a proper subset of $\text{branch}_T(z^*, u)$ missing $u$ with $\mu(u) > 0$).
  3. Thus every induced subforest $\Gamma[U]$ has a $(1, 1/2)$-component separator, so $\lambda_2^*(\Gamma[U], \mu) \le 12 \|\mu\|_\infty \le 24/n$ for $\mu \le 2\pi$, giving a constant-fraction balanced vertex cut with expansion $\le 16 \cdot \text{cutExpansionConst} / \sqrt{n} + \text{cutExpansionConst} \cdot \delta$ and boundary size $O(\sqrt{n} + n\delta)$ in $\tilde O(n + m)$ time.
- **Hereditary-small-separator sparse graphs (`accepts_hereditarySeparator_sparse`, `tDirectedSpectralCut_hereditarySeparator_sparse_thm`):**
  Covers bounded-treewidth, outerplanar, and series-parallel graphs with zero external eigenvalue hypotheses: $\sum \deg \le 2 d n$ plus hereditary size-$s$ `2/3`-component separators gives $\lambda_2^*(\Gamma[U], \mu) \le 24 s / n$ and $\Xi_\pi(\Gamma) \le 2(1 + \ln(1 + 2d))$, yielding expansion $\le 14 \cdot \text{cutExpansionConst}\sqrt{s(1 + \ln(1 + 2d))/n} + \text{cutExpansionConst}\cdot \delta$.
- **Planar and bounded orientable genus $g$ graphs (`accepts_boundedGenus_separator`, `accepts_planar_separator`, `tDirectedSpectralCut_boundedGenus_thm`, `tDirectedSpectralCut_planar_thm`):**
  Euler's formula gives $\sum \deg \le 6 n + 12 g \le 18 n$ ($1 \le g \le n$), so $\Xi_\pi(\Gamma) \le \frac{1}{2} + \ln 2 + \ln 19 < 5$ (constant — no $\log n$ factor). Combined with any hereditary bound $\lambda_2^*(\Gamma[U], \mu) \le C_g g (2/n)$, `tDirectedSpectralCut` produces a constant-fraction balanced vertex separator of expansion $\le 7 \cdot \text{cutExpansionConst}\sqrt{C_g g / n} + \text{cutExpansionConst}\cdot \delta$ and boundary size $O(\sqrt{C_g g n} + n\delta)$ in $\tilde O(n + m)$ time, **without supplying $g$ to the algorithm**.
- **$K_h$-minor-free graphs (`accepts_minorFree_separator`, `accepts_minorFree_separator_simplified`, `tDirectedSpectralCut_minorFree_thm`):**
  Kostochka–Thomason edge density $\sum \deg \le 2 C_e h\sqrt{\ln h}\, n$ gives $\Xi_\pi(\Gamma) \le 2\bigl(1 + \ln(1 + 2 C_e h\sqrt{\ln h})\bigr) = O(\log h)$, and combining with a hereditary reweighted-eigenvalue bound $\lambda_2^*(\Gamma[U], \mu) \le C_\lambda h^2 \ln h \cdot (2/n)$ yields a constant-fraction balanced vertex separator of expansion $O(h \log h / \sqrt{n} + \delta)$ and boundary size $O(h \log h \sqrt{n} + n\delta)$ in $\tilde O(n + m)$ time, parameter-free.

---

## 6. Geometric Graph Classes, Minor-Free Eigenvalue Bounds, & Metric Part III Rounding

All results in this section are completely formalized (zero external axioms, zero `sorry`, zero
hidden dimension-dependent constants) across the pure-math modules under
`Formalgo/Algorithms/DirectedSpectralCuts/Math/` and lifted to the word-RAM solvers in
`Formalgo/Algorithms/DirectedSpectralCuts/WordApplications.lean`.

### 6.1 Minor-Closed & $K_h$-Minor-Free Reweighted Eigenvalue Bounds (`MinorFreeEigen.lean`)
- **From cost-weighted separators to $\lambda_2^*$ (`lambda2Star_le_of_minorClosed_costWeightedSeparator`, `lambda2Star_le_minorFree_of_costWeightedSeparator`):**
  For any simple graph $\Gamma$ whose contraction quotients / minors satisfy a cost-weighted
  separator bound (`HasMinorClosedCostWeightedSeparator Γ C_sep`, where every weighted minor admits
  a $2/3$-component separator $Z$ with $\sum_{z \in Z} \gamma(z) \le C_{\text{sep}}\|\gamma\|_2$),
  multiway separator decomposition (`multiway_separator_of_costWeighted`), symmetric summation by
  parts (`sum_by_parts_symm`), and harmonic-variation entropy control
  (`harmonic_variation_entropy_bound`) prove completely from scratch that
  $$\lambda_2^*(\Gamma, \pi) \le C_{\text{abs}} \cdot C_{\text{sep}}^2 \ln(2 + C_{\text{sep}}) \cdot \|\pi\|_\infty$$
  (in particular $\lambda_2^*(\Gamma, \pi) \le O(h^2 \ln h)\cdot \|\pi\|_\infty$ when $C_{\text{sep}} = O(h)$, without assuming a separate eigenvalue axiom).
- **Word-RAM lift (`accepts_minorFree_of_costWeightedSeparator`, `accepts_planar_of_costWeightedSeparator`, `accepts_boundedGenus_of_costWeightedSeparator`):**
  Combining this hereditary $\lambda_2^*$ bound with Euler's formula (for planar and bounded-genus graphs) or Kostochka–Thomason edge density (for $K_h$-minor-free graphs) gives constant-fraction balanced vertex separators of boundary size $O(C_p\sqrt{\log(2 + C_p) n} + n\delta)$ (planar), $O(C_g\sqrt{g\log(2 + C_g\sqrt{g}) n} + n\delta)$ (genus $g$), and $O(h\log h\sqrt{n} + n\delta)$ ($K_h$-minor-free) directly from `tDirectedSpectralCut` and `tUnifiedVertexCut`, with zero external eigenvalue hypotheses.

### 6.2 Stereographic Projection, Douady–Earle Centering, and Radial-Cone Cap Packing (`MobiusCentering.lean`)
- **Inverse stereographic projection** $\sigma : \mathbb{R}^d \to S^d \subset \mathbb{R}^{d+1}$ sends every Euclidean ball $B(c_v, r_v)$ (resp. sphere $\partial B(c_v, r_v)$) to a closed spherical cap $C_v = \{q \in S^d : \|q - a_v\|_2 \le \rho_v\}$ (resp. cap boundary).
- **Conformal Möbius involution** $M_x(q) := \frac{1 - \|x\|^2}{\|q - x\|^2}(q - x) - x$ ($\|x\| < 1$) maps $S^d \to S^d$ bijectively ($M_{-x} \circ M_x = \mathrm{id}$) and maps caps to caps preserving intersections and fractional ply.
- **Douady–Earle centering:** Minimizing $E(x) := \sum_v \mu(v) \ln\frac{\|a_v - x\|^2}{1 - \|x\|^2}$ on $B^{d+1}(0, 1)$ (coercive whenever $\max_q \mu(\{v : a_v = q\}) < 1/2$, with $\nabla E(x) = -\frac{2}{1 - \|x\|^2} \sum_v \mu(v) M_x(a_v)$) produces an interior minimizer with $\sum_v \mu(v) M_{x^*}(a_v) = 0$ (and arbitrary $\varepsilon$-centering when $\max \mu \le 1/2$).
- **Radial-cone ball packing (zero hidden $d$-dependence):** For caps $\{C'_v\}$ on $S^d$ with pointwise fractional ply $\sum_{q \in C'_v} w_v \le P$, packing $\lfloor 1/(4s_v)\rfloor$ disjoint Euclidean balls of radius $s_v = \min(\rho'_v, 1)/8$ along the ray $[\frac{1}{2}, 1] \cdot a'_v$ inside the unit ball $B^{d+1}(0, 1)$ cancels $\operatorname{vol}(B^{d+1}(0, 1))$ identically and yields
  $$\sum_{v \in V} w_v (\rho'_v)^d \le 32 \cdot 32^d \cdot P \qquad \Bigl(\text{so } \bigl(32 \cdot 32^d\bigr)^{2/d} \le 32768 \text{ for all } d \ge 2\Bigr).$$

### 6.3 Ball Graphs, Sphere Graphs, Mixed Ball–Sphere Graphs, and $k$-NN Graphs (`BallGraphs.lean`, `KNNGraphs.lean`, `BallGraphGaussianSep.lean`, `MixedSphereGraphs.lean`, `MixedSphereSeparators.lean`)
- **Bounded-$p$-ply ball & kissing-sphere ($p = 1$) graphs ($d \ge 2$, `BallGraphs.lean`):** Volume packing gives $\sum_v \deg_\Gamma(v) \le 2 p \cdot 3^d n \implies \Xi_\pi(\Gamma) \le 2 + \ln(1 + 2p) + d \ln 3$. Douady–Earle + radial-cone packing + Hölder gives $\lambda_2^*(\Gamma, \mu) \le C_{\text{abs}} (p M)^{2/d}$ (**zero $d$-dependence!**), yielding explicit $O\bigl(\sqrt{d + \ln(1 + 2p)}\, p^{1/d} n^{1 - 1/d}\bigr)$ balanced separators from `tDirectedSpectralCut` (`tDirectedSpectralCut_plyBallGraph_thm`, and $O(\sqrt{d}\, n^{1 - 1/d})$ for kissing spheres via `tDirectedSpectralCut_kissingSphereGraph_thm`).
- **$k$-NN graphs ($d \ge 2$, `KNNGraphs.lean`):** $\sum_v \deg_\Gamma(v) \le 2kn \implies \Xi_\pi(\Gamma) \le 2 + \ln(1 + 2k)$ (zero $d$-dependence). Cone packing via a maximal $1/2$-separated net on $S^{d-1}$ ($\le 5^d$ cones, each containing $\le k + 1$ vertices) reduces every $k$-NN graph to a $(2 \cdot 5^d (k + 1))$-ply ball graph. Raising $5^d$ to $2/d$ yields $25$, so $\lambda_2^*(\Gamma[U], \mu) \le C_{\text{abs}} ((k + 1) M)^{2/d}$ and `tDirectedSpectralCut` (`tDirectedSpectralCut_knnGraph_thm`) finds $O\bigl(\sqrt{1 + \ln(1 + 2k)}\, (k + 1)^{1/d} n^{1 - 1/d}\bigr)$ balanced separators (**zero $d$-dependence!**).
- **Arbitrary / sparse ball graphs (NO ply bound, `BallGraphs.lean`, `BallGraphGaussianSep.lean`):** At every $q \in \mathbb{R}^d$, $\{v : q \in B_v\}$ is a clique, giving pointwise fractional ply $\le 1$ with weights $w_v = (\deg_\Gamma(v) + 1)^{-1}$, hence $\sum_v \frac{(\rho'_v)^d}{\deg_\Gamma(v) + 1} \le 32 \cdot 32^d$:
  1. **All $d \ge 2$, zero $d$-dependence:** With vertex costs $c(v) = (\deg_\Gamma(v) + 1)^{-2/d}$, $\gamma_{5/3}(\Gamma, \pi_{\text{unif}}, c) \le C_{\text{abs}} n^{1 - 2/d}$.
  2. **$d \ge 4$, zero $d$-dependence (blind `tDirectedSpectralCut`):** Hölder + Jensen ($\frac{2}{d-2} \le 1$) gives hereditary $\lambda_2^*(\Gamma, \mu) \le C_{\text{abs}} \bigl(M \sum_v \mu(v)(\deg_\Gamma(v) + 1)\bigr)^{2/d}$, yielding $O\bigl(\sqrt{1 + \ln(1 + 2m/n)}\, (2m + n)^{1/d} n^{1 - 2/d}\bigr)$ balanced separators with zero $d$-dependence (`tDirectedSpectralCut_ballGraph_thm`).
  3. **All $d \ge 2$, exact $O(\sqrt{d})$ balanced separator (`BallGraphGaussianSep.lean`):** 3-term Hölder ($\frac{1}{d} + \frac{1}{d} + \frac{d-2}{d} = 1$) bounds $\sum_v \rho'_v \le 64 L^{1/d}(2m + n)^{1/d} n^{1 - 2/d}$; cutting by a Gaussian great sphere $g \sim \mathcal{N}(0, I_{d+1})$ gives $\Pr[v \in Z_g] \le 4\sqrt{d}\,\rho'_v$ and $\mathbb{E}[\mu(H_g^+)\mu(H_g^-)] \ge \frac{1}{2\pi}$, yielding a $\frac{2}{3}$-component vertex separator of size $O\bigl(\sqrt{d}\, L^{1/d} (2m + n)^{1/d} n^{1 - 2/d}\bigr)$ ($L = 1$ for ball graphs).
- **Sphere & mixed ball–sphere graphs (NO ply bound, `MixedSphereGraphs.lean`, `MixedSphereSeparators.lean`):**
  - If the strict nesting poset ($u \prec v \iff v \in \mathcal{S} \land B_u \subset \operatorname{int}(B_v)$) has height $\le L$, Mirsky's theorem partitions $\{v : q \in B_v\}$ into $\le L$ antichain cliques, giving fractional ply $\le L$, all three ball-graph bounds scaled by $L^{2/d}$ / $L^{1/d}$, the optimal Gaussian separator (`mixedBallSphere_nested_hasComponentSeparator_optimal`), and the word-RAM lift `tDirectedSpectralCut_mixedBallSphere_nested_thm`.
  - Unconditionally (arbitrary nesting height, $d \ge 2$, `MixedSphereSeparators.lean`), combining high-degree truncation, Jordan sphere separation ($N_\Gamma[v]$ separates $\operatorname{In}(v)$ from $\operatorname{Out}(v)$), geometric-growth chain peeling (`mixedBallSphere_unconditional_peeling_sep`), and Mirsky's theorem yields a $\frac{2}{3}$-component separator (`mixedBallSphere_unconditional_hasComponentSeparator`, `sphereGraph_unconditional_hasComponentSeparator`) of size $O\bigl(d^{\frac{d}{2(d+1)}} m^{\frac{2}{d+1}} n^{\frac{d - 3}{d+1}} (\ln n)^{\frac{1}{d+1}}\bigr)$ (sub-$\sqrt{d}$).

### 6.4 Metric Part III Rounding, Induced-Minor / Degree-Power Separators, & Exact Obstructions (`LineEmbeddingTransfer.lean`, `MetricRounding.lean`, `InducedMinorSeparators.lean`, `RoundingObstructions.lean`)
- **Unified metric Part III rounding (`MetricRounding.lean`):** Given $(\Gamma, \pi, f, \ell)$ with $\|f\|_\pi^2 \in [\frac{3}{4}, \frac{5}{4}]$, $\max_v \|f(v)\|_2^2 \le \kappa$, $\|f(u) - f(v)\|_2 \le (\ell(u) + \ell(v))/2$, and $L = \sum_v \ell(v)$:
  1. **Heavy-ball elimination (random-source Dijkstra):** If any set $K$ has $\pi(K) \ge \frac{1}{2}$ and $d_\ell$-diameter $\le \frac{1}{8}$, sampling $v_0 \sim \pi$ and sweeping $h(v) = d_\ell(v_0, v)$ finds a $(1 - \frac{1}{8\kappa})$-component separator of size $\le 8 L$ w.p. $\ge \frac{1}{2}$.
  2. **Quantile-gap sweep:** If $\pi(B_\ell(v_0, a)) \ge \alpha$ and $\pi(\{d_\ell(v_0, \cdot) \ge b\}) \ge \alpha$, sweeping $d_\ell(v_0, \cdot)$ gives a $(1 - \alpha)$-component separator of size $\le L / (b - a)$.
  3. **Vertex-weighted ball-growing:** If no radius-$\frac{1}{8}$ ball has $\pi$-mass $\ge \frac{1}{2}$, iteratively carving minimum boundary-to-absorbed-volume balls gives a $\frac{1}{2}$-component separator of size $\le 16 \Lambda_{\text{vol}} L \le 16 \ln(n + 1) L$ ($O(d_{\text{doub}} L)$ on doubling metrics).
  4. **Padded-decomposition bridge & generic parameter (`unifiedRoundingParam`):** Combining heavy-ball elimination with any $\beta$-padded vertex decomposition at diameter $\frac{1}{8}$ immediately yields a $(1 - \frac{1}{8\kappa})$-component separator of size $\le 8 \max(1, \beta) L$, alongside a unified bound taking the minimum over ball-growing, Rademacher projection, and padded-decomposition rounding.
- **Line-embedding transfer & word-RAM spectral separator pipelines (`LineEmbeddingTransfer.lean`, `InducedMinorSeparators.lean`):**
  1. **Inverse-degree average-distortion line-embedding classes (`tSpectralSolve_invDeg_lineAvgDistortion_thm`):** Whenever every connected induced subgraph admits a 1-Lipschitz line embedding of average distortion $\le D$ against inverse-degree vertex lengths (`invDegCost n Γ`), `gamma_balanced_invDeg_of_lineAvgDistortion` and `hereditary_lineAvgDistortion_dualLength_and_sep` lift the $\tilde O((n + m)/\varepsilon^7)$ embedding returned by `tSpectralSolve` at `κ = 5/3` to dual vertex lengths $\ell$ with $\sum_v \ell(v) \le L_{\text{ub}} = O\bigl((D h / c_0 + \sqrt{\delta / n})\sqrt{\sum_v (\deg_\Gamma(v) + 1)}\bigr)$ and simultaneous unified, $O(\log n)$ ball-growing, Rademacher, and padded-decomposition balanced component separators.
  2. **All-dimension ball-graph degree-power separators (`tSpectralSolve_ballGraph_degPow_approx_thm`, `tSpectralSolve_ballGraph_degPow_thm`):** For ALL $d \ge 2$ (including $d = 2$ disk graphs and $d = 3$ 3D ball graphs, with zero $d$-dependence!) and any factor-2 rational approximation $c_V(v) \in [(\deg_\Gamma(v) + 1)^{-2/d},\, 2(\deg_\Gamma(v) + 1)^{-2/d}]$, `tSpectralSolve` at `κ = 5/3` returns an embedding admitting dual vertex lengths with $\sum_v \ell(v) \le (4096\, n^{1 - 2/d} + 2\sqrt{\delta}\, n^{1/2 - 1/d})(\sum_v (\deg_\Gamma(v) + 1))^{1/d}$ and all four balanced component separator guarantees.
- **Exact weighted-tree distortion & star-graph rounding obstructions (`RoundingObstructions.lean`):**
  1. **Weighted trees embed 1-Lipschitz into $\mathbb{R}$ with average distortion $\le 3$ (`tree_lineAvgDistortion_le_three`, `tree_lineAvgDistortion_le_six`):** Proved from scratch via the weighted tree centroid (`forest_exists_centroid_separator`) and greedy $[1/3, 2/3]$ branch grouping.
  2. **Star-graph unclipped infimal-convolution collapse (`starGraph_isTree`, `star_infConv_collapse`, `star_unclipped_infConv_obstruction`):** On $K_{1, m}$ with $\ell(0) = 2$, $\ell(i) = 0$ ($i \ge 1$), any unclipped infimal convolution collapses to a single constant on all non-outlier leaves, preventing balanced threshold cuts unless the Lipschitz parameter $\lambda$ scales with the bulk-to-minimum gap of $h$.
  3. **Star-graph unit-capacity LP dual lower bound (`star_dualPair_sum_ge_leaf`, `star_rademacher_dualCost_lowerBound`):** On the bidirected star $K_{1, m}$ with unit vertex capacities, every dual certificate covering $|g(u) - g(v)|$ satisfies $\operatorname{dualCost} \ge 2|g(i) - g(0)|$ for every leaf $i$, quantifying why outlier leaves force unit-capacity LP dual certificates to pay $\Omega(\max_i |g(i) - g(0)|)$.

---

## 7. Self-Contained Induced-Minor-Free Theory & Parameter-Free Unified Word-RAM Separators

All results in this section are completely formalized with zero `sorry` and zero external axioms in
`InducedMinors.lean`, `DualSignRounding.lean`, `DualSignRoundRisk.lean`, `DualCostCutRegion.lean`,
and `UnifiedCutCorollaries.lean`.

### 7.1 Self-Contained $K_h^{(1)}$-Induced-Minor-Free Theory (`InducedMinors.lean`)
1. **Textbook definitions:** `IsInducedMinorOf H Γ` (nonempty vertex-disjoint connected branch sets in $\Gamma$ with an edge between branch sets iff $H.\text{Adj}\, a\, b$), `IsInducedMinorFree H Γ`, `subdiv1Clique h` ($K_h^{(1)}$, the 1-subdivision of $K_h$), and `IsKSubdivInducedMinorFree h Γ`, closed under induced subgraphs (`.comap`) and monotone in $h$.
2. **Symmetric Lovász Local Lemma (`symmetric_lovasz_local_lemma`):** Proved from scratch by inductive conditional-probability conditioning on finite spaces (`4 * p * d ≤ 1`, or `e * p * (d + 1) ≤ 1`).
3. **Self-contained concurrent-flow dual-length spread (`kSubdivInducedMinorFree_exists_dualLengths_spread`):**
   On any connected $K_h^{(1)}$-induced-minor-free graph $\Gamma$ ($h \ge 2$, $k \ge 2$) with probability measure $\mu \le 1/2$ and positive vertex costs $c$ satisfying $\deg_\Gamma(v) c(v) \le C$, there exist nonnegative vertex lengths $\ell$ with $\sum_v c(v)\ell(v)^2 \le 1$ and
   $$\operatorname{avgVertexDist}(\Gamma, \mu, \ell) \ge \frac{1}{200\, h \sqrt{C}}.$$
   Proof constructs the max-degree-$3$ host graph $\Gamma_{\text{sub}}(h)$, uses LLL to extract a minimal-bridge $K_h^{(1)}$ induced-minor model whenever every pair can route with small vertex congestion, and avoids Sion's minimax entirely by minimizing the strictly convex quadratic $\Phi(F) = \sum_v \nu_F(v)^2 / c(v)$ over the compact convex product of finite path simplices to obtain $\ell(v) = (\nu^*(v)/c(v))/\sqrt{\Phi(F^*)}$.
4. **Unconditional & average-distortion separators:**
   - **Zero-hypothesis unconditional separator (`kSubdivInducedMinorFree_hasComponentSeparator_unconditional`):** Every $K_h^{(1)}$-induced-minor-free graph admits a balanced vertex separator of size $\le 4000\, h (\ln(n + 1) + 1)\sqrt{\sum_v (\deg_\Gamma(v) + 1)}$.
   - **Hereditary line average-distortion transfer (`HasHereditaryLineAvgDistortion`, `kSubdivInducedMinorFree_gamma_balanced_le`):** Yields $\gamma_{5/3}(G, \pi, c) \le 320000\, D^2 h^2 C$ for any positive vertex costs with $\deg_\Gamma(v) c(v) \le C$.
   - **Cut-or-Cluster optimal bridge (`HasCutOrCluster`, `cutOrCluster_round_sep`, `tSpectralSolve_kSubdivInducedMinorFree_optimal_sep`):** Wired to `tSpectralSolve`, giving exact $O(C_{\text{cc}} D h (\ln h + 1)\sqrt{2m + n})$ ($= O(h \log^2 h \sqrt{m})$ at $D = O(\log h)$) for all $h \ge 2$.

### 7.2 Oblivious Dual-Sign Rounding & Parameter-Free Unified Word-RAM Cut (`DualSignRounding.lean`, `DualSignRoundRisk.lean`, `DualCostCutRegion.lean`, `UnifiedCutCorollaries.lean`)
1. **Zero-change oblivious reuse of `ROUND` (`DualSignRounding.lean`, `DualSignRoundRisk.lean`):**
   Whenever a normalized embedding $f$ satisfies $\|f(u) - f(v)\|_2 \le (\ell(u) + \ell(v))/2$ on a bidirected graph $\Gamma$, a single Rademacher projection $g(v) = \langle \xi, f(v) \rangle + \|f(v)\|_2^2 - \|f\|_\pi^2$ simultaneously satisfies $|g(u) - g(v)| \le M (\ell(u) + \ell(v))/2$ on all $m$ arcs with probability $\ge 1 - 1/10000$ for $M = \operatorname{dualSignEdgeFactor}(m, \kappa) = O(\sqrt{\log(m + 2)} + \sqrt{\kappa})$. Since $(M \ell, 0, \frac{M}{2}\ell)$ is a feasible dual certificate at uniform vertex capacities `vertexCapacities G π`, `roundCoreRegion_combined` simultaneously achieves BOTH the general ball-entropy Cheeger guarantee AND the dual-length vertex-expansion guarantee $\vec{\psi}_{\pi}(S) \le 64 (M L / n) + 64\delta$ in $\tilde O((n + m) k)$ time.
2. **Compiled dual-cost spectral cut (`tDualCostSpectralCut`):**
   Solves $\gamma_\kappa$ at the caller's arbitrary vertex costs $c_V$ (e.g., factor-2 rational inverse-degree costs for $K_h^{(1)}$-induced-minor-free / line-average-distortion classes, or factor-2 rational $(\deg_\Gamma(v) + 1)^{-2/d}$ for ALL $d \ge 2$ ball & $L$-nested mixed ball–sphere graphs with **zero $d$-dependence!**), projects capacities to exact `vertexCapacities G π` in $O(n + m)$, and runs `roundCoreRegion_combined` — returning an explicit balanced vertex cut on `tdWordRAM` in genuine $\tilde O(n + m)$ time.
3. **Parameter-free unified Word-RAM vertex cut (`tUnifiedVertexCut`, `tUnifiedVertexCut_simultaneous`):**
   Takes **only** `(n, m, U, delta, tail, head)` (zero capacities, zero graph parameters $g, h, d, p, k, L$), internally runs BOTH the uniform-capacity branch and the inverse-degree dual-cost branch on disjoint tape slices, evaluates exact balance and $\min(|\partial^+ S|, |\partial^+ S^c|)$ in $O(n + m)$ steps, and outputs the smaller balanced vertex separator — simultaneously achieving all uniform-capacity special/geometric graph class bounds (forests, planar, bounded genus, $K_h$-minor-free, $p$-ply ball, $k$-NN, sparse ball, $L$-nested and unconditional mixed ball–sphere / sphere graphs) AND the $K_h^{(1)}$-induced-minor-free hereditary line-average-distortion bound in one single $\tilde O(n + m)$ Word-RAM algorithm.
