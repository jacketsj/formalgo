# Formalized Eigenvalue Bounds

This repository formalizes eigenvalue bounds from
*Eigenvalue Bounds for Bounded Genus Graphs and Minor-Free Graphs*
by Benedikt Kolbe and Jack Spalding-Jamieson.

For $\pi:V\to\mathbb{R}_{>0}$ with $\sum_v\pi(v)=1$, the $k$-th reweighted
eigenvalue is

```math
\lambda_k^*(G,\pi)
=\max_{\substack{P\in\mathbb{R}_{\geq0}^{V\times V}\\
\sum_{v\in V}P_{uv}=1\ (\forall u)\\
\pi(u)P_{uv}=\pi(v)P_{vu}\ (\forall u,v)\\
P_{uv}=0\ (\forall u\ne v\text{ with }uv\notin E)}}
\lambda_k(I-P).
```

Note that Lean uses zero-based indices for eigenvalues, so paper index $k$ is Lean index $k-1$.

For $2\leq k\leq n$, the formalized bounds are

```math
\begin{aligned}
\lambda_{k}^{*}(G,\pi) &\leq C(g+k)\lVert\pi\rVert_{\infty}
  && \text{if } G \text{ has genus at most } g,\\
\lambda_{k}^{*}(G,\pi) &\leq Ch^{2}k(\log h)^{2}\lVert\pi\rVert_{\infty}
  && \text{if } G \text{ is } K_{h}\text{-minor-free and } h\geq 3.
\end{aligned}
```

The following improved bound for $K_h$-minor-free graphs with $h\geq3$ and $2\leq k\leq n$,
which will be the subject of a future paper, is also formalized:

```math
\lambda_k^*(G,\pi) \leq Ch^2 k\log(2h)\lVert\pi\rVert_\infty.
```

The other formalized results are listed in
[`ADDITIONAL_THEOREMS.md`](ADDITIONAL_THEOREMS.md).

## Layout

[`Definitions.lean`](SdpBounds/Definitions.lean),
[`Eigenvalues.lean`](SdpBounds/Eigenvalues.lean), and
[`Transition.lean`](SdpBounds/Transition.lean) contain the definitions;
[`Statements.lean`](SdpBounds/Statements.lean) and
[`Theorems.lean`](SdpBounds/Theorems.lean) contain the statements and proofs.
Auxiliary forms are in [`AdditionalStatements.lean`](SdpBounds/AdditionalStatements.lean)
and [`AdditionalTheorems.lean`](SdpBounds/AdditionalTheorems.lean), and are
summarized in [`ADDITIONAL_THEOREMS.md`](ADDITIONAL_THEOREMS.md). Supporting
arguments are under [`Proofs`](SdpBounds/Proofs).

The genus proof uses Riemann–Roch from
[`jacobian-claude`](https://github.com/rkirov/jacobian-claude) and the included
[`RiemannDynamics`](RiemannDynamics) modules.

## Building

```sh
git submodule update --init --recursive
lake build
```
