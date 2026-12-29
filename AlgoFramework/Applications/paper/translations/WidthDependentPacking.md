# Historical width-dependent exercise

Excluded from whole-result trials. This polynomial iteration bound cannot satisfy the near-linear packing LP target.

Read Young, [Randomized Rounding without Solving the Linear Program,
section 4 and Figure 1](https://arxiv.org/pdf/cs/0205036#page=5), on
weighted minimization. Translate the complete additive variant below.
It uses integer arithmetic and a quadratic potential, with a larger
iteration bound than Young's algorithm.

## Claim

Given positive natural m,n,s,B,k and a natural m by n matrix A with
entries at most B and each column sum at least **one**, solve

    maximize sum(y), subject to A y ≤ s and y ≥ 0.

Read m−1,n−1,s,B,k and a flat row-major matrix. Return counts c and
a positive denominator d representing the rational vector y = (L s)c/d
where L = 2 m k. Prove y ≥ 0, A y ≤ s, and for every feasible rational
z and **every rational ε with 1 ≤ ε k**, sum(z) ≤ (1+ε) sum(y).
In particular this achieves any prescribed ε>0 by supplying k=⌈1/ε⌉.
No lower bound relating s to m or ε is allowed. No fractional solution,
choice oracle or matrix rescaling is supplied.

## Algorithm

Set H=L A, h=L s, U=L B and T=m U². Compute the scaled entries as
needed. Initialize m weights w and n counts c to zero. In each of T
rounds choose j minimizing the scalar product of w with column j of H.
Call that column a. Let b be the least natural in [0,U] with
w·a ≤ b sum(w), using U as fallback. Use a bounded scan.
Increment c(j) and simultaneously replace each wᵢ by max(0,wᵢ+aᵢ−b).
Return c and d=maxᵢ (Hc)ᵢ.

Include the bound O((T+1)((m+1)(n+1)+U)) on **all** inputs on all three
targets. Each choice takes O(nm) time. Compute both scalar inputs once
before searching up to U. Scale each matrix entry in constant work.
The two vector updates cost O(m+n) and the last maximum O(mn).
This bound depends on the numerical width B.

## Proof

H y ≤ h is equivalent to A y ≤ s since L>0. The counts total T and
each column of H has sum at least one, so d>0. Scaling c by h/d gives
the asserted feasibility. For a feasible competitor z with value V,
summing the original row bounds gives V ≤ m s because the original
column sums are at least one. Hence 2V ≤ ε h.

Minimality of j and exchanging the two finite sums give
(w·a)V ≤ w·(H z) ≤ h sum(w). Rounding up adds at most one, so
b V ≤ h+V. This includes all weights zero. The bound aᵢ ≤ U makes
the bounded search exact.

Each update adds at most m U² to the sum of squared weights.
Truncation decreases squares, the linear term 2(w·a−b sum(w)) is
nonpositive, and the squared differences are at most U². After T
steps every weight is at most √(T m U²)=T. Telescoping each coordinate
update shows that each row load of Hc is at most the sum of b plus T.
Apply this to the heaviest row and multiply by V. Summing the fee
bounds gives d V ≤ T (h+2V) ≤ T (h+ε h). Divide by d to get the claim.
