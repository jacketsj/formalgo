import Engine.FixedGridLiveWrites

/-!
# Arithmetic growth bounds for live cache and sampler payloads

The exact cached dot update uses one old and new contribution,
whose magnitudes depend only on the coefficient and the bounded
primal coordinate. The emitted sampler weights are affine in
the cache cap. This provides an unconditional finite bound even
when the raw cache is inconsistent with a sparse column.
-/

namespace Engine.FixedGrid

def cacheAllowance (C P : Nat) : Nat := 2*C*P+C*(C+P)

def leafAllowance (C P A : Nat) : Nat := 200*(C*(2*C+P)+A+(C+P)*C)

theorem Dot.replaceTotals_bound {S C P A : Nat} {z : Dot.Totals} {m r t : Parts}
    (hS : S ≤ C) (hm : magnitude m ≤ C)
    (hr : magnitude r ≤ P) (ht : magnitude t ≤ P)
    (hz : magnitude z.1 ≤ A ∧ z.2 ≤ A) :
    magnitude (Dot.replaceTotals S z (m,r,r) (m,t,t)).1 ≤ A+cacheAllowance C P ∧
      (Dot.replaceTotals S z (m,r,r) (m,t,t)).2 ≤ A+cacheAllowance C P := by
  have hOld : magnitude (Dot.rowDot (m,r,r)) ≤ C*P :=
    (rawMul_magnitude _ _).trans (Nat.mul_le_mul hm hr)
  have hNew : magnitude (Dot.rowDot (m,t,t)) ≤ C*P :=
    (rawMul_magnitude _ _).trans (Nat.mul_le_mul hm ht)
  have hweight : Dot.rowWeight S (m,t,t) ≤ C*(C+P) := by
    unfold Dot.rowWeight
    exact Nat.mul_le_mul ((normalize_magnitude _).trans hm)
      (Nat.add_le_add hS ((normalize_magnitude _).trans ht))
  constructor
  · have h := add_magnitude (sub z.1 (Dot.rowDot (m,r,r))) (Dot.rowDot (m,t,t))
    have h' := sub_magnitude z.1 (Dot.rowDot (m,r,r))
    change magnitude (add (sub z.1 (Dot.rowDot (m,r,r))) (Dot.rowDot (m,t,t))) ≤ _
    unfold cacheAllowance
    rw [show 2*C*P=2*(C*P) by ring]
    omega
  · change z.2-Dot.rowWeight S (m,r,r)+Dot.rowWeight S (m,t,t) ≤ _
    unfold cacheAllowance
    omega

theorem Price.blockLeaf_bound {S C P : Nat} {r g : Parts}
    (hS : S ≤ C) (hr : magnitude r ≤ P) (hg : magnitude g ≤ C) (A : Nat) :
    Price.blockLeaf S r g ≤ leafAllowance C P A := by
  unfold Price.blockLeaf leafAllowance
  have hr' := (normalize_magnitude r).trans hr
  have hg' := (normalize_magnitude g).trans hg
  have hn : S+magnitude (normalize r)+magnitude (normalize g) ≤ 2*C+P := by omega
  have hm := Nat.mul_le_mul hS hn
  omega

theorem Updates.columnUpdate_leaf_bound {S C P A j col : Nat} {v g : Parts} {z : Dot.Totals}
    (hS : S ≤ C) (hv : magnitude v ≤ P) (hg : magnitude g ≤ C)
    (hcol : col ≤ C) (hz : z.2 ≤ A) :
    (Updates.columnUpdate j S v g col z).2.2.2.1 ≤ leafAllowance C P A ∧
      (Updates.columnUpdate j S v g col z).2.2.2.2 ≤ leafAllowance C P A := by
  have hv' := (normalize_magnitude v).trans hv
  have hg' := (normalize_magnitude g).trans hg
  have hn : S+magnitude (normalize v)+magnitude (normalize g) ≤ 2*C+P := by omega
  have hm := Nat.mul_le_mul hS hn
  have hcol' := Nat.mul_le_mul (Nat.add_le_add hS hv') hcol
  unfold Updates.columnUpdate Price.rateRaw Price.columnLeaf leafAllowance
  constructor
  · dsimp only
    omega
  · dsimp only
    omega

end Engine.FixedGrid
