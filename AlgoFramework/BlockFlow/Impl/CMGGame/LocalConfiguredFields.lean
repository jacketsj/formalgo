import BlockFlow.Impl.CMGGame.LocalConfiguredForm

/-! Expose each selected public field by a small projection lemma.
The later numerical proof rewrites these projections without
normalizing the large exponent polynomials. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep NaturalDegree
open LocalSetupWords

variable {n m : Nat} (G : Digraph n m)
    (D B r q T depth : Nat) (c : Constants ℚ)
    (u : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool) (sh : Shared) (p : Prepared ℚ n)

local notation "z" => configuredData G D B r q T depth c u P on sh p

theorem configured_width : (z).width=concreteGameWidth D (2^q) B r q T n m c.φ c.ε := rfl
theorem configured_bits : (z).bits=hierarchyWidthPolynomial B r q := rfl
theorem configured_phi : (z).φ=c.φ := rfl
theorem configured_eps : (z).ε=c.ε := rfl

-- Sketch: The constructor's projected widths match the exact
-- shared-guard theorem by explicit abstract proof transport.
theorem configured_guards (hDb : D≤2^q) (hn : n≤B) (hm : m≤B) (hT : T≤roundBound B r)
    (hb : c.Bound (beforeFairBits B r q)) :
    Guards (z).width (z).φ n m (z).bits := by
  rw [configured_width,configured_bits,configured_phi]
  exact @guards_shared D (2^q) B r q T n m c.φ c.ε hDb (Nat.le_refl (2^q)) hn hm hT hb.phi hb.eps

end BlockFlow.Impl.CMGGame.LocalReplayData
