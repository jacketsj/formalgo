import BlockFlow.Impl.Services.Builder
import BlockFlow.Impl.Services.Scope

/-!
# Charging graph construction at one public shape

The size term is linear in the split graph. Keeping the hierarchy
coefficient symbolic separates the service proof from the recursion.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Ipm.PriceRep

variable {V : Type} [Inhabited V] {build : Builder V} {a hCost : ℕ} {coef : ℕ → ℕ}

/-- A scale-dependent bound independent of capacity values and replies. -/
def GraphPrice (b : Builder V) (a hCost : ℕ) (coef : ℕ → ℕ) : Prop :=
  ∀ {n m : ℕ} (G : Digraph n m) (w : Fin m → V) (B : ℕ),
    1 ≤ B → n ≤ B → m ≤ B →
      (b G w B (a + 1)).Within (Level.queryFee hCost) (coef B * (1 + n + 2 * m))

/-- A uniform graph fee for a fixed public driver shape. -/
def Scope.graphFee (t : Scope) (coef : ℕ → ℕ) : ℕ :=
  1 + (t.m + t.m) + coef (Online.bound t.ell) * (1 + (t.n + t.m) + 2 * (t.m + t.m))

-- Sketch: The split dimensions meet the guard. Sum the indexed
-- scale pass and the full hierarchy cost on its reply.
theorem graphM_within (hp : GraphPrice build a hCost coef) (r : Online.Request V) :
    (graphM build a r).Within (Level.queryFee hCost)
      (Scope.graphFee ⟨r.n, r.m, r.ell⟩ coef) := by
  unfold graphM
  dsimp only
  split
  · rename_i hg
    apply (Level.liftScalar_within (scaleM_within _ _ hCost)).bind
    intro w
    exact hp _ w _ (Nat.one_le_pow _ _ (by decide)) hg.1 hg.2
  · exact Method.within_pure _ _

/-- Shape-only numerical setup using deterministic operations. -/
abbrev Controls (W : Type) := Sampling.Shape → Method (OpRet W) (Sampling.Settings W)

/-- Install both implementations at the same local error exponent. -/
def install (b : Builder V) (f : Controls V) (a : ℕ) : Program V :=
  ⟨graphM b a, f⟩

-- Sketch: The public request checks allow substitution of all
-- three shape fields in the graph fee.
theorem install_fits {f : Controls V} {u : ℕ} (hp : GraphPrice build a hCost coef)
    (hf : ∀ x, (f x).Within (opFee hCost) u) (t : Scope) :
    (install build f a).Fits t hCost (t.graphFee coef) u := by
  refine ⟨?_, hf⟩
  intro r hn hm he
  have h := graphM_within hp r
  have ht : (⟨r.n, r.m, r.ell⟩ : Scope) = t := by rw [hn, hm, he]
  rw [ht] at h
  exact h

end BlockFlow.Impl.Services
