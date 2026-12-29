import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Cut

set_option linter.all false

/-!
# Directed Spectral Optimization, Weak Duality, and Reweighted Eigenvalues

Pure-mathematics formalization of the `κ`-balanced directed reweighted-eigenvalue
optimization problem `γ_κ(G, π, c)` from Spalding-Jamieson,
*Almost-Linear Time Convex Flows and Directed Spectral Cuts* (§1.2, §2, §7.1, §9, §10):

- `c`-bounded circulations `Circulations G c` and embedding costs `embedCost G c f`.
- `γ_κ(G, π, c)` and `γ_∞(G, π, c)`.
- **Lemma 2.1** (`gammaKappa_le_four_balancedExpansion`):
  `γ_{1/α}(G, π, c) ≤ 4 ψ⃗_α(G, π, c)`.
- **LP Dual Certificates & Weak Duality** (`embedCost_le_dualCost`).
- **Observation 10.1** (`embedCost_le_two_dualPair`, `dualCost_vertexCost_eq_two_inf_dualPair`):
  undirected vertex-capacitated dual pairs `sqDist f u v ≤ y u + y v`.
- **Observation 9.1** (`gammaInfty_eq_two_lambda2Star`, `two_lambda2Rayleigh_le_gammaInfty`):
  exact equivalence `γ_∞(G, π) = 2 λ₂*(Γ, π)` and Rayleigh-quotient connection.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## `c`-Bounded Circulations -/

namespace Digraph

variable {n m : ℕ} (G : Digraph n m)

/-- Total flow entering vertex `v`: `x(δ⁻_G(v))`. -/
def inFlow (x : Fin m → ℝ) (v : Fin n) : ℝ :=
  ∑ e ∈ G.inArcs v, x e

/-- Total flow leaving vertex `v`: `x(δ⁺_G(v))`. -/
def outFlow (x : Fin m → ℝ) (v : Fin n) : ℝ :=
  ∑ e ∈ G.outArcs v, x e

theorem sum_inFlow_mul (x : Fin m → ℝ) (φ : Fin n → ℝ) :
    ∑ v : Fin n, φ v * G.inFlow x v = ∑ e : Fin m, x e * φ (G.head e) := by
  calc
    ∑ v : Fin n, φ v * G.inFlow x v
        = ∑ v : Fin n, ∑ e : Fin m, if G.head e = v then φ v * x e else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [inFlow, Finset.mul_sum, inArcs, Finset.sum_filter]
    _ = ∑ e : Fin m, ∑ v : Fin n, if G.head e = v then φ v * x e else 0 := Finset.sum_comm
    _ = ∑ e : Fin m, x e * φ (G.head e) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.sum_eq_single (G.head e)]
          · simp [mul_comm]
          · intro v _ hv
            simp [Ne.symm hv]
          · intro h
            exact absurd (Finset.mem_univ _) h

theorem sum_outFlow_mul (x : Fin m → ℝ) (φ : Fin n → ℝ) :
    ∑ v : Fin n, φ v * G.outFlow x v = ∑ e : Fin m, x e * φ (G.tail e) := by
  calc
    ∑ v : Fin n, φ v * G.outFlow x v
        = ∑ v : Fin n, ∑ e : Fin m, if G.tail e = v then φ v * x e else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [outFlow, Finset.mul_sum, outArcs, Finset.sum_filter]
    _ = ∑ e : Fin m, ∑ v : Fin n, if G.tail e = v then φ v * x e else 0 := Finset.sum_comm
    _ = ∑ e : Fin m, x e * φ (G.tail e) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.sum_eq_single (G.tail e)]
          · simp [mul_comm]
          · intro v _ hv
            simp [Ne.symm hv]
          · intro h
            exact absurd (Finset.mem_univ _) h

end Digraph

/-- A `c`-bounded circulation `x ∈ C(G, c)`: nonnegative flow on arcs satisfying
arc capacities, flow conservation `inFlow = outFlow`, and vertex capacities (§1.2). -/
structure IsCirculation {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (x : Fin m → ℝ) : Prop where
  /-- Flow is nonnegative on every arc. -/
  nonneg : ∀ e, 0 ≤ x e
  /-- Flow respects arc capacities `x(e) ≤ c(e)`. -/
  capE : ∀ e, Cap.leReal (x e) (c.cE e)
  /-- Flow conservation at every vertex: `x(δ⁻(v)) = x(δ⁺(v))`. -/
  balanced : ∀ v, G.inFlow x v = G.outFlow x v
  /-- Vertex capacity constraint: `x(δ⁻(v)) ≤ c(v)`. -/
  capV : ∀ v, Cap.leReal (G.inFlow x v) (c.cV v)

/-- The set `C(G, c)` of `c`-bounded circulations on `G`. -/
def Circulations {n m : ℕ} (G : Digraph n m) (c : Capacities G) : Set (Fin m → ℝ) :=
  { x | IsCirculation G c x }

theorem zero_mem_circulations {n m : ℕ} (G : Digraph n m) (c : Capacities G) :
    (0 : Fin m → ℝ) ∈ Circulations G c where
  nonneg _ := le_rfl
  capE e := Cap.leReal_zero_of_isNonneg (Cap.isNonneg_of_isPos (c.cE_pos e))
  balanced v := by
    simp [Digraph.inFlow, Digraph.outFlow]
  capV v := by
    have h0 : G.inFlow (0 : Fin m → ℝ) v = 0 := by simp [Digraph.inFlow]
    rw [h0]
    exact Cap.leReal_zero_of_isNonneg (Cap.isNonneg_of_isPos (c.cV_pos v))

namespace IsCirculation

variable {n m : ℕ} {G : Digraph n m} {c : Capacities G} {x : Fin m → ℝ}

theorem arc_le (hx : IsCirculation G c x) (e : Fin m) :
    x e ≤ (Cap.min (c.cE e) (c.cV (G.head e))).toReal := by
  have hhead : x e ≤ G.inFlow x (G.head e) := by
    unfold Digraph.inFlow
    apply Finset.single_le_sum (fun e' _ => hx.nonneg e')
    simp [Digraph.inArcs]
  have hleV : Cap.leReal (x e) (c.cV (G.head e)) :=
    Cap.leReal_of_le hhead (hx.capV (G.head e))
  have hleMin : Cap.leReal (x e) (Cap.min (c.cE e) (c.cV (G.head e))) :=
    Cap.leReal_min (hx.capE e) hleV
  have hsome : (Cap.min (c.cE e) (c.cV (G.head e))).isSome := by
    rcases c.arc_finite e with hce | hcv
    · exact Cap.min_isSome_left hce
    · exact Cap.min_isSome_right hcv
  exact Cap.le_toReal_of_leReal hsome hleMin

theorem sum_potential_diff (hx : IsCirculation G c x) (φ : Fin n → ℝ) :
    ∑ e : Fin m, x e * (φ (G.tail e) - φ (G.head e)) = 0 := by
  have hsplit : ∑ e : Fin m, x e * (φ (G.tail e) - φ (G.head e)) =
      (∑ e : Fin m, x e * φ (G.tail e)) - (∑ e : Fin m, x e * φ (G.head e)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ← G.sum_outFlow_mul x φ, ← G.sum_inFlow_mul x φ]
  have heq : ∑ v : Fin n, φ v * G.outFlow x v = ∑ v : Fin n, φ v * G.inFlow x v := by
    apply Finset.sum_congr rfl
    intro v _
    rw [hx.balanced v]
  linarith

/-- Flow conservation across any cut `S`: `x(E(S, Sᶜ)) = x(E(Sᶜ, S))`. -/
theorem cut_flow_eq (hx : IsCirculation G c x) (S : Finset (Fin n)) :
    ∑ e ∈ G.arcsBetween S Sᶜ, x e = ∑ e ∈ G.arcsBetween Sᶜ S, x e := by
  let φ : Fin n → ℝ := fun v => if v ∈ S then 1 else 0
  have h0 := hx.sum_potential_diff φ
  have hdecomp : ∑ e : Fin m, x e * (φ (G.tail e) - φ (G.head e)) =
      (∑ e ∈ G.arcsBetween S Sᶜ, x e) - (∑ e ∈ G.arcsBetween Sᶜ S, x e) := by
    rw [Digraph.arcsBetween, Digraph.arcsBetween, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [φ, Finset.mem_compl]
    by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh]
  linarith

/-- Circulation flow crossing from `S` to `Sᶜ` is bounded by `cutCost G c S`. -/
theorem cut_flow_le_cutCost (hx : IsCirculation G c x) (S : Finset (Fin n)) :
    ∑ e ∈ G.arcsBetween S Sᶜ, x e ≤ cutCost G c S := by
  rw [G.sum_arcsBetween_eq_sum_arcsTo S x]
  unfold cutCost
  apply Finset.sum_le_sum
  intro v _
  have hle_in : ∑ e ∈ G.arcsTo S v, x e ≤ G.inFlow x v :=
    Finset.sum_le_sum_of_subset_of_nonneg (G.arcsTo_subset_inArcs S v)
      (fun e _ _ => hx.nonneg e)
  have hleV : Cap.leReal (∑ e ∈ G.arcsTo S v, x e) (c.cV v) :=
    Cap.leReal_of_le hle_in (hx.capV v)
  have hleE : Cap.leReal (∑ e ∈ G.arcsTo S v, x e) (Cap.sum (G.arcsTo S v) c.cE) :=
    Cap.sum_leReal (fun e _ => hx.capE e)
  have hleMin : Cap.leReal (∑ e ∈ G.arcsTo S v, x e) (vertexCutCap G c S v) :=
    Cap.leReal_min hleV hleE
  exact Cap.le_toReal_of_leReal (vertexCutCap_isSome G c S v) hleMin

end IsCirculation

/-! ## Embeddings, Costs, and `γ_κ` / `γ_∞` -/

/-- Squared Euclidean norm `‖u‖₂²` of a vector `u : Fin k → ℝ`. -/
def vecNormSq {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, (u j) ^ 2

theorem vecNormSq_nonneg {k : ℕ} (u : Fin k → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Squared Euclidean distance `‖f(u) - f(v)‖₂²` between embedded vertices. -/
def sqDist {n k : ℕ} (f : Fin n → Fin k → ℝ) (u v : Fin n) : ℝ :=
  ∑ j : Fin k, (f u j - f v j) ^ 2

theorem sqDist_nonneg {n k : ℕ} (f : Fin n → Fin k → ℝ) (u v : Fin n) : 0 ≤ sqDist f u v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqDist_symm {n k : ℕ} (f : Fin n → Fin k → ℝ) (u v : Fin n) :
    sqDist f u v = sqDist f v u :=
  Finset.sum_congr rfl (fun _ _ => by ring)

theorem sqDist_self {n k : ℕ} (f : Fin n → Fin k → ℝ) (u : Fin n) : sqDist f u u = 0 := by
  simp [sqDist]

/-- Weighted squared norm `‖f‖_π² = ∑_v π(v) ‖f(v)‖₂²`. -/
def normSq {n k : ℕ} (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) : ℝ :=
  ∑ v : Fin n, π v * vecNormSq (f v)

/-- Centred embedding condition `∑_v π(v) f(v) = 0`. -/
def IsCentred {n k : ℕ} (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) : Prop :=
  ∀ j : Fin k, ∑ v : Fin n, π v * f v j = 0

/-- Centred unit embedding (`κ = ∞` constraint): centred and `‖f‖_π² = 1`. -/
def IsUnitEmbedding {n k : ℕ} (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) : Prop :=
  IsCentred π f ∧ normSq π f = 1

/-- `κ`-balanced embedding: centred, unit `π`-norm, and `‖f(v)‖₂² ≤ κ` for all `v`. -/
def IsBalanced {n k : ℕ} (π : ProbMeasure n) (κ : ℝ) (f : Fin n → Fin k → ℝ) : Prop :=
  IsUnitEmbedding π f ∧ ∀ v : Fin n, vecNormSq (f v) ≤ κ

/-- Lift a 1D map `g : Fin n → ℝ` into `Fin n → Fin n → ℝ` along coordinate `0`. -/
def embed1D {n : ℕ} (g : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun v j => if j.val = 0 then g v else 0

theorem vecNormSq_embed1D {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (v : Fin n) :
    vecNormSq (embed1D g v) = (g v) ^ 2 := by
  unfold vecNormSq embed1D
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sqDist_embed1D {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (u v : Fin n) :
    sqDist (embed1D g) u v = (g u - g v) ^ 2 := by
  unfold sqDist embed1D
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem isCentred_embed1D {n : ℕ} (π : ProbMeasure n) (g : Fin n → ℝ)
    (h : ∑ v : Fin n, π v * g v = 0) :
    IsCentred π (embed1D g) := by
  intro j
  unfold embed1D
  by_cases hj : j.val = 0
  · simpa [hj] using h
  · simp [hj]

theorem normSq_embed1D {n : ℕ} (π : ProbMeasure n) (g : Fin n → ℝ) :
    normSq π (embed1D g) = ∑ v : Fin n, π v * (g v) ^ 2 := by
  unfold normSq
  apply Finset.sum_congr rfl
  intro v _
  rw [vecNormSq_embed1D π.pos_n]

/-- Maximum weight of a `c`-bounded circulation for arc lengths `ℓ`:
`sup_{x ∈ C(G, c)} ∑_e x(e) ℓ(e)`. -/
noncomputable def circCost {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ Circulations G c, r = ∑ e : Fin m, x e * ℓ e }

theorem circCost_set_nonempty {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) :
    { r : ℝ | ∃ x ∈ Circulations G c, r = ∑ e : Fin m, x e * ℓ e }.Nonempty :=
  ⟨0, 0, zero_mem_circulations G c, by simp⟩

theorem circCost_set_bddAbove {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) :
    BddAbove { r : ℝ | ∃ x ∈ Circulations G c, r = ∑ e : Fin m, x e * ℓ e } := by
  refine ⟨∑ e : Fin m, (Cap.min (c.cE e) (c.cV (G.head e))).toReal * max (ℓ e) 0, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  apply Finset.sum_le_sum
  intro e _
  have h1 : x e * ℓ e ≤ x e * max (ℓ e) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (hx.nonneg e)
  have h2 : x e * max (ℓ e) 0 ≤
      (Cap.min (c.cE e) (c.cV (G.head e))).toReal * max (ℓ e) 0 :=
    mul_le_mul_of_nonneg_right (hx.arc_le e) (le_max_right _ _)
  exact h1.trans h2

theorem le_circCost {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) {x : Fin m → ℝ} (hx : x ∈ Circulations G c) :
    ∑ e : Fin m, x e * ℓ e ≤ circCost G c ℓ :=
  le_csSup (circCost_set_bddAbove G c ℓ) ⟨x, hx, rfl⟩

theorem circCost_le {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) {B : ℝ}
    (hB : ∀ x ∈ Circulations G c, ∑ e : Fin m, x e * ℓ e ≤ B) :
    circCost G c ℓ ≤ B := by
  apply csSup_le (circCost_set_nonempty G c ℓ)
  rintro r ⟨x, hx, rfl⟩
  exact hB x hx

theorem circCost_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) :
    0 ≤ circCost G c ℓ := by
  have h0 := le_circCost G c ℓ (zero_mem_circulations G c)
  simpa using h0

/-- Embedding cost `cost_c(f) = sup_{x ∈ C(G, c)} ∑_e x(e) ‖f(tail e) - f(head e)‖₂²`. -/
noncomputable def embedCost {n m k : ℕ} (G : Digraph n m) (c : Capacities G)
    (f : Fin n → Fin k → ℝ) : ℝ :=
  circCost G c (fun e => sqDist f (G.tail e) (G.head e))

theorem embedCost_nonneg {n m k : ℕ} (G : Digraph n m) (c : Capacities G)
    (f : Fin n → Fin k → ℝ) : 0 ≤ embedCost G c f :=
  circCost_nonneg G c _

theorem le_embedCost {n m k : ℕ} (G : Digraph n m) (c : Capacities G)
    (f : Fin n → Fin k → ℝ) {x : Fin m → ℝ} (hx : x ∈ Circulations G c) :
    ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e) ≤ embedCost G c f :=
  le_circCost G c _ hx

theorem embedCost_le {n m k : ℕ} (G : Digraph n m) (c : Capacities G)
    (f : Fin n → Fin k → ℝ) {B : ℝ}
    (hB : ∀ x ∈ Circulations G c,
      ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e) ≤ B) :
    embedCost G c f ≤ B :=
  circCost_le G c _ hB

/-- The `κ`-balanced reweighted spectral expansion `γ_κ(G, π, c)` (Definition 1.1). -/
noncomputable def gammaKappa {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (κ : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ f : Fin n → Fin n → ℝ, IsBalanced π κ f ∧ r = embedCost G c f }

/-- The unbalanced (`κ = ∞`) reweighted spectral expansion `γ_∞(G, π, c)`. -/
noncomputable def gammaInfty {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) : ℝ :=
  sInf { r : ℝ | ∃ f : Fin n → Fin n → ℝ, IsUnitEmbedding π f ∧ r = embedCost G c f }

theorem gammaKappa_bddBelow {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (κ : ℝ) :
    BddBelow { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π κ f ∧ r = embedCost G c f } := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, _, rfl⟩
  exact embedCost_nonneg G c f

theorem gammaInfty_bddBelow {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) :
    BddBelow { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsUnitEmbedding π f ∧ r = embedCost G c f } := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, _, rfl⟩
  exact embedCost_nonneg G c f

theorem gammaKappa_le_of_balanced {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {κ : ℝ} {f : Fin n → Fin n → ℝ} (hf : IsBalanced π κ f) :
    gammaKappa G π c κ ≤ embedCost G c f :=
  csInf_le (gammaKappa_bddBelow G π c κ) ⟨f, hf, rfl⟩

theorem gammaInfty_le_of_unit {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {f : Fin n → Fin n → ℝ} (hf : IsUnitEmbedding π f) :
    gammaInfty G π c ≤ embedCost G c f :=
  csInf_le (gammaInfty_bddBelow G π c) ⟨f, hf, rfl⟩

theorem gammaInfty_le_gammaKappa {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {κ : ℝ}
    (hne : ∃ f : Fin n → Fin n → ℝ, IsBalanced π κ f) :
    gammaInfty G π c ≤ gammaKappa G π c κ := by
  obtain ⟨f₀, hf₀⟩ := hne
  unfold gammaKappa
  refine le_csInf ?_ ?_
  · exact ⟨embedCost G c f₀, f₀, hf₀, rfl⟩
  · rintro r ⟨f, hf, rfl⟩
    exact gammaInfty_le_of_unit G π c hf.1

theorem unitEmbedding_vecNormSq_le {n k : ℕ} {π : ProbMeasure n} {f : Fin n → Fin k → ℝ}
    (hf : IsUnitEmbedding π f) (v : Fin n) :
    vecNormSq (f v) ≤ 1 / π v := by
  have hsingle : π v * vecNormSq (f v) ≤ normSq π f := by
    unfold normSq
    exact Finset.single_le_sum
      (fun u _ => mul_nonneg (le_of_lt (π.pos u)) (vecNormSq_nonneg (f u)))
      (Finset.mem_univ v)
  rw [hf.2] at hsingle
  exact (le_div_iff₀' (π.pos v)).mpr hsingle

theorem gammaKappa_eq_gammaInfty_of_large {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {κ : ℝ} (hκ : ∀ v : Fin n, 1 / π v ≤ κ) :
    gammaKappa G π c κ = gammaInfty G π c := by
  unfold gammaKappa gammaInfty
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf.1, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, ⟨hf, fun v => (unitEmbedding_vecNormSq_le hf v).trans (hκ v)⟩, rfl⟩

/-! ## Lemma 2.1: `γ_{1/α}(G, π, c) ≤ 4 ψ⃗_α(G, π, c)` -/

/-- The 1D indicator embedding of a cut `S` (Lemma 2.1): `√(q/p)` on `S` and
`-√(p/q)` on `Sᶜ`, where `p = π(S)` and `q = π(Sᶜ)`. -/
noncomputable def cutIndicator1D {n : ℕ} (π : ProbMeasure n) (S : Finset (Fin n)) :
    Fin n → ℝ :=
  fun v =>
    if v ∈ S then Real.sqrt (π.measure Sᶜ / π.measure S)
    else -Real.sqrt (π.measure S / π.measure Sᶜ)

/-- The `n`-dimensional indicator embedding of a cut `S`. -/
noncomputable def cutIndicator {n : ℕ} (π : ProbMeasure n) (S : Finset (Fin n)) :
    Fin n → Fin n → ℝ :=
  embed1D (cutIndicator1D π S)

theorem cutIndicator1D_centred {n : ℕ} (π : ProbMeasure n) (S : Finset (Fin n))
    (hp : 0 < π.measure S) (hq : 0 < π.measure Sᶜ) :
    ∑ v : Fin n, π v * cutIndicator1D π S v = 0 := by
  set p := π.measure S
  set q := π.measure Sᶜ
  have hsplit : ∑ v : Fin n, π v * cutIndicator1D π S v =
      (∑ v ∈ S, π v * cutIndicator1D π S v) +
        (∑ v ∈ Sᶜ, π v * cutIndicator1D π S v) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hS : ∑ v ∈ S, π v * cutIndicator1D π S v = p * Real.sqrt (q / p) := by
    calc
      ∑ v ∈ S, π v * cutIndicator1D π S v
          = ∑ v ∈ S, π v * Real.sqrt (q / p) := by
            apply Finset.sum_congr rfl
            intro v hv
            simp [cutIndicator1D, hv, p, q]
      _ = p * Real.sqrt (q / p) := by
            rw [← Finset.sum_mul]; rfl
  have hSc : ∑ v ∈ Sᶜ, π v * cutIndicator1D π S v = -(q * Real.sqrt (p / q)) := by
    calc
      ∑ v ∈ Sᶜ, π v * cutIndicator1D π S v
          = ∑ v ∈ Sᶜ, π v * (-Real.sqrt (p / q)) := by
            apply Finset.sum_congr rfl
            intro v hv
            have hnv : v ∉ S := Finset.mem_compl.mp hv
            simp [cutIndicator1D, hnv, p, q]
      _ = -(q * Real.sqrt (p / q)) := by
            rw [← Finset.sum_mul]; change q * (-Real.sqrt (p / q)) = _; ring
  rw [hS, hSc, Real.sqrt_div (le_of_lt hq), Real.sqrt_div (le_of_lt hp)]
  have hsp : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hsq : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (le_of_lt hp)
  have hq_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (le_of_lt hq)
  have h1 : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    calc
      p * (Real.sqrt q / Real.sqrt p)
          = (Real.sqrt p * Real.sqrt p) * (Real.sqrt q / Real.sqrt p) := by rw [hp_sq]
      _ = (Real.sqrt p * Real.sqrt q) * (Real.sqrt p / Real.sqrt p) := by ring
      _ = Real.sqrt p * Real.sqrt q := by rw [div_self hsp, mul_one]
  have h2 : q * (Real.sqrt p / Real.sqrt q) = Real.sqrt p * Real.sqrt q := by
    calc
      q * (Real.sqrt p / Real.sqrt q)
          = (Real.sqrt q * Real.sqrt q) * (Real.sqrt p / Real.sqrt q) := by rw [hq_sq]
      _ = (Real.sqrt p * Real.sqrt q) * (Real.sqrt q / Real.sqrt q) := by ring
      _ = Real.sqrt p * Real.sqrt q := by rw [div_self hsq, mul_one]
  rw [h1, h2]
  ring

theorem cutIndicator1D_normSq {n : ℕ} (π : ProbMeasure n) (S : Finset (Fin n))
    (hp : 0 < π.measure S) (hq : 0 < π.measure Sᶜ) :
    ∑ v : Fin n, π v * (cutIndicator1D π S v) ^ 2 = 1 := by
  set p := π.measure S
  set q := π.measure Sᶜ
  have hsplit : ∑ v : Fin n, π v * (cutIndicator1D π S v) ^ 2 =
      (∑ v ∈ S, π v * (cutIndicator1D π S v) ^ 2) +
        (∑ v ∈ Sᶜ, π v * (cutIndicator1D π S v) ^ 2) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hqp_sq : Real.sqrt (π.measure Sᶜ / π.measure S) ^ 2 = q / p :=
    Real.sq_sqrt (div_nonneg (le_of_lt hq) (le_of_lt hp))
  have hpq_sq : Real.sqrt (π.measure S / π.measure Sᶜ) ^ 2 = p / q :=
    Real.sq_sqrt (div_nonneg (le_of_lt hp) (le_of_lt hq))
  have hS : ∑ v ∈ S, π v * (cutIndicator1D π S v) ^ 2 = p * (q / p) := by
    calc
      ∑ v ∈ S, π v * (cutIndicator1D π S v) ^ 2
          = ∑ v ∈ S, π v * (q / p) := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [cutIndicator1D, if_pos hv, hqp_sq]
      _ = p * (q / p) := by rw [← Finset.sum_mul]; rfl
  have hSc : ∑ v ∈ Sᶜ, π v * (cutIndicator1D π S v) ^ 2 = q * (p / q) := by
    calc
      ∑ v ∈ Sᶜ, π v * (cutIndicator1D π S v) ^ 2
          = ∑ v ∈ Sᶜ, π v * (p / q) := by
            apply Finset.sum_congr rfl
            intro v hv
            have hnv : v ∉ S := Finset.mem_compl.mp hv
            rw [cutIndicator1D, if_neg hnv, neg_sq, hpq_sq]
      _ = q * (p / q) := by rw [← Finset.sum_mul]; rfl
  rw [hS, hSc, mul_div_cancel₀ q (ne_of_gt hp), mul_div_cancel₀ p (ne_of_gt hq)]
  have hsum : p + q = 1 := π.measure_add_compl S
  linarith

theorem cutIndicator_isBalanced {n : ℕ} (π : ProbMeasure n) (S : Finset (Fin n))
    {α : ℝ} (hα : 0 < α) (hS : α ≤ π.measure S) (hSc : α ≤ π.measure Sᶜ) :
    IsBalanced π (1 / α) (cutIndicator π S) := by
  have hp : 0 < π.measure S := hα.trans_le hS
  have hq : 0 < π.measure Sᶜ := hα.trans_le hSc
  refine ⟨⟨isCentred_embed1D π _ (cutIndicator1D_centred π S hp hq), ?_⟩, ?_⟩
  · rw [cutIndicator, normSq_embed1D]
    exact cutIndicator1D_normSq π S hp hq
  · intro v
    rw [cutIndicator, vecNormSq_embed1D π.pos_n]
    unfold cutIndicator1D
    split_ifs with hv
    · rw [Real.sq_sqrt (div_nonneg (le_of_lt hq) (le_of_lt hp))]
      have h1 : π.measure Sᶜ / π.measure S ≤ 1 / π.measure S :=
        div_le_div_of_nonneg_right (π.measure_le_one Sᶜ) (le_of_lt hp)
      have h2 : 1 / π.measure S ≤ 1 / α :=
        one_div_le_one_div_of_le hα hS
      exact h1.trans h2
    · rw [neg_sq, Real.sq_sqrt (div_nonneg (le_of_lt hp) (le_of_lt hq))]
      have h1 : π.measure S / π.measure Sᶜ ≤ 1 / π.measure Sᶜ :=
        div_le_div_of_nonneg_right (π.measure_le_one S) (le_of_lt hq)
      have h2 : 1 / π.measure Sᶜ ≤ 1 / α :=
        one_div_le_one_div_of_le hα hSc
      exact h1.trans h2

theorem embedCost_cutIndicator_le {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (S : Finset (Fin n))
    (hp : 0 < π.measure S) (hq : 0 < π.measure Sᶜ) :
    embedCost G c (cutIndicator π S) ≤ 4 * expansion G π c S := by
  set p := π.measure S
  set q := π.measure Sᶜ
  have hpq_sum : p + q = 1 := π.measure_add_compl S
  have hpq_pos : 0 < p * q := mul_pos hp hq
  have hdiff_sq : (Real.sqrt (π.measure Sᶜ / π.measure S) +
      Real.sqrt (π.measure S / π.measure Sᶜ)) ^ 2 = 1 / (p * q) := by
    change (Real.sqrt (q / p) + Real.sqrt (p / q)) ^ 2 = 1 / (p * q)
    rw [Real.sqrt_div (le_of_lt hq), Real.sqrt_div (le_of_lt hp)]
    have hsp : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    have hsq : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
    have hsum_frac : Real.sqrt q / Real.sqrt p + Real.sqrt p / Real.sqrt q =
        1 / (Real.sqrt p * Real.sqrt q) := by
      rw [div_add_div _ _ hsp hsq, Real.mul_self_sqrt (le_of_lt hq),
        Real.mul_self_sqrt (le_of_lt hp)]
      have hqp : q + p = 1 := by linarith
      rw [hqp]
    rw [hsum_frac, div_pow, one_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hp), Real.sq_sqrt (le_of_lt hq)]
  apply embedCost_le
  intro x hx
  have hsum_eq : ∑ e : Fin m, x e * sqDist (cutIndicator π S) (G.tail e) (G.head e) =
      ((∑ e ∈ G.arcsBetween S Sᶜ, x e) + (∑ e ∈ G.arcsBetween Sᶜ S, x e)) *
        (1 / (p * q)) := by
    rw [Digraph.arcsBetween, Digraph.arcsBetween, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [cutIndicator, sqDist_embed1D π.pos_n]
    unfold cutIndicator1D
    simp only [Finset.mem_compl]
    by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S
    · simp [ht, hh]
    · simp only [ht, hh, not_false_eq_true, and_self, and_false, ↓reduceIte, add_zero,
        sub_neg_eq_add]
      rw [hdiff_sq]
    · simp only [ht, hh, not_false_eq_true, and_self, false_and, ↓reduceIte, zero_add]
      rw [show (-Real.sqrt (π.measure S / π.measure Sᶜ) -
        Real.sqrt (π.measure Sᶜ / π.measure S)) ^ 2 =
        (Real.sqrt (π.measure Sᶜ / π.measure S) +
          Real.sqrt (π.measure S / π.measure Sᶜ)) ^ 2 by ring, hdiff_sq]
    · simp [ht, hh]
  rw [hsum_eq]
  have hflow_eq : ∑ e ∈ G.arcsBetween S Sᶜ, x e = ∑ e ∈ G.arcsBetween Sᶜ S, x e :=
    hx.cut_flow_eq S
  have hflow_le_S : ∑ e ∈ G.arcsBetween S Sᶜ, x e ≤ cutCost G c S :=
    hx.cut_flow_le_cutCost S
  have hflow_le_Sc : ∑ e ∈ G.arcsBetween S Sᶜ, x e ≤ cutCost G c Sᶜ := by
    rw [hflow_eq]
    have h := hx.cut_flow_le_cutCost Sᶜ
    simpa [compl_compl] using h
  have hflow_le_min :
      ∑ e ∈ G.arcsBetween S Sᶜ, x e ≤ min (cutCost G c S) (cutCost G c Sᶜ) :=
    le_min hflow_le_S hflow_le_Sc
  have hmin_le_pq : min p q / 2 ≤ p * q := by
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq]
      nlinarith
    · rw [min_eq_right hqp]
      nlinarith
  have hmin_pos : 0 < min p q := lt_min hp hq
  have hmin_cut_nonneg : 0 ≤ min (cutCost G c S) (cutCost G c Sᶜ) :=
    le_min (cutCost_nonneg G c S) (cutCost_nonneg G c Sᶜ)
  calc
    ((∑ e ∈ G.arcsBetween S Sᶜ, x e) + (∑ e ∈ G.arcsBetween Sᶜ S, x e)) * (1 / (p * q))
        = (2 * ∑ e ∈ G.arcsBetween S Sᶜ, x e) / (p * q) := by
          rw [← hflow_eq]; ring
    _ ≤ (2 * min (cutCost G c S) (cutCost G c Sᶜ)) / (p * q) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hpq_pos)
          linarith
    _ ≤ (2 * min (cutCost G c S) (cutCost G c Sᶜ)) / (min p q / 2) := by
          exact div_le_div_of_nonneg_left (by linarith) (by linarith) hmin_le_pq
    _ = 4 * expansion G π c S := by
          unfold expansion
          change 2 * min (cutCost G c S) (cutCost G c Sᶜ) / (min p q / 2) =
            4 * (min (cutCost G c S) (cutCost G c Sᶜ) / min p q)
          field_simp [ne_of_gt hmin_pos]; ring

/-- **Lemma 2.1 (per-cut form)**: every `α`-balanced cut `S` gives
`γ_{1/α}(G, π, c) ≤ 4 ψ⃗_{π,c}(S)`. -/
theorem gammaKappa_le_four_expansion {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {α : ℝ} (hα : 0 < α) {S : Finset (Fin n)}
    (hS : α ≤ π.measure S) (hSc : α ≤ π.measure Sᶜ) :
    gammaKappa G π c (1 / α) ≤ 4 * expansion G π c S :=
  (gammaKappa_le_of_balanced G π c (cutIndicator_isBalanced π S hα hS hSc)).trans
    (embedCost_cutIndicator_le G π c S (hα.trans_le hS) (hα.trans_le hSc))

/-- **Lemma 2.1**: whenever an `α`-balanced cut exists (`α > 0`),
`γ_{1/α}(G, π, c) ≤ 4 ψ⃗_α(G, π, c)`. -/
theorem gammaKappa_le_four_balancedExpansion {n m : ℕ} (G : Digraph n m)
    (π : ProbMeasure n) (c : Capacities G) {α : ℝ} (hα : 0 < α)
    (hex : ∃ S : Finset (Fin n), α ≤ π.measure S ∧ α ≤ π.measure Sᶜ) :
    gammaKappa G π c (1 / α) ≤ 4 * balancedExpansion α G π c := by
  obtain ⟨S₀, hS₀, hS₀c⟩ := hex
  have hle : gammaKappa G π c (1 / α) / 4 ≤ balancedExpansion α G π c := by
    unfold balancedExpansion
    refine le_csInf ?_ ?_
    · exact ⟨expansion G π c S₀, S₀, hS₀, hS₀c, rfl⟩
    · rintro r ⟨S, hS, hSc, rfl⟩
      linarith [gammaKappa_le_four_expansion G π c hα hS hSc]
  linarith

/-! ## LP Dual Certificates and Weak Duality (Definition 7.2 / Lemma 7.3) -/

/-- A dual LP certificate `(yV, yE, φ)` for arc lengths `ℓ` (Definition 7.2). -/
structure IsDualCert {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) (yV : Fin n → ℝ) (yE : Fin m → ℝ)
    (φ : Fin n → ℝ) : Prop where
  /-- Nonnegative vertex dual variables. -/
  yV_nonneg : ∀ v, 0 ≤ yV v
  /-- Nonnegative arc dual variables. -/
  yE_nonneg : ∀ e, 0 ≤ yE e
  /-- Infinite-capacity vertices carry zero dual weight. -/
  yV_zero_of_inf : ∀ v, c.cV v = none → yV v = 0
  /-- Infinite-capacity arcs carry zero dual weight. -/
  yE_zero_of_inf : ∀ e, c.cE e = none → yE e = 0
  /-- Dual covering constraint `ℓ(uv) ≤ y(v) + y(uv) + φ(u) - φ(v)`. -/
  cover : ∀ e, ℓ e ≤ yV (G.head e) + yE e + φ (G.tail e) - φ (G.head e)

/-- Dual certificate cost `⟨c, y⟩ = ∑_v c(v) y(v) + ∑_e c(e) y(e)`. -/
def dualObj {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (yV : Fin n → ℝ) (yE : Fin m → ℝ) : ℝ :=
  (∑ v : Fin n, (c.cV v).toReal * yV v) + (∑ e : Fin m, (c.cE e).toReal * yE e)

/-- Optimal dual certificate cost `inf { ⟨c, y⟩ : (y, φ) is a certificate for ℓ }`. -/
noncomputable def dualCost {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ yV yE φ, IsDualCert G c ℓ yV yE φ ∧ r = dualObj G c yV yE }

theorem dualObj_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} {yV : Fin n → ℝ} {yE : Fin m → ℝ} {φ : Fin n → ℝ}
    (hcert : IsDualCert G c ℓ yV yE φ) :
    0 ≤ dualObj G c yV yE := by
  unfold dualObj
  apply add_nonneg
  · exact Finset.sum_nonneg (fun v _ =>
      mul_nonneg (Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cV_pos v))) (hcert.yV_nonneg v))
  · exact Finset.sum_nonneg (fun e _ =>
      mul_nonneg (Cap.toReal_nonneg (Cap.isNonneg_of_isPos (c.cE_pos e))) (hcert.yE_nonneg e))

theorem dualCert_set_bddBelow {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) :
    BddBelow { r : ℝ | ∃ yV yE φ, IsDualCert G c ℓ yV yE φ ∧ r = dualObj G c yV yE } := by
  refine ⟨0, ?_⟩
  rintro r ⟨yV, yE, φ, hcert, rfl⟩
  exact dualObj_nonneg G c hcert

theorem dualCert_set_nonempty {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) :
    { r : ℝ | ∃ yV yE φ, IsDualCert G c ℓ yV yE φ ∧ r = dualObj G c yV yE }.Nonempty := by
  let M : ℝ := ∑ e : Fin m, max (ℓ e) 0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun e _ => le_max_right _ _)
  let yV : Fin n → ℝ := fun v => if (c.cV v).isSome then M else 0
  let yE : Fin m → ℝ := fun e => if (c.cE e).isSome then M else 0
  refine ⟨dualObj G c yV yE, yV, yE, 0, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v; dsimp [yV]; split_ifs <;> linarith
  · intro e; dsimp [yE]; split_ifs <;> linarith
  · intro v hv; simp [yV, hv]
  · intro e he; simp [yE, he]
  · intro e
    have hleM : ℓ e ≤ M := by
      have h1 : ℓ e ≤ max (ℓ e) 0 := le_max_left _ _
      have h2 : max (ℓ e) 0 ≤ M :=
        Finset.single_le_sum (fun e' _ => le_max_right (ℓ e') 0) (Finset.mem_univ e)
      exact h1.trans h2
    have hyV_nonneg : 0 ≤ yV (G.head e) := by dsimp [yV]; split_ifs <;> linarith
    have hyE_nonneg : 0 ≤ yE e := by dsimp [yE]; split_ifs <;> linarith
    simp only [Pi.zero_apply, add_zero, sub_zero]
    rcases c.arc_finite e with hce | hcv
    · have hyE : yE e = M := if_pos hce
      linarith
    · have hyV : yV (G.head e) = M := if_pos hcv
      linarith

/-- **Weak Duality (certificate form)**: for any feasible dual certificate `(yV, yE, φ)`
for `ℓ`, `circCost G c ℓ ≤ dualObj G c yV yE`. -/
theorem circCost_le_dualObj {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    {ℓ : Fin m → ℝ} {yV : Fin n → ℝ} {yE : Fin m → ℝ} {φ : Fin n → ℝ}
    (hcert : IsDualCert G c ℓ yV yE φ) :
    circCost G c ℓ ≤ dualObj G c yV yE := by
  apply circCost_le
  intro x hx
  have h1 : ∑ e : Fin m, x e * ℓ e ≤
      ∑ e : Fin m, x e * (yV (G.head e) + yE e + φ (G.tail e) - φ (G.head e)) :=
    Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hcert.cover e) (hx.nonneg e))
  have hsplit : ∑ e : Fin m, x e * (yV (G.head e) + yE e + φ (G.tail e) - φ (G.head e)) =
      (∑ e : Fin m, x e * yV (G.head e)) + (∑ e : Fin m, x e * yE e) +
        (∑ e : Fin m, x e * (φ (G.tail e) - φ (G.head e))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hsplit, hx.sum_potential_diff φ, add_zero, ← G.sum_inFlow_mul x yV] at h1
  have hV : ∑ v : Fin n, yV v * G.inFlow x v ≤ ∑ v : Fin n, (c.cV v).toReal * yV v := by
    apply Finset.sum_le_sum
    intro v _
    cases hv : c.cV v with
    | none =>
      rw [hcert.yV_zero_of_inf v hv]
      simp
    | some r =>
      have hcap : G.inFlow x v ≤ r := by
        have := hx.capV v
        rwa [hv] at this
      rw [Cap.toReal_some, mul_comm (yV v)]
      exact mul_le_mul_of_nonneg_right hcap (hcert.yV_nonneg v)
  have hE : ∑ e : Fin m, x e * yE e ≤ ∑ e : Fin m, (c.cE e).toReal * yE e := by
    apply Finset.sum_le_sum
    intro e _
    cases he : c.cE e with
    | none =>
      rw [hcert.yE_zero_of_inf e he]
      simp
    | some r =>
      have hcap : x e ≤ r := by
        have := hx.capE e
        rwa [he] at this
      rw [Cap.toReal_some]
      exact mul_le_mul_of_nonneg_right hcap (hcert.yE_nonneg e)
  unfold dualObj
  linarith

/-- **Weak Duality**: `circCost G c ℓ ≤ dualCost G c ℓ`. -/
theorem circCost_le_dualCost {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (ℓ : Fin m → ℝ) :
    circCost G c ℓ ≤ dualCost G c ℓ := by
  apply le_csInf (dualCert_set_nonempty G c ℓ)
  rintro r ⟨yV, yE, φ, hcert, rfl⟩
  exact circCost_le_dualObj G c hcert

/-- **Weak Duality for embeddings**: `embedCost G c f ≤ dualCost G c (sqDist f)`. -/
theorem embedCost_le_dualCost {n m k : ℕ} (G : Digraph n m) (c : Capacities G)
    (f : Fin n → Fin k → ℝ) :
    embedCost G c f ≤ dualCost G c (fun e => sqDist f (G.tail e) (G.head e)) :=
  circCost_le_dualCost G c _

/-! ## Helper Scaling Lemmas for `sSup` and `sInf` -/

private theorem sSup_two_mul {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup { r : ℝ | ∃ s ∈ S, r = 2 * s } = 2 * sSup S := by
  have hne' : { r : ℝ | ∃ s ∈ S, r = 2 * s }.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨2 * s, s, hs, rfl⟩
  have hbdd' : BddAbove { r : ℝ | ∃ s ∈ S, r = 2 * s } := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨2 * M, ?_⟩
    rintro r ⟨s, hs, rfl⟩
    have := hM hs
    linarith
  apply le_antisymm
  · apply csSup_le hne'
    rintro r ⟨s, hs, rfl⟩
    have := le_csSup hbdd hs
    linarith
  · have hle : sSup S ≤ sSup { r : ℝ | ∃ s ∈ S, r = 2 * s } / 2 := by
      apply csSup_le hne
      intro s hs
      have := le_csSup hbdd' ⟨s, hs, rfl⟩
      linarith
    linarith

private theorem sInf_two_mul {S : Set ℝ} (hbdd : BddBelow S) :
    sInf { r : ℝ | ∃ s ∈ S, r = 2 * s } = 2 * sInf S := by
  by_cases hne : S.Nonempty
  · have hne' : { r : ℝ | ∃ s ∈ S, r = 2 * s }.Nonempty := by
      obtain ⟨s, hs⟩ := hne
      exact ⟨2 * s, s, hs, rfl⟩
    have hbdd' : BddBelow { r : ℝ | ∃ s ∈ S, r = 2 * s } := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨2 * M, ?_⟩
      rintro r ⟨s, hs, rfl⟩
      have := hM hs
      linarith
    apply le_antisymm
    · have hle : sInf { r : ℝ | ∃ s ∈ S, r = 2 * s } / 2 ≤ sInf S := by
        apply le_csInf hne
        intro s hs
        have := csInf_le hbdd' ⟨s, hs, rfl⟩
        linarith
      linarith
    · apply le_csInf hne'
      rintro r ⟨s, hs, rfl⟩
      have := csInf_le hbdd hs
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [Real.sInf_empty]

/-! ## Bidirected Realizations and Observation 10.1 -/

/-- A directed graph `G` is a bidirected realization of a simple graph `Γ` if its arcs
are in bijection with ordered adjacent pairs `(u, v)` of `Γ`. -/
structure IsBidirectedOf {n m : ℕ} (G : Digraph n m) (Γ : SimpleGraph (Fin n)) : Prop where
  /-- Every arc of `G` connects adjacent vertices of `Γ`. -/
  adj_of_arc : ∀ e, Γ.Adj (G.tail e) (G.head e)
  /-- Every ordered adjacent pair `(u, v)` of `Γ` is realized by an arc of `G`. -/
  exists_arc : ∀ u v, Γ.Adj u v → ∃ e, G.tail e = u ∧ G.head e = v
  /-- No parallel arcs: `(tail, head)` is injective. -/
  injective : ∀ e₁ e₂, G.tail e₁ = G.tail e₂ → G.head e₁ = G.head e₂ → e₁ = e₂

open Classical in
/-- Canonical bidirected realization of a simple graph `Γ` on `Fin n`. -/
noncomputable def bidirectedDigraph {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    Digraph n (Fintype.card { p : Fin n × Fin n // Γ.Adj p.1 p.2 }) where
  tail e := ((Fintype.equivFin { p : Fin n × Fin n // Γ.Adj p.1 p.2 }).symm e).1.1
  head e := ((Fintype.equivFin { p : Fin n × Fin n // Γ.Adj p.1 p.2 }).symm e).1.2

open Classical in
theorem isBidirectedOf_bidirectedDigraph {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    IsBidirectedOf (bidirectedDigraph Γ) Γ where
  adj_of_arc e := ((Fintype.equivFin { p : Fin n × Fin n // Γ.Adj p.1 p.2 }).symm e).2
  exists_arc u v huv := by
    refine ⟨Fintype.equivFin { p : Fin n × Fin n // Γ.Adj p.1 p.2 } ⟨(u, v), huv⟩, ?_, ?_⟩
    · simp [bidirectedDigraph]
    · simp [bidirectedDigraph]
  injective e₁ e₂ ht hh := by
    apply (Fintype.equivFin { p : Fin n × Fin n // Γ.Adj p.1 p.2 }).symm.injective
    apply Subtype.ext
    exact Prod.ext ht hh

/-- Vertex-cost capacities `c_V(v) = w(v) > 0`, `c_E = ∞` on a digraph `G`. -/
def vertexCostCapacities {n m : ℕ} (G : Digraph n m) (w : Fin n → ℝ)
    (hw : ∀ v, 0 < w v) : Capacities G where
  cV v := some (w v)
  cE _ := none
  cV_pos v := hw v
  cE_pos _ := trivial
  arc_finite _ := Or.inr rfl

/-- Undirected dual pair feasibility (`eigen-formal` / Observation 10.1):
`y ≥ 0` and `‖f(u) - f(v)‖₂² ≤ y(u) + y(v)` for every edge `{u, v}` of `Γ`. -/
def IsFeasibleDualPair {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (f : Fin n → Fin k → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ v, 0 ≤ y v) ∧ ∀ u v, Γ.Adj u v → sqDist f u v ≤ y u + y v

/-- **Observation 10.1 (certificate construction)**: if `y` is an undirected feasible dual
pair for `f` on `Γ`, then `(2y, 0, y)` is a directed dual certificate of cost
`2 ∑_v w(v) y(v)`. -/
theorem isDualCert_of_isFeasibleDualPair {n m k : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hadj : ∀ e, Γ.Adj (G.tail e) (G.head e))
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v) {f : Fin n → Fin k → ℝ} {y : Fin n → ℝ}
    (hy : IsFeasibleDualPair Γ f y) :
    IsDualCert G (vertexCostCapacities G w hw)
      (fun e => sqDist f (G.tail e) (G.head e)) (fun v => 2 * y v) 0 y where
  yV_nonneg v := by linarith [hy.1 v]
  yE_nonneg _ := le_rfl
  yV_zero_of_inf v h := by simp [vertexCostCapacities] at h
  yE_zero_of_inf _ _ := rfl
  cover e := by
    have hcov := hy.2 (G.tail e) (G.head e) (hadj e)
    simp only [Pi.zero_apply, add_zero]
    linarith

/-- **Observation 10.1 (upper bound)**: for any undirected feasible dual pair `(f, y)` on
`Γ` (`y ≥ 0` and `∀ u v, Γ.Adj u v → sqDist f u v ≤ y u + y v`),
`embedCost G c f ≤ 2 ∑_v w(v) y(v)`. -/
theorem embedCost_le_two_dualPair {n m k : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hadj : ∀ e, Γ.Adj (G.tail e) (G.head e))
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v) {f : Fin n → Fin k → ℝ} {y : Fin n → ℝ}
    (hy : IsFeasibleDualPair Γ f y) :
    embedCost G (vertexCostCapacities G w hw) f ≤ 2 * ∑ v : Fin n, w v * y v := by
  have hcert := isDualCert_of_isFeasibleDualPair hadj hw hy
  have hweak := circCost_le_dualObj G (vertexCostCapacities G w hw) hcert
  have hobj : dualObj G (vertexCostCapacities G w hw) (fun v => 2 * y v) 0 =
      2 * ∑ v : Fin n, w v * y v := by
    unfold dualObj vertexCostCapacities
    simp only [Cap.toReal_some, Cap.toReal_none, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  exact hweak.trans_eq hobj

/-- **Observation 10.1 (reverse direction)**: on a bidirected graph `G` of `Γ`, every
directed certificate `(yV, yE, φ)` for `f` yields an undirected feasible dual pair
`y = yV / 2` with `dualObj = 2 ∑_v w(v) y(v)`. -/
theorem isFeasibleDualPair_of_isDualCert {n m k : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v) {f : Fin n → Fin k → ℝ}
    {yV : Fin n → ℝ} {yE : Fin m → ℝ} {φ : Fin n → ℝ}
    (hcert : IsDualCert G (vertexCostCapacities G w hw)
      (fun e => sqDist f (G.tail e) (G.head e)) yV yE φ) :
    IsFeasibleDualPair Γ f (fun v => yV v / 2) ∧
      dualObj G (vertexCostCapacities G w hw) yV yE =
        2 * ∑ v : Fin n, w v * (yV v / 2) := by
  have hyE0 : ∀ e, yE e = 0 := fun e => hcert.yE_zero_of_inf e rfl
  refine ⟨⟨fun v => by linarith [hcert.yV_nonneg v], ?_⟩, ?_⟩
  · intro u v huv
    obtain ⟨e₁, ht₁, hh₁⟩ := hbi.exists_arc u v huv
    obtain ⟨e₂, ht₂, hh₂⟩ := hbi.exists_arc v u huv.symm
    have hc₁ := hcert.cover e₁
    have hc₂ := hcert.cover e₂
    rw [ht₁, hh₁, hyE0 e₁] at hc₁
    rw [ht₂, hh₂, hyE0 e₂, sqDist_symm f v u] at hc₂
    linarith
  · unfold dualObj vertexCostCapacities
    simp only [Cap.toReal_some, Cap.toReal_none, zero_mul, Finset.sum_const_zero,
      add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring

/-- **Observation 10.1 (exact dual identity)**: on a bidirected graph `G` of `Γ` with
vertex costs `w`, the optimal directed LP dual cost equals twice the infimum over
undirected feasible dual pairs. -/
theorem dualCost_vertexCost_eq_two_inf_dualPair {n m k : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v) (f : Fin n → Fin k → ℝ) :
    dualCost G (vertexCostCapacities G w hw) (fun e => sqDist f (G.tail e) (G.head e)) =
      2 * sInf { r : ℝ | ∃ y : Fin n → ℝ,
        IsFeasibleDualPair Γ f y ∧ r = ∑ v : Fin n, w v * y v } := by
  have hbdd : BddBelow { r : ℝ | ∃ y : Fin n → ℝ,
      IsFeasibleDualPair Γ f y ∧ r = ∑ v : Fin n, w v * y v } := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (hw v)) (hy.1 v))
  rw [← sInf_two_mul hbdd]
  unfold dualCost
  congr 1
  ext r
  constructor
  · rintro ⟨yV, yE, φ, hcert, rfl⟩
    obtain ⟨hpair, hobj⟩ := isFeasibleDualPair_of_isDualCert hbi hw hcert
    exact ⟨∑ v : Fin n, w v * (yV v / 2), ⟨fun v => yV v / 2, hpair, rfl⟩, hobj⟩
  · rintro ⟨s, ⟨y, hpair, rfl⟩, rfl⟩
    refine ⟨fun v => 2 * y v, 0, y,
      isDualCert_of_isFeasibleDualPair hbi.adj_of_arc hw hpair, ?_⟩
    unfold dualObj vertexCostCapacities
    simp only [Cap.toReal_some, Cap.toReal_none, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring

/-! ## Reweighted Eigenvalues `λ₂*` and Observation 9.1 -/

/-- A `π`-admissible symmetric edge weighting `w` on an undirected simple graph `Γ`:
`w(u, v) = w(v, u) ≥ 0`, supported on edges of `Γ`, with weighted degree
`∑_u w(u, v) ≤ π(v)` for every vertex `v` (§11). -/
structure IsAdmissibleWeight {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (w : Fin n → Fin n → ℝ) : Prop where
  /-- Edge weights are nonnegative. -/
  nonneg : ∀ u v, 0 ≤ w u v
  /-- Edge weights are symmetric. -/
  symm : ∀ u v, w u v = w v u
  /-- Supported only on edges of `Γ`. -/
  support : ∀ u v, ¬ Γ.Adj u v → w u v = 0
  /-- Weighted degree at every vertex is at most `π(v)`. -/
  deg_le : ∀ v, ∑ u : Fin n, w u v ≤ π v

/-- The set of `π`-admissible symmetric edge weightings on `Γ`. -/
def AdmissibleWeights {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n) :
    Set (Fin n → Fin n → ℝ) :=
  { w | IsAdmissibleWeight Γ π w }

theorem zero_mem_admissibleWeights {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n) :
    (fun _ _ => (0 : ℝ)) ∈ AdmissibleWeights Γ π where
  nonneg _ _ := le_rfl
  symm _ _ := rfl
  support _ _ _ := rfl
  deg_le v := by simp [le_of_lt (π.pos v)]

/-- Dirichlet energy `(1/2) ∑_{u, v} w(u, v) ‖f(u) - f(v)‖₂²` of an embedding `f`. -/
noncomputable def dirichletEnergy {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (f : Fin n → Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, w u v * sqDist f u v

/-- 1D Laplacian quadratic form `(1/2) ∑_{u, v} w(u, v) (g(u) - g(v))²`. -/
noncomputable def dirichletEnergy1D {n : ℕ} (w : Fin n → Fin n → ℝ) (g : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, w u v * (g u - g v) ^ 2

theorem dirichletEnergy1D_nonneg {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (g : Fin n → ℝ) :
    0 ≤ dirichletEnergy1D w g := by
  unfold dirichletEnergy1D
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun u _ =>
    Finset.sum_nonneg (fun v _ => mul_nonneg (hw u v) (sq_nonneg _)))

theorem dirichletEnergy_eq_sum_coords {n k : ℕ} (w : Fin n → Fin n → ℝ)
    (f : Fin n → Fin k → ℝ) :
    dirichletEnergy w f = ∑ j : Fin k, dirichletEnergy1D w (fun v => f v j) := by
  unfold dirichletEnergy dirichletEnergy1D sqDist
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  calc
    ∑ u : Fin n, ∑ v : Fin n, ∑ j : Fin k, w u v * (f u j - f v j) ^ 2
        = ∑ u : Fin n, ∑ j : Fin k, ∑ v : Fin n, w u v * (f u j - f v j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
    _ = ∑ j : Fin k, ∑ u : Fin n, ∑ v : Fin n, w u v * (f u j - f v j) ^ 2 :=
          Finset.sum_comm

/-- Maximum Dirichlet energy of an embedding `f` over `π`-admissible weightings of `Γ`. -/
noncomputable def supDirichletEnergy {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π, r = dirichletEnergy w f }

/-- Reweighted second eigenvalue `λ₂*(Γ, π)` in SDP/vector form
`inf_{f unit centred} sup_{w admissible} E_w(f)` ([KLT22, Prop. 3.1], Obs. 9.1). -/
noncomputable def lambda2Star {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n) : ℝ :=
  sInf { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
    IsUnitEmbedding π f ∧ r = supDirichletEnergy Γ π f }

/-- Second eigenvalue `λ₂(Π⁻¹/² L_w Π⁻¹/²)` via the centred Rayleigh quotient. -/
noncomputable def lambda2OfWeight {n : ℕ} (π : ProbMeasure n)
    (w : Fin n → Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ g : Fin n → ℝ,
    (∑ v : Fin n, π v * g v = 0) ∧
    (∑ v : Fin n, π v * (g v) ^ 2 = 1) ∧
    r = dirichletEnergy1D w g }

/-- Primal Rayleigh-quotient reweighted second eigenvalue
`sup_{w admissible} λ₂(Π⁻¹/² L_w Π⁻¹/²)`. -/
noncomputable def lambda2Rayleigh {n : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) : ℝ :=
  sSup { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π, r = lambda2OfWeight π w }

/-! ### Circulation ↔ Admissible Weighting Correspondence -/

/-- Aggregate arc flow matrix `A_{uv} = ∑_{e : tail e = u, head e = v} x(e)`. -/
def arcFlowMatrix {n m : ℕ} (G : Digraph n m) (x : Fin m → ℝ) (u v : Fin n) : ℝ :=
  ∑ e : Fin m, if G.tail e = u ∧ G.head e = v then x e else 0

theorem sum_arcFlowMatrix_left {n m : ℕ} (G : Digraph n m) (x : Fin m → ℝ) (v : Fin n) :
    ∑ u : Fin n, arcFlowMatrix G x u v = G.inFlow x v := by
  unfold arcFlowMatrix Digraph.inFlow Digraph.inArcs
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hh : G.head e = v
  · rw [if_pos hh, Finset.sum_eq_single (G.tail e)]
    · simp [hh]
    · intro u _ hu
      simp [Ne.symm hu]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hh]
    apply Finset.sum_eq_zero
    intro u _
    simp [hh]

theorem sum_arcFlowMatrix_right {n m : ℕ} (G : Digraph n m) (x : Fin m → ℝ) (u : Fin n) :
    ∑ v : Fin n, arcFlowMatrix G x u v = G.outFlow x u := by
  unfold arcFlowMatrix Digraph.outFlow Digraph.outArcs
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e = u
  · rw [if_pos ht, Finset.sum_eq_single (G.head e)]
    · simp [ht]
    · intro v _ hv
      simp [Ne.symm hv]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro v _
    simp [ht]

theorem sum_arcFlowMatrix_mul {n m : ℕ} (G : Digraph n m) (x : Fin m → ℝ)
    (h : Fin n → Fin n → ℝ) :
    ∑ u : Fin n, ∑ v : Fin n, arcFlowMatrix G x u v * h u v =
      ∑ e : Fin m, x e * h (G.tail e) (G.head e) := by
  unfold arcFlowMatrix
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ v : Fin n, ∑ u : Fin n, ∑ e : Fin m,
        (if G.tail e = u ∧ G.head e = v then x e else 0) * h u v
        = ∑ v : Fin n, ∑ e : Fin m, ∑ u : Fin n,
            (if G.tail e = u ∧ G.head e = v then x e else 0) * h u v := by
          apply Finset.sum_congr rfl
          intro v _
          exact Finset.sum_comm
    _ = ∑ e : Fin m, ∑ v : Fin n, ∑ u : Fin n,
          (if G.tail e = u ∧ G.head e = v then x e else 0) * h u v := Finset.sum_comm
    _ = ∑ e : Fin m, x e * h (G.tail e) (G.head e) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.sum_eq_single (G.head e)]
          · rw [Finset.sum_eq_single (G.tail e)]
            · simp
            · intro u _ hu
              simp [Ne.symm hu]
            · intro hab
              exact absurd (Finset.mem_univ _) hab
          · intro v _ hv
            apply Finset.sum_eq_zero
            intro u _
            simp [Ne.symm hv]
          · intro hab
            exact absurd (Finset.mem_univ _) hab

/-- Symmetrized edge weighting `w(u, v) = (A_{uv} + A_{vu}) / 2` induced by a
circulation `x` on a digraph `G`. -/
noncomputable def symmWeightOfCirculation {n m : ℕ} (G : Digraph n m) (x : Fin m → ℝ)
    (u v : Fin n) : ℝ :=
  (arcFlowMatrix G x u v + arcFlowMatrix G x v u) / 2

/-- Directed Eulerian symmetrization identity (Observation 9.1): for any digraph `G`,
flow `x`, and embedding `f`, the arc-weighted squared distance equals twice the
Dirichlet energy of the symmetrized flow matrix. -/
theorem sum_arc_sqDist_eq_two_dirichlet_symm {n m k : ℕ} (G : Digraph n m)
    (x : Fin m → ℝ) (f : Fin n → Fin k → ℝ) :
    ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e) =
      2 * dirichletEnergy (symmWeightOfCirculation G x) f := by
  unfold dirichletEnergy symmWeightOfCirculation
  rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
      (arcFlowMatrix G x u v + arcFlowMatrix G x v u) / 2 * sqDist f u v) =
      ((∑ u : Fin n, ∑ v : Fin n, arcFlowMatrix G x u v * sqDist f u v) +
        (∑ u : Fin n, ∑ v : Fin n, arcFlowMatrix G x v u * sqDist f u v)) / 2 by
    have hlin : ∀ u v : Fin n,
        (arcFlowMatrix G x u v + arcFlowMatrix G x v u) / 2 * sqDist f u v =
          (arcFlowMatrix G x u v * sqDist f u v +
            arcFlowMatrix G x v u * sqDist f u v) / 2 := fun _ _ => by ring
    simp_rw [hlin, ← Finset.sum_div, Finset.sum_add_distrib]
    ring]
  have hswap : ∑ u : Fin n, ∑ v : Fin n, arcFlowMatrix G x v u * sqDist f u v =
      ∑ u : Fin n, ∑ v : Fin n, arcFlowMatrix G x u v * sqDist f u v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    rw [sqDist_symm]
  rw [hswap, sum_arcFlowMatrix_mul]
  ring

theorem symmWeightOfCirculation_admissible {n m : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hadj : ∀ e, Γ.Adj (G.tail e) (G.head e))
    {π : ProbMeasure n} {x : Fin m → ℝ}
    (hx : IsCirculation G (vertexCapacities G π) x) :
    IsAdmissibleWeight Γ π (symmWeightOfCirculation G x) where
  nonneg u v := by
    unfold symmWeightOfCirculation arcFlowMatrix
    have h1 : 0 ≤ ∑ e : Fin m, if G.tail e = u ∧ G.head e = v then x e else 0 :=
      Finset.sum_nonneg (fun e _ => by
        split_ifs
        · exact hx.nonneg e
        · exact le_rfl)
    have h2 : 0 ≤ ∑ e : Fin m, if G.tail e = v ∧ G.head e = u then x e else 0 :=
      Finset.sum_nonneg (fun e _ => by
        split_ifs
        · exact hx.nonneg e
        · exact le_rfl)
    linarith
  symm u v := by
    unfold symmWeightOfCirculation
    ring
  support u v huv := by
    unfold symmWeightOfCirculation arcFlowMatrix
    have h1 : ∀ e : Fin m, ¬ (G.tail e = u ∧ G.head e = v) := by
      rintro e ⟨ht, hh⟩
      exact huv (ht ▸ hh ▸ hadj e)
    have h2 : ∀ e : Fin m, ¬ (G.tail e = v ∧ G.head e = u) := by
      rintro e ⟨ht, hh⟩
      exact huv (ht ▸ hh ▸ (hadj e).symm)
    simp [h1, h2]
  deg_le v := by
    unfold symmWeightOfCirculation
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_arcFlowMatrix_left,
      sum_arcFlowMatrix_right, ← hx.balanced v]
    have hcap : G.inFlow x v ≤ π v := hx.capV v
    linarith

theorem circulationOfWeight {n m : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {π : ProbMeasure n} {w : Fin n → Fin n → ℝ} (hw : IsAdmissibleWeight Γ π w) :
    IsCirculation G (vertexCapacities G π) (fun e => w (G.tail e) (G.head e)) := by
  have hmat : ∀ u v : Fin n,
      arcFlowMatrix G (fun e => w (G.tail e) (G.head e)) u v = w u v := by
    intro u v
    unfold arcFlowMatrix
    by_cases huv : Γ.Adj u v
    · obtain ⟨e₀, ht₀, hh₀⟩ := hbi.exists_arc u v huv
      rw [Finset.sum_eq_single e₀]
      · simp [ht₀, hh₀]
      · intro e _ he
        have hnot : ¬ (G.tail e = u ∧ G.head e = v) := by
          rintro ⟨ht, hh⟩
          exact he (hbi.injective e e₀ (ht.trans ht₀.symm) (hh.trans hh₀.symm))
        simp [hnot]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [hw.support u v huv]
      apply Finset.sum_eq_zero
      intro e _
      have hnot : ¬ (G.tail e = u ∧ G.head e = v) := by
        rintro ⟨ht, hh⟩
        exact huv (ht ▸ hh ▸ hbi.adj_of_arc e)
      simp [hnot]
  have hin : ∀ v : Fin n, G.inFlow (fun e => w (G.tail e) (G.head e)) v =
      ∑ u : Fin n, w u v := by
    intro v
    rw [← sum_arcFlowMatrix_left]
    exact Finset.sum_congr rfl (fun u _ => hmat u v)
  have hout : ∀ u : Fin n, G.outFlow (fun e => w (G.tail e) (G.head e)) u =
      ∑ v : Fin n, w u v := by
    intro u
    rw [← sum_arcFlowMatrix_right]
    exact Finset.sum_congr rfl (fun v _ => hmat u v)
  refine ⟨fun e => hw.nonneg _ _, fun _ => trivial, ?_, ?_⟩
  · intro v
    rw [hin v, hout v]
    exact Finset.sum_congr rfl (fun u _ => hw.symm u v)
  · intro v
    change G.inFlow (fun e => w (G.tail e) (G.head e)) v ≤ π v
    rw [hin v]
    exact hw.deg_le v

theorem sum_circulationOfWeight_eq_two_dirichlet {n m k : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {π : ProbMeasure n} {w : Fin n → Fin n → ℝ} (hw : IsAdmissibleWeight Γ π w)
    (f : Fin n → Fin k → ℝ) :
    ∑ e : Fin m, w (G.tail e) (G.head e) * sqDist f (G.tail e) (G.head e) =
      2 * dirichletEnergy w f := by
  have hmat : ∀ u v : Fin n,
      arcFlowMatrix G (fun e => w (G.tail e) (G.head e)) u v = w u v := by
    intro u v
    unfold arcFlowMatrix
    by_cases huv : Γ.Adj u v
    · obtain ⟨e₀, ht₀, hh₀⟩ := hbi.exists_arc u v huv
      rw [Finset.sum_eq_single e₀]
      · simp [ht₀, hh₀]
      · intro e _ he
        have hnot : ¬ (G.tail e = u ∧ G.head e = v) := by
          rintro ⟨ht, hh⟩
          exact he (hbi.injective e e₀ (ht.trans ht₀.symm) (hh.trans hh₀.symm))
        simp [hnot]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [hw.support u v huv]
      apply Finset.sum_eq_zero
      intro e _
      have hnot : ¬ (G.tail e = u ∧ G.head e = v) := by
        rintro ⟨ht, hh⟩
        exact huv (ht ▸ hh ▸ hbi.adj_of_arc e)
      simp [hnot]
  rw [← sum_arcFlowMatrix_mul G (fun e => w (G.tail e) (G.head e)) (sqDist f)]
  unfold dirichletEnergy
  have hcongr : ∑ u : Fin n, ∑ v : Fin n,
      arcFlowMatrix G (fun e => w (G.tail e) (G.head e)) u v * sqDist f u v =
      ∑ u : Fin n, ∑ v : Fin n, w u v * sqDist f u v := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [hmat u v]
  rw [hcongr]
  ring

theorem supDirichletEnergy_set_nonempty {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) :
    { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π, r = dirichletEnergy w f }.Nonempty :=
  ⟨0, fun _ _ => 0, zero_mem_admissibleWeights Γ π, by simp [dirichletEnergy]⟩

theorem supDirichletEnergy_set_bddAbove {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) :
    BddAbove { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π, r = dirichletEnergy w f } := by
  refine ⟨2 * normSq π f, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  unfold dirichletEnergy
  have hsq : ∀ u v : Fin n, sqDist f u v ≤ 2 * vecNormSq (f u) + 2 * vecNormSq (f v) := by
    intro u v
    unfold sqDist vecNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_nonneg (f u j + f v j)]
  have h1 : ∑ u : Fin n, ∑ v : Fin n, w u v * sqDist f u v ≤
      ∑ u : Fin n, ∑ v : Fin n, w u v * (2 * vecNormSq (f u) + 2 * vecNormSq (f v)) :=
    Finset.sum_le_sum (fun u _ =>
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hsq u v) (hw.nonneg u v)))
  have h2 : ∑ u : Fin n, ∑ v : Fin n, w u v * (2 * vecNormSq (f u) + 2 * vecNormSq (f v)) =
      2 * (∑ u : Fin n, (∑ v : Fin n, w u v) * vecNormSq (f u)) +
        2 * (∑ v : Fin n, (∑ u : Fin n, w u v) * vecNormSq (f v)) := by
    have hsplit : ∀ u : Fin n,
        ∑ v : Fin n, w u v * (2 * vecNormSq (f u) + 2 * vecNormSq (f v)) =
          (∑ v : Fin n, w u v) * (2 * vecNormSq (f u)) +
            ∑ v : Fin n, w u v * (2 * vecNormSq (f v)) := by
      intro u
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u v => w u v * (2 * vecNormSq (f v)))]
    simp_rw [← Finset.sum_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro u _; ring
    · apply Finset.sum_congr rfl; intro v _; ring
  have hdegL : ∑ u : Fin n, (∑ v : Fin n, w u v) * vecNormSq (f u) ≤ normSq π f := by
    unfold normSq
    apply Finset.sum_le_sum
    intro u _
    have hsym : ∑ v : Fin n, w u v = ∑ v : Fin n, w v u :=
      Finset.sum_congr rfl (fun v _ => hw.symm u v)
    rw [hsym]
    exact mul_le_mul_of_nonneg_right (hw.deg_le u) (vecNormSq_nonneg (f u))
  have hdegR : ∑ v : Fin n, (∑ u : Fin n, w u v) * vecNormSq (f v) ≤ normSq π f := by
    unfold normSq
    apply Finset.sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_right (hw.deg_le v) (vecNormSq_nonneg (f v))
  linarith

/-- Embedding-level identity for bidirected graphs:
`embedCost G (vertexCapacities G π) f = 2 * supDirichletEnergy Γ π f`. -/
theorem embedCost_bidirected_eq_two_sup_dirichlet {n m k : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) (f : Fin n → Fin k → ℝ) :
    embedCost G (vertexCapacities G π) f = 2 * supDirichletEnergy Γ π f := by
  rw [supDirichletEnergy,
    ← sSup_two_mul (supDirichletEnergy_set_nonempty Γ π f)
      (supDirichletEnergy_set_bddAbove Γ π f)]
  apply le_antisymm
  · apply embedCost_le
    intro x hx
    rw [sum_arc_sqDist_eq_two_dirichlet_symm G x f]
    have hbdd : BddAbove { r : ℝ | ∃ s ∈ { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π,
        r = dirichletEnergy w f }, r = 2 * s } := by
      obtain ⟨M, hM⟩ := supDirichletEnergy_set_bddAbove Γ π f
      refine ⟨2 * M, ?_⟩
      rintro r ⟨s, hs, rfl⟩
      linarith [hM hs]
    exact le_csSup hbdd
      ⟨dirichletEnergy (symmWeightOfCirculation G x) f,
        ⟨symmWeightOfCirculation G x,
          symmWeightOfCirculation_admissible hbi.adj_of_arc hx, rfl⟩, rfl⟩
  · have hne : { r : ℝ | ∃ s ∈ { r : ℝ | ∃ w ∈ AdmissibleWeights Γ π,
        r = dirichletEnergy w f }, r = 2 * s }.Nonempty := by
      obtain ⟨s, hs⟩ := supDirichletEnergy_set_nonempty Γ π f
      exact ⟨2 * s, s, hs, rfl⟩
    apply csSup_le hne
    rintro r ⟨s, ⟨w, hw, rfl⟩, rfl⟩
    rw [← sum_circulationOfWeight_eq_two_dirichlet hbi hw f]
    exact le_embedCost G (vertexCapacities G π) f (circulationOfWeight hbi hw)

/-- **Observation 9.1**: for any bidirected realization `G` of a simple graph `Γ`,
`γ_∞(G, π) = 2 λ₂*(Γ, π)`. -/
theorem gammaInfty_eq_two_lambda2Star {n m : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) (π : ProbMeasure n) :
    gammaInfty G π (vertexCapacities G π) = 2 * lambda2Star Γ π := by
  have hbdd : BddBelow { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsUnitEmbedding π f ∧ r = supDirichletEnergy Γ π f } := by
    refine ⟨0, ?_⟩
    rintro r ⟨f, _, rfl⟩
    have h0 : (0 : ℝ) ≤ supDirichletEnergy Γ π f :=
      le_csSup (supDirichletEnergy_set_bddAbove Γ π f)
        ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ π, by simp [dirichletEnergy]⟩
    exact h0
  rw [lambda2Star, ← sInf_two_mul hbdd]
  unfold gammaInfty
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨supDirichletEnergy Γ π f, ⟨f, hf, rfl⟩,
      embedCost_bidirected_eq_two_sup_dirichlet hbi π f⟩
  · rintro ⟨s, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, (embedCost_bidirected_eq_two_sup_dirichlet hbi π f).symm⟩

/-- **Observation 9.1 (Rayleigh-quotient lower bound)**: for `n ≥ 2` and any bidirected
realization `G` of `Γ`, twice the primal reweighted eigenvalue `λ₂(Π⁻¹/² L_w Π⁻¹/²)`
is bounded above by `γ_∞(G, π)`. -/
theorem two_lambda2Rayleigh_le_gammaInfty {n m : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) (π : ProbMeasure n)
    (hn : 2 ≤ n) :
    2 * lambda2Rayleigh Γ π ≤ gammaInfty G π (vertexCapacities G π) := by
  rw [gammaInfty_eq_two_lambda2Star hbi π]
  have hle : lambda2Rayleigh Γ π ≤ lambda2Star Γ π := by
    -- Construct a unit centred embedding using the indicator of `{0}` (since `n ≥ 2`).
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := by
      intro h
      have := congrArg Fin.val h
      simp [v0, v1] at this
    have hp : 0 < π.measure ({v0} : Finset (Fin n)) :=
      π.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
    have hq : 0 < π.measure (({v0} : Finset (Fin n))ᶜ) := by
      apply π.measure_pos_of_nonempty
      exact ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
    have hf0 : IsUnitEmbedding π (cutIndicator π {v0}) := by
      refine ⟨isCentred_embed1D π _ (cutIndicator1D_centred π {v0} hp hq), ?_⟩
      rw [cutIndicator, normSq_embed1D]
      exact cutIndicator1D_normSq π {v0} hp hq
    unfold lambda2Star
    refine le_csInf ?_ ?_
    · exact ⟨supDirichletEnergy Γ π (cutIndicator π {v0}), cutIndicator π {v0}, hf0, rfl⟩
    · rintro r ⟨f, hf, rfl⟩
      unfold lambda2Rayleigh
      refine csSup_le ?_ ?_
      · exact ⟨lambda2OfWeight π (fun _ _ => 0),
          fun _ _ => 0, zero_mem_admissibleWeights Γ π, rfl⟩
      · rintro lam ⟨w, hw, rfl⟩
        have hlam_le_E : lambda2OfWeight π w ≤ dirichletEnergy w f := by
          have hbdd_w : BddBelow { r : ℝ | ∃ g : Fin n → ℝ,
              (∑ v : Fin n, π v * g v = 0) ∧
              (∑ v : Fin n, π v * (g v) ^ 2 = 1) ∧
              r = dirichletEnergy1D w g } := by
            refine ⟨0, ?_⟩
            rintro r ⟨g, _, _, rfl⟩
            exact dirichletEnergy1D_nonneg hw.nonneg g
          rw [dirichletEnergy_eq_sum_coords]
          have hcoord : ∀ j : Fin n,
              (∑ v : Fin n, π v * (f v j) ^ 2) * lambda2OfWeight π w ≤
                dirichletEnergy1D w (fun v => f v j) := by
            intro j
            set sj : ℝ := ∑ v : Fin n, π v * (f v j) ^ 2
            have hsj_nonneg : 0 ≤ sj :=
              Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
            rcases eq_or_lt_of_le hsj_nonneg with hsj0 | hsj_pos
            · rw [← hsj0, zero_mul]
              exact dirichletEnergy1D_nonneg hw.nonneg _
            · let g : Fin n → ℝ := fun v => f v j / Real.sqrt sj
              have hg_cent : ∑ v : Fin n, π v * g v = 0 := by
                have hrewrite : ∑ v : Fin n, π v * g v =
                    (∑ v : Fin n, π v * f v j) / Real.sqrt sj := by
                  rw [Finset.sum_div]
                  apply Finset.sum_congr rfl
                  intro v _
                  dsimp [g]
                  ring
                rw [hrewrite, hf.1 j, zero_div]
              have hg_unit : ∑ v : Fin n, π v * (g v) ^ 2 = 1 := by
                have hrewrite : ∑ v : Fin n, π v * (g v) ^ 2 = sj / sj := by
                  calc
                    ∑ v : Fin n, π v * (g v) ^ 2
                        = ∑ v : Fin n, (π v * (f v j) ^ 2) / sj := by
                          apply Finset.sum_congr rfl
                          intro v _
                          dsimp [g]
                          rw [div_pow, Real.sq_sqrt (le_of_lt hsj_pos)]
                          ring
                    _ = sj / sj := by
                          rw [← Finset.sum_div]
                rw [hrewrite, div_self (ne_of_gt hsj_pos)]
              have hscale :
                  dirichletEnergy1D w (fun v => f v j) = sj * dirichletEnergy1D w g := by
                unfold dirichletEnergy1D
                rw [← mul_assoc, mul_comm sj (1 / 2 : ℝ), mul_assoc]
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro v _
                dsimp [g]
                rw [← sub_div, div_pow, Real.sq_sqrt (le_of_lt hsj_pos)]
                rw [show sj * (w u v * ((f u j - f v j) ^ 2 / sj)) =
                  (w u v * (f u j - f v j) ^ 2) * (sj / sj) by ring,
                  div_self (ne_of_gt hsj_pos), mul_one]
              rw [hscale]
              exact mul_le_mul_of_nonneg_left
                (csInf_le hbdd_w ⟨g, hg_cent, hg_unit, rfl⟩) (le_of_lt hsj_pos)
          have hsum_sj : ∑ j : Fin n, ∑ v : Fin n, π v * (f v j) ^ 2 = 1 := by
            rw [Finset.sum_comm]
            have hnorm : ∑ v : Fin n, ∑ j : Fin n, π v * (f v j) ^ 2 = normSq π f := by
              unfold normSq vecNormSq
              apply Finset.sum_congr rfl
              intro v _
              rw [Finset.mul_sum]
            rw [hnorm, hf.2]
          calc
            lambda2OfWeight π w = 1 * lambda2OfWeight π w := (one_mul _).symm
            _ = (∑ j : Fin n, ∑ v : Fin n, π v * (f v j) ^ 2) * lambda2OfWeight π w := by
                  rw [hsum_sj]
            _ = ∑ j : Fin n, (∑ v : Fin n, π v * (f v j) ^ 2) * lambda2OfWeight π w :=
                  Finset.sum_mul _ _ _
            _ ≤ ∑ j : Fin n, dirichletEnergy1D w (fun v => f v j) :=
                  Finset.sum_le_sum (fun j _ => hcoord j)
        exact hlam_le_E.trans
          (le_csSup (supDirichletEnergy_set_bddAbove Γ π f) ⟨w, hw, rfl⟩)
  linarith

end Formalgo.Algorithms.DirectedSpectralCuts.Math
