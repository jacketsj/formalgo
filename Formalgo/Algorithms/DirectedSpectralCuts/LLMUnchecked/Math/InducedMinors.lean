import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinorSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MetricRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.LineEmbeddingTransfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Optimization
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec

set_option linter.all false

/-!
# Induced Minors, `K_h^{(1)}`-Induced-Minor-Free Congestion Lower Bounds, and Separators

Self-contained, zero-axiom formalization of induced minors, 1-subdivided-clique-induced-minor-free
graphs (`IsKSubdivInducedMinorFree`), the symmetric Lovász Local Lemma on finite probability
spaces, the Korhonen–Lokshtanov concurrent-flow congestion lower bound, the unconditional
`O(h log n √(2m + n))` balanced component separator, the balanced `γ_{5/3}` bound under
hereditary average-distortion-`D` line embeddings, and the `HasCutOrCluster` rounding bridge to
`O(C_cc D h (log h + 1) √(2m + n))` (= `O(h log² h √m)` at `D = O(log h)`) separators:

1. **Induced Minors & `K_h^{(1)}`-Induced-Minor-Free Graphs**:
   `IsInducedMinorOf`, `IsInducedMinorFree`, `IsInducedMinorFree.comap`, `subdiv1Clique`,
   `IsKSubdivInducedMinorFree`, `IsKSubdivInducedMinorFree.comap`,
   `IsKSubdivInducedMinorFree.mono`.
2. **Symmetric Lovász Local Lemma on Finite Probability Spaces**:
   `symmetric_lovasz_local_lemma`, `symmetric_lovasz_local_lemma_exists`.
3. **Concurrent-Flow Congestion & Dual Vertex-Length Spread Lower Bound**:
   `kSubdivInducedMinorFree_exists_dualLengths_spread` — proved completely from scratch via
   the degree-≤-3 host graph (2-subdivision of the path-blown-up clique), finite product-space
   mutual independence, symmetric LLL, induced-minor model extraction, and compact convex
   minimization of the quadratic congestion energy `∑ (ν v)² / c v`.
4. **Unconditional Separator, `γ_{5/3}` Bound, and `HasCutOrCluster` Bridge**:
   `kSubdivInducedMinorFree_hasComponentSeparator_unconditional`,
   `HasHereditaryLineAvgDistortion`, `kSubdivInducedMinorFree_gamma_balanced_le`,
   `HasCutOrCluster`, `cutOrCluster_round_sep`,
   `tSpectralSolve_kSubdivInducedMinorFree_optimal_sep`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Induced Minors & `K_h^{(1)}`-Induced-Minor-Free Graphs -/

/-- A simple graph `H` on `Fin k` is an induced minor of `Γ` on `Fin n` if there are `k`
nonempty, pairwise disjoint, connected branch sets `B x ⊆ Fin n` whose exact inter-branch
adjacencies match `H.Adj`. -/
def IsInducedMinorOf {k n : ℕ} (H : SimpleGraph (Fin k)) (Γ : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin k → Finset (Fin n),
    (∀ x, (B x).Nonempty) ∧
    (∀ x y, x ≠ y → Disjoint (B x) (B y)) ∧
    (∀ x, (Γ.induce {v : Fin n | v ∈ B x}).Connected) ∧
    (∀ x y, x ≠ y → (H.Adj x y ↔ ∃ u ∈ B x, ∃ v ∈ B y, Γ.Adj u v))

/-- A graph `Γ` is `H`-induced-minor-free if `H` is not an induced minor of `Γ`. -/
def IsInducedMinorFree {k n : ℕ} (H : SimpleGraph (Fin k)) (Γ : SimpleGraph (Fin n)) : Prop :=
  ¬ IsInducedMinorOf H Γ

/-- `H`-induced-minor-freeness is hereditary under taking induced subgraphs `Γ.comap ι`. -/
theorem IsInducedMinorFree.comap {k n m : ℕ} {H : SimpleGraph (Fin k)}
    {Γ : SimpleGraph (Fin n)} (hfree : IsInducedMinorFree H Γ) (ι : Fin m ↪ Fin n) :
    IsInducedMinorFree H (Γ.comap ι) := by
  classical
  intro ⟨B, hne, hdisj, hconn, hadj⟩
  apply hfree
  refine ⟨fun x => (B x).image ι, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := hne x
    exact ⟨ι v, Finset.mem_image_of_mem ι hv⟩
  · intro x y hxy
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨v, hv, huv⟩ := Finset.mem_image.mp hw2
    have heq : u = v := ι.injective huv.symm
    subst heq
    exact Finset.disjoint_left.mp (hdisj x y hxy) hu hv
  · intro x
    obtain ⟨v₀, hv₀⟩ := hne x
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_)
      ⟨⟨ι v₀, Finset.mem_image_of_mem ι hv₀⟩⟩
    obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp a.2
    obtain ⟨v, hv, hvb⟩ := Finset.mem_image.mp b.2
    obtain ⟨p⟩ := (hconn x) ⟨u, hu⟩ ⟨v, hv⟩
    have hlift : ∀ {s t : {w : Fin m // w ∈ B x}}
        (q : ((Γ.comap ι).induce {w : Fin m | w ∈ B x}).Walk s t),
        (Γ.induce {w : Fin n | w ∈ (B x).image ι}).Reachable
          ⟨ι s.1, Finset.mem_image_of_mem ι s.2⟩
          ⟨ι t.1, Finset.mem_image_of_mem ι t.2⟩ := by
      intro s t q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons s₁ s₂ _ hstep _ ih =>
        have hadj' : (Γ.induce {w : Fin n | w ∈ (B x).image ι}).Adj
            ⟨ι s₁.1, Finset.mem_image_of_mem ι s₁.2⟩
            ⟨ι s₂.1, Finset.mem_image_of_mem ι s₂.2⟩ := hstep
        exact hadj'.reachable.trans ih
    have ha : (⟨ι u, Finset.mem_image_of_mem ι hu⟩ : {w : Fin n // w ∈ (B x).image ι}) = a :=
      Subtype.ext hua
    have hb : (⟨ι v, Finset.mem_image_of_mem ι hv⟩ : {w : Fin n // w ∈ (B x).image ι}) = b :=
      Subtype.ext hvb
    rw [← ha, ← hb]
    exact hlift p
  · intro x y hxy
    rw [hadj x y hxy]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      exact ⟨ι u, Finset.mem_image_of_mem ι hu, ι v, Finset.mem_image_of_mem ι hv, huv⟩
    · rintro ⟨u', hu', v', hv', huv'⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
      exact ⟨u, hu, v, hv, huv'⟩

/-- Ordered pairs `(i, j)` of vertices in `Fin h` with `i < j`, indexing the subdivision
vertices of `K_h^{(1)}`. -/
abbrev Subdiv1Pair (h : ℕ) := { p : Fin h × Fin h // p.1 < p.2 }

/-- Unindexed vertex type of the 1-subdivision `K_h^{(1)}` of `K_h`: original branch vertices
`Sum.inl i` and edge-subdivision vertices `Sum.inr p`. -/
abbrev Subdiv1Vert (h : ℕ) := Fin h ⊕ Subdiv1Pair h

/-- Raw 1-subdivision graph `K_h^{(1)}` on `Subdiv1Vert h`. -/
def subdiv1CliqueRaw (h : ℕ) : SimpleGraph (Subdiv1Vert h) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inr p => a = p.1.1 ∨ a = p.1.2
    | Sum.inr p, Sum.inl a => a = p.1.1 ∨ a = p.1.2
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

/-- Number of vertices of the 1-subdivision `K_h^{(1)}`. -/
noncomputable def subdiv1Card (h : ℕ) : ℕ := Fintype.card (Subdiv1Vert h)

/-- Canonical bijection between `Subdiv1Vert h` and `Fin (subdiv1Card h)`. -/
noncomputable def subdiv1Equiv (h : ℕ) : Subdiv1Vert h ≃ Fin (subdiv1Card h) :=
  Fintype.equivFin (Subdiv1Vert h)

/-- The 1-subdivision `K_h^{(1)}` of the complete graph `K_h`, indexed on
`Fin (subdiv1Card h)` so `IsInducedMinorOf` applies directly. -/
noncomputable def subdiv1Clique (h : ℕ) : SimpleGraph (Fin (subdiv1Card h)) :=
  (subdiv1CliqueRaw h).comap (subdiv1Equiv h).symm

/-- A graph `Γ` excludes `K_h^{(1)}` as an induced minor. -/
def IsKSubdivInducedMinorFree (h : ℕ) {n : ℕ} (Γ : SimpleGraph (Fin n)) : Prop :=
  IsInducedMinorFree (subdiv1Clique h) Γ

/-- `K_h^{(1)}`-induced-minor-freeness is hereditary under taking induced subgraphs. -/
theorem IsKSubdivInducedMinorFree.comap {h n m : ℕ} {Γ : SimpleGraph (Fin n)}
    (hfree : IsKSubdivInducedMinorFree h Γ) (ι : Fin m ↪ Fin n) :
    IsKSubdivInducedMinorFree h (Γ.comap ι) :=
  IsInducedMinorFree.comap hfree ι

/-- Helper: construct `IsInducedMinorOf (subdiv1Clique h) Γ` directly from branch sets
`B : Fin h → Finset (Fin n)` and subdivision sets `E : Subdiv1Pair h → Finset (Fin n)`. -/
private theorem isInducedMinorOf_subdiv1Clique_of_parts {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (B : Fin h → Finset (Fin n)) (E : Subdiv1Pair h → Finset (Fin n))
    (hB_ne : ∀ i, (B i).Nonempty)
    (hE_ne : ∀ p, (E p).Nonempty)
    (hB_conn : ∀ i, (Γ.induce {v : Fin n | v ∈ B i}).Connected)
    (hE_conn : ∀ p, (Γ.induce {v : Fin n | v ∈ E p}).Connected)
    (hBB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hEE_disj : ∀ p q, p ≠ q → Disjoint (E p) (E q))
    (hBE_disj : ∀ i p, Disjoint (B i) (E p))
    (hBB_nadj : ∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, ¬ Γ.Adj u v)
    (hEE_nadj : ∀ p q, p ≠ q → ∀ u ∈ E p, ∀ v ∈ E q, ¬ Γ.Adj u v)
    (hBE_adj : ∀ i p, (∃ u ∈ B i, ∃ v ∈ E p, Γ.Adj u v) ↔ i = p.1.1 ∨ i = p.1.2) :
    IsInducedMinorOf (subdiv1Clique h) Γ := by
  let parts : Subdiv1Vert h → Finset (Fin n) := Sum.elim B E
  refine ⟨fun x => parts ((subdiv1Equiv h).symm x), ?_, ?_, ?_, ?_⟩
  · intro x
    cases h0 : (subdiv1Equiv h).symm x with
    | inl i => simpa [parts, h0] using hB_ne i
    | inr p => simpa [parts, h0] using hE_ne p
  · intro x y hxy
    have hne : (subdiv1Equiv h).symm x ≠ (subdiv1Equiv h).symm y :=
      fun heq => hxy ((subdiv1Equiv h).symm.injective heq)
    cases hx : (subdiv1Equiv h).symm x with
    | inl i =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl j =>
        have hij : i ≠ j := fun heq => hne (by rw [hx, hy, heq])
        simpa [parts, hx, hy] using hBB_disj i j hij
      | inr p => simpa [parts, hx, hy] using hBE_disj i p
    | inr p =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl i => simpa [parts, hx, hy] using (hBE_disj i p).symm
      | inr q =>
        have hpq : p ≠ q := fun heq => hne (by rw [hx, hy, heq])
        simpa [parts, hx, hy] using hEE_disj p q hpq
  · intro x
    dsimp only
    cases h0 : (subdiv1Equiv h).symm x with
    | inl i => exact hB_conn i
    | inr p => exact hE_conn p
  · intro x y hxy
    have hne : (subdiv1Equiv h).symm x ≠ (subdiv1Equiv h).symm y :=
      fun heq => hxy ((subdiv1Equiv h).symm.injective heq)
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm x) ((subdiv1Equiv h).symm y) ↔ _
    cases hx : (subdiv1Equiv h).symm x with
    | inl i =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl j =>
        have hij : i ≠ j := fun heq => hne (by rw [hx, hy, heq])
        simp only [subdiv1CliqueRaw, parts, hx, hy, Sum.elim_inl, false_iff, not_exists]
        rintro u ⟨hu, v, hv, hadj⟩
        exact hBB_nadj i j hij u hu v hv hadj
      | inr p =>
        simpa [subdiv1CliqueRaw, parts, hx, hy] using (hBE_adj i p).symm
    | inr p =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl i =>
        have hsym : (∃ u ∈ E p, ∃ v ∈ B i, Γ.Adj u v) ↔ (∃ v ∈ B i, ∃ u ∈ E p, Γ.Adj v u) := by
          constructor
          · rintro ⟨u, hu, v, hv, hadj⟩; exact ⟨v, hv, u, hu, hadj.symm⟩
          · rintro ⟨v, hv, u, hu, hadj⟩; exact ⟨u, hu, v, hv, hadj.symm⟩
        simpa [subdiv1CliqueRaw, parts, hx, hy, hsym] using (hBE_adj i p).symm
      | inr q =>
        have hpq : p ≠ q := fun heq => hne (by rw [hx, hy, heq])
        simp only [subdiv1CliqueRaw, parts, hx, hy, Sum.elim_inr, false_iff, not_exists]
        rintro u ⟨hu, v, hv, hadj⟩
        exact hEE_nadj p q hpq u hu v hv hadj

/-- Monotonicity of `IsKSubdivInducedMinorFree`: excluding `K_h^{(1)}` implies excluding
`K_{h'}^{(1)}` for every `h ≤ h'`. -/
theorem IsKSubdivInducedMinorFree.mono {h h' n : ℕ} (hle : h ≤ h')
    {Γ : SimpleGraph (Fin n)} (hfree : IsKSubdivInducedMinorFree h Γ) :
    IsKSubdivInducedMinorFree h' Γ := by
  intro ⟨B', hne', hdisj', hconn', hadj'⟩
  apply hfree
  let liftV : Subdiv1Vert h → Subdiv1Vert h' :=
    Sum.map (Fin.castLE hle)
      (fun p => ⟨(Fin.castLE hle p.1.1, Fin.castLE hle p.1.2), p.2⟩)
  have hlift_inj : Function.Injective liftV := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [liftV, Sum.map_inl, Sum.inl.injEq] at hab
        exact congrArg Sum.inl (Fin.ext (by simpa [Fin.ext_iff] using hab))
      | inr q => simp [liftV] at hab
    | inr p =>
      cases b with
      | inl j => simp [liftV] at hab
      | inr q =>
        simp only [liftV, Sum.map_inr, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hab
        exact congrArg Sum.inr (Subtype.ext (Prod.ext
          (Fin.ext (by simpa [Fin.ext_iff] using hab.1))
          (Fin.ext (by simpa [Fin.ext_iff] using hab.2))))
  let emb : Fin (subdiv1Card h) → Fin (subdiv1Card h') :=
    fun x => subdiv1Equiv h' (liftV ((subdiv1Equiv h).symm x))
  have hemb_inj : Function.Injective emb :=
    (subdiv1Equiv h').injective.comp (hlift_inj.comp (subdiv1Equiv h).symm.injective)
  refine ⟨fun x => B' (emb x), fun x => hne' (emb x),
    fun x y hxy => hdisj' (emb x) (emb y) (fun h => hxy (hemb_inj h)),
    fun x => hconn' (emb x), fun x y hxy => ?_⟩
  have hraw : (subdiv1Clique h).Adj x y ↔ (subdiv1Clique h').Adj (emb x) (emb y) := by
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm x) ((subdiv1Equiv h).symm y) ↔
      (subdiv1CliqueRaw h').Adj ((subdiv1Equiv h').symm (emb x))
        ((subdiv1Equiv h').symm (emb y))
    simp only [emb, Equiv.symm_apply_apply]
    cases (subdiv1Equiv h).symm x with
    | inl i =>
      cases (subdiv1Equiv h).symm y with
      | inl j => simp [subdiv1CliqueRaw, liftV]
      | inr p =>
        simp only [subdiv1CliqueRaw, liftV, Sum.map_inl, Sum.map_inr]
        simp [Fin.ext_iff]
    | inr p =>
      cases (subdiv1Equiv h).symm y with
      | inl i =>
        simp only [subdiv1CliqueRaw, liftV, Sum.map_inl, Sum.map_inr]
        simp [Fin.ext_iff]
      | inr q => simp [subdiv1CliqueRaw, liftV]
  exact hraw.trans (hadj' (emb x) (emb y) (fun h => hxy (hemb_inj h)))

/-! ## Section 2: Symmetric Lovász Local Lemma on Finite Probability Spaces -/

/-- Bernoulli lower bound: `(1 - q) ^ k ≥ 1 - k * q` for `0 ≤ q ≤ 1`. -/
private theorem one_sub_pow_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * q ≤ (1 - q) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_ge hq0 hq1 k
    have h1 : (1 - (k : ℝ) * q) * (1 - q) ≤ (1 - q) ^ k * (1 - q) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ]
    push_cast
    have hsq : 0 ≤ (k : ℝ) * q ^ 2 := by positivity
    nlinarith only [h1, hsq]

/-- **Symmetric Lovász Local Lemma** on finite probability spaces:
if every bad event `E i` (`i : I`) has probability at most `p`, is mutually independent of
every family `{E j | j ∈ S}` disjoint from `dep i` (with `|(dep i)| ≤ d`), and
`4 * p * (d + 1) ≤ 1`, then the probability of avoiding all bad events is strictly positive. -/
theorem symmetric_lovasz_local_lemma
    {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (P : Ω → ℝ) (hP_nn : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω : Ω, P ω = 1)
    (E : I → Set Ω) [∀ i, DecidablePred (· ∈ E i)]
    (dep : I → Finset I)
    {p : ℝ} (_hp_nn : 0 ≤ p) {d : ℕ}
    (hprob : ∀ i : I, (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i), P ω) ≤ p)
    (hdeg : ∀ i : I, (dep i).card ≤ d)
    (hind : ∀ (i : I) (S : Finset I), i ∉ S → Disjoint (dep i) S →
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j), P ω) =
        (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i), P ω) *
          (∑ ω ∈ Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ E j), P ω))
    (hlll : 4 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < ∑ ω ∈ Finset.univ.filter (fun ω => ∀ i : I, ω ∉ E i), P ω := by
  classical
  let q : ℝ := 1 / (2 * ((d : ℝ) + 1))
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_le_half : q ≤ 1 / 2 := by
    dsimp only [q]
    have h1 : (2 : ℝ) ≤ 2 * ((d : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact one_div_le_one_div_of_le (by norm_num) h1
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1mq_le1 : 1 - q ≤ 1 := by linarith
  have hp_le_half_q : p ≤ q / 2 := by
    dsimp only [q]
    rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + 1) * 2)]
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - q) ^ d := by
    have h1 := one_sub_pow_ge (le_of_lt hq_pos) (by linarith) d
    have h2 : (d : ℝ) * q ≤ 1 / 2 := by
      dsimp only [q]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  let avoid : Finset I → ℝ := fun S =>
    ∑ ω ∈ Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ E j), P ω
  let hitAvoid : I → Finset I → ℝ := fun i S =>
    ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j), P ω
  have havoid_nn : ∀ S : Finset I, 0 ≤ avoid S := fun S =>
    Finset.sum_nonneg (fun ω _ => hP_nn ω)
  have hstep_id : ∀ (j : I) (T : Finset I), j ∉ T →
      avoid (insert j T) = avoid T - hitAvoid j T := by
    intro j T _
    let A := Finset.univ.filter (fun ω : Ω => ∀ k ∈ insert j T, ω ∉ E k)
    let B := Finset.univ.filter (fun ω : Ω => ω ∈ E j ∧ ∀ k ∈ T, ω ∉ E k)
    let C := Finset.univ.filter (fun ω : Ω => ∀ k ∈ T, ω ∉ E k)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro ω hA hB
      have h1 := (Finset.mem_filter.mp hA).2 j (Finset.mem_insert_self j T)
      exact h1 (Finset.mem_filter.mp hB).2.1
    have hunion : A ∪ B = C := by
      ext ω
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro (hA | ⟨_, hT⟩)
        · intro k hk; exact hA k (Or.inr hk)
        · exact hT
      · intro hT
        by_cases hj : ω ∈ E j
        · exact Or.inr ⟨hj, hT⟩
        · left; rintro k (rfl | hk)
          · exact hj
          · exact hT k hk
    have hsum : avoid (insert j T) + hitAvoid j T = avoid T := by
      change (∑ ω ∈ A, P ω) + (∑ ω ∈ B, P ω) = ∑ ω ∈ C, P ω
      rw [← Finset.sum_union hdisj, hunion]
    linarith
  have hhit_mono : ∀ (i : I) {S₂ S : Finset I}, S₂ ⊆ S → hitAvoid i S ≤ hitAvoid i S₂ := by
    intro i S₂ S hsub
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hP_nn ω)
    intro ω hω
    obtain ⟨_, hi, hS⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hi, fun j hj => hS j (hsub hj)⟩
  -- Strong induction on `m := S.card`:
  -- (1) `0 < avoid S`, and (2) `∀ i ∉ S, hitAvoid i S ≤ q * avoid S`.
  have hind_main : ∀ m : ℕ, ∀ S : Finset I, S.card ≤ m →
      0 < avoid S ∧ ∀ i : I, i ∉ S → hitAvoid i S ≤ q * avoid S := by
    intro m
    induction m with
    | zero =>
      intro S hcard
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS0
      have hav0 : avoid ∅ = 1 := by
        dsimp only [avoid]
        have : Finset.univ.filter (fun ω : Ω => ∀ j ∈ (∅ : Finset I), ω ∉ E j) = Finset.univ := by
          ext ω; simp
        rw [this, hP_sum]
      refine ⟨by linarith, fun i _ => ?_⟩
      have hhit0 : hitAvoid i ∅ = ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i), P ω := by
        dsimp only [hitAvoid]
        congr 1; ext ω; simp
      rw [hav0, mul_one, hhit0]
      exact (hprob i).trans (by linarith)
    | succ m ih =>
      intro S hcard
      -- First prove `0 < avoid S`.
      have hav_pos : 0 < avoid S := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨j, hjS⟩
        · exact (ih ∅ (by simp)).1
        · let T := S.erase j
          have hT_card : T.card ≤ m := by
            dsimp only [T]
            rw [Finset.card_erase_of_mem hjS]; omega
          have hT_ih := ih T hT_card
          have hjT : j ∉ T := Finset.notMem_erase j S
          have hins : insert j T = S := Finset.insert_erase hjS
          have hstep := hstep_id j T hjT
          rw [hins] at hstep
          have hhit := hT_ih.2 j hjT
          nlinarith only [hstep, hhit, hT_ih.1, h1mq_pos]
      refine ⟨hav_pos, fun i hiS => ?_⟩
      -- Split `S` into `S₁ = S ∩ dep i` and `S₂ = S \ dep i`.
      let S₁ : Finset I := S ∩ dep i
      let S₂ : Finset I := S \ dep i
      have hS_union : S₁ ∪ S₂ = S := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
      have hiS₂ : i ∉ S₂ := fun h => hiS (hS₂_sub h)
      have hdisj_S₂ : Disjoint (dep i) S₂ := disjoint_sdiff_self_right
      have hS₁_card : S₁.card ≤ d :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hdeg i)
      -- Upper bound `hitAvoid i S ≤ p * avoid S₂`.
      have hhit_le : hitAvoid i S ≤ p * avoid S₂ := by
        have h1 := hhit_mono i hS₂_sub
        have h2 : hitAvoid i S₂ =
            (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i), P ω) * avoid S₂ :=
          hind i S₂ hiS₂ hdisj_S₂
        have h3 := mul_le_mul_of_nonneg_right (hprob i) (havoid_nn S₂)
        linarith
      -- Lower bound `avoid S ≥ (1 - q) ^ S₁.card * avoid S₂` by peeling `A ⊆ S₁`.
      have hpeel : ∀ A : Finset I, A ⊆ S₁ →
          (1 - q) ^ A.card * avoid S₂ ≤ avoid (A ∪ S₂) := by
        intro A
        induction A using Finset.induction_on with
        | empty => intro _; simp
        | @insert a A' haA' ihA =>
          intro hsubA
          have hA'_sub : A' ⊆ S₁ := (Finset.subset_insert a A').trans hsubA
          have haS₁ : a ∈ S₁ := hsubA (Finset.mem_insert_self a A')
          have haS₂ : a ∉ S₂ := by
            intro h
            exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp haS₁).2
          have ha_not : a ∉ A' ∪ S₂ := by
            simp only [Finset.mem_union, not_or]; exact ⟨haA', haS₂⟩
          have hsub_S : A' ∪ S₂ ⊂ S := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · exact Finset.union_subset (hA'_sub.trans Finset.inter_subset_left) hS₂_sub
            · intro heq
              have haS : a ∈ S := (Finset.mem_inter.mp haS₁).1
              rw [← heq] at haS
              exact ha_not haS
          have hlt_card : (A' ∪ S₂).card ≤ m := by
            have := Finset.card_lt_card hsub_S; omega
          have hih_small := ih (A' ∪ S₂) hlt_card
          have hstep := hstep_id a (A' ∪ S₂) ha_not
          have hhit_a := hih_small.2 a ha_not
          have hmul_step : (1 - q) * avoid (A' ∪ S₂) ≤ avoid (insert a (A' ∪ S₂)) := by
            linarith
          have hpow : (1 - q) ^ (insert a A').card * avoid S₂ =
              (1 - q) * ((1 - q) ^ A'.card * avoid S₂) := by
            rw [Finset.card_insert_of_notMem haA', pow_succ']; ring
          rw [hpow, Finset.insert_union]
          exact (mul_le_mul_of_nonneg_left (ihA hA'_sub) (le_of_lt h1mq_pos)).trans hmul_step
      have hpow_le : (1 - q) ^ d ≤ (1 - q) ^ S₁.card :=
        pow_le_pow_of_le_one (le_of_lt h1mq_pos) h1mq_le1 hS₁_card
      have hav_ge : (1 / 2 : ℝ) * avoid S₂ ≤ avoid S := by
        rw [← hS_union]
        have h1 := hpeel S₁ (Finset.Subset.refl S₁)
        have h2 := mul_le_mul_of_nonneg_right (hbern.trans hpow_le) (havoid_nn S₂)
        exact h2.trans h1
      have hq_bound : p * avoid S₂ ≤ q * avoid S := by
        nlinarith only [hp_le_half_q, hav_ge, havoid_nn S₂, hq_pos]
      exact hhit_le.trans hq_bound
  have hfinal := (hind_main (Fintype.card I) Finset.univ (by simp)).1
  have heq : Finset.univ.filter (fun ω : Ω => ∀ i : I, ω ∉ E i) =
      Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset I), ω ∉ E j) := by
    ext ω; simp
  rw [heq]
  exact hfinal

/-- Existence corollary of `symmetric_lovasz_local_lemma`: under the same hypotheses, there
exists an outcome `ω : Ω` with `0 < P ω` avoiding every bad event `E i`. -/
theorem symmetric_lovasz_local_lemma_exists
    {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (P : Ω → ℝ) (hP_nn : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω : Ω, P ω = 1)
    (E : I → Set Ω) [∀ i, DecidablePred (· ∈ E i)]
    (dep : I → Finset I)
    {p : ℝ} (_hp_nn : 0 ≤ p) {d : ℕ}
    (hprob : ∀ i : I, (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i), P ω) ≤ p)
    (hdeg : ∀ i : I, (dep i).card ≤ d)
    (hind : ∀ (i : I) (S : Finset I), i ∉ S → Disjoint (dep i) S →
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i ∧ ∀ j ∈ S, ω ∉ E j), P ω) =
        (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E i), P ω) *
          (∑ ω ∈ Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ E j), P ω))
    (hlll : 4 * p * ((d : ℝ) + 1) ≤ 1) :
    ∃ ω : Ω, 0 < P ω ∧ ∀ i : I, ω ∉ E i := by
  have hpos := symmetric_lovasz_local_lemma P hP_nn hP_sum E dep _hp_nn hprob hdeg hind hlll
  by_contra hnone
  push Not at hnone
  have hle : ∑ ω ∈ Finset.univ.filter (fun ω => ∀ i : I, ω ∉ E i), P ω ≤ 0 := by
    apply Finset.sum_nonpos
    intro ω hω
    have hnot : ∀ i : I, ω ∉ E i := (Finset.mem_filter.mp hω).2
    by_contra hgt
    push Not at hgt
    obtain ⟨i, hi⟩ := hnone ω hgt
    exact hnot i hi
  linarith

/-! ## Section 3: Korhonen–Lokshtanov Concurrent-Flow Congestion Lower Bound -/

/-! ### 3a. Shortest Paths, Support Sums, and Minimal Bridge Extraction -/

/-- Bypassing cycles in a walk never increases `vertexPathLen` when `ℓ ≥ 0`. -/
private theorem vertexPathLen_bypass_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), vertexPathLen ℓ p.bypass ≤ vertexPathLen ℓ p
  | _, _, .nil => le_rfl
  | _, _, .cons (u := a) (v := b) hab p => by
    have ih := vertexPathLen_bypass_le hℓ p
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hspec := p.bypass.take_spec hs
      have hlen : vertexPathLen ℓ (p.bypass.takeUntil a hs) +
          vertexPathLen ℓ (p.bypass.dropUntil a hs) = vertexPathLen ℓ p.bypass := by
        rw [← vertexPathLen_append, hspec]
      have hnn := vertexPathLen_nonneg hℓ (p.bypass.takeUntil a hs)
      change vertexPathLen ℓ (p.bypass.dropUntil a hs) ≤ (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p
      linarith [hℓ a, hℓ b]
    · change (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p.bypass ≤ (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p
      linarith

/-- On a connected graph, every ordered pair `(s, t)` has a simple path attaining
`vertexDist Γ ℓ s t`. -/
private theorem exists_shortest_path {n : ℕ} {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (s t : Fin n) :
    ∃ p : Γ.Path s t, vertexPathLen ℓ p.1 = vertexDist Γ ℓ s t := by
  classical
  obtain ⟨q₀⟩ := hconn s t
  have hne : (Finset.univ : Finset (Γ.Path s t)).Nonempty :=
    ⟨q₀.toPath, Finset.mem_univ _⟩
  obtain ⟨p, _, hp_min⟩ :=
    Finset.univ.exists_min_image (fun r : Γ.Path s t => vertexPathLen ℓ r.1) hne
  refine ⟨p, le_antisymm ?_ (vertexDist_le_walkLen Γ hℓ p.1)⟩
  unfold vertexDist
  have hS_ne : { r : ℝ | ∃ q : Γ.Walk s t, r = vertexPathLen ℓ q }.Nonempty :=
    ⟨vertexPathLen ℓ p.1, p.1, rfl⟩
  apply le_csInf hS_ne
  rintro r ⟨q, rfl⟩
  exact (hp_min q.toPath (Finset.mem_univ _)).trans (vertexPathLen_bypass_le hℓ q)

/-- Exact support-sum identity on any simple walk (no repeated vertices):
`∑ z ∈ p.support.toFinset, ℓ z = vertexPathLen ℓ p + (ℓ s + ℓ t) / 2`. -/
private theorem sum_support_toFinset_eq_vertexPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (ℓ : Fin n → ℝ) :
    ∀ {s t : Fin n} (p : Γ.Walk s t), p.IsPath →
      ∑ z ∈ p.support.toFinset, ℓ z = vertexPathLen ℓ p + (ℓ s + ℓ t) / 2
  | s, _, .nil, _ => by
    simp [vertexPathLen]
  | a, t, .cons (v := b) hab p, hp => by
    have hnodup : (a :: p.support).Nodup := by simpa using hp.support_nodup
    have ha_not : a ∉ p.support := (List.nodup_cons.mp hnodup).1
    have hp_path : p.IsPath := (SimpleGraph.Walk.cons_isPath_iff hab p).mp hp |>.1
    have ih := sum_support_toFinset_eq_vertexPathLen ℓ p hp_path
    have ha_not_fin : a ∉ p.support.toFinset := by simpa using ha_not
    rw [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.sum_insert ha_not_fin, ih]
    rw [show vertexPathLen ℓ (SimpleGraph.Walk.cons hab p) =
      (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p from rfl]
    ring

/-- Every walk between distinct vertices `s ≠ t` has length at least `(ℓ s + ℓ t) / 2`. -/
private theorem half_endpts_le_vertexPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∀ {s t : Fin n} (p : Γ.Walk s t), s ≠ t → (ℓ s + ℓ t) / 2 ≤ vertexPathLen ℓ p
  | _, _, .nil, hne => absurd rfl hne
  | a, t, .cons (v := b) hab p, _ => by
    cases p with
    | nil =>
      simp only [vertexPathLen, add_zero]
      exact le_rfl
    | @cons _ c _ hbc p' =>
      have ih := half_endpts_le_vertexPathLen hℓ (SimpleGraph.Walk.cons hbc p')
      rw [show vertexPathLen ℓ (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc p')) =
        (ℓ a + ℓ b) / 2 + vertexPathLen ℓ (SimpleGraph.Walk.cons hbc p') from rfl]
      by_cases hbt : b = t
      · subst hbt
        have hnn := vertexPathLen_nonneg hℓ (SimpleGraph.Walk.cons hbc p')
        linarith [hℓ a, hℓ b]
      · have h1 := ih hbt
        linarith [hℓ a, hℓ b]

/-- For `s ≠ t` on a connected graph, `(ℓ s + ℓ t) / 2 ≤ vertexDist Γ ℓ s t`. -/
private theorem half_endpts_le_vertexDist {n : ℕ} {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {s t : Fin n} (hst : s ≠ t) :
    (ℓ s + ℓ t) / 2 ≤ vertexDist Γ ℓ s t := by
  obtain ⟨p, hp⟩ := exists_shortest_path hconn hℓ s t
  rw [← hp]
  exact half_endpts_le_vertexPathLen hℓ p.1 hst

/-- When `∀ v, μ v ≤ 1 / 2`, the expected vertex length `∑ v, μ v * ℓ v` is at most
`2 * avgVertexDist Γ μ ℓ`. -/
private theorem sum_mu_ell_le_two_avgVertexDist {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) (μ : ProbMeasure n) (hμ : ∀ v : Fin n, μ v ≤ 1 / 2)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∑ v : Fin n, μ v * ℓ v ≤ 2 * avgVertexDist Γ μ ℓ := by
  classical
  have hlow : ∑ s : Fin n, ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2) ≤
      avgVertexDist Γ μ ℓ := by
    unfold avgVertexDist
    apply Finset.sum_le_sum; intro s _
    calc
      ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2)
          ≤ ∑ t ∈ Finset.univ.erase s, μ s * μ t * vertexDist Γ ℓ s t :=
            Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left
                (half_endpts_le_vertexDist hconn hℓ (Ne.symm (Finset.ne_of_mem_erase ht)))
                (mul_nonneg (le_of_lt (μ.pos s)) (le_of_lt (μ.pos t)))
      _ ≤ ∑ t : Fin n, μ s * μ t * vertexDist Γ ℓ s t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ =>
              mul_nonneg (mul_nonneg (le_of_lt (μ.pos s)) (le_of_lt (μ.pos t)))
                (vertexDist_nonneg Γ hℓ s t)
  have heval : ∑ s : Fin n, ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2) =
      ∑ s : Fin n, μ s * (1 - μ s) * ℓ s := by
    have hsplit : ∀ s : Fin n,
        ∑ t ∈ Finset.univ.erase s, μ s * μ t * ((ℓ s + ℓ t) / 2) =
          (1 / 2 : ℝ) * (∑ t : Fin n, if t ≠ s then μ s * μ t * ℓ s else 0) +
          (1 / 2 : ℝ) * (∑ t : Fin n, if t ≠ s then μ s * μ t * ℓ t else 0) := by
      intro s
      have hfilt : Finset.univ.filter (fun t : Fin n => t ≠ s) = Finset.univ.erase s := by
        ext t; simp [Finset.mem_erase]
      rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym : ∑ s : Fin n, ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ t else 0) =
        ∑ s : Fin n, ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      by_cases hts : t = s
      · simp [hts]
      · rw [if_pos hts, if_pos (Ne.symm hts)]; ring
    rw [hsym]
    have hdiag : ∑ s : Fin n, ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) =
        ∑ s : Fin n, μ s * (1 - μ s) * ℓ s := by
      apply Finset.sum_congr rfl; intro s _
      have hsub : ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) =
          (∑ t : Fin n, μ s * μ t * ℓ s) - μ s * μ s * ℓ s := by
        have h1 := Finset.add_sum_erase Finset.univ (fun t : Fin n => μ s * μ t * ℓ s)
          (Finset.mem_univ s)
        have h2 : ∑ t ∈ Finset.univ.erase s, μ s * μ t * ℓ s =
            ∑ t : Fin n, (if t ≠ s then μ s * μ t * ℓ s else 0) := by
          rw [← Finset.sum_filter]
          congr 1; ext t; simp [Finset.mem_erase]
        linarith
      have htot : ∑ t : Fin n, μ s * μ t * ℓ s = μ s * ℓ s := by
        have : ∑ t : Fin n, μ s * μ t * ℓ s = (μ s * ℓ s) * ∑ t : Fin n, μ t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        rw [this, μ.sum_eq_one, mul_one]
      rw [hsub, htot]; ring
    rw [hdiag]; ring
  have hge : (1 / 2 : ℝ) * ∑ s : Fin n, μ s * ℓ s ≤ ∑ s : Fin n, μ s * (1 - μ s) * ℓ s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    have h1 : 1 / 2 ≤ 1 - μ s := by linarith [hμ s]
    have hnn : 0 ≤ μ s * ℓ s := mul_nonneg (le_of_lt (μ.pos s)) (hℓ s)
    nlinarith only [h1, hnn]
  linarith

/-- Helper: the support of any walk forms a connected induced subgraph. -/
private theorem walk_support_connected {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s t : Fin n} (p : Γ.Walk s t) :
    (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Connected := by
  have hs : s ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hlift : ∀ {u w : Fin n} (q : Γ.Walk u w),
      (∀ z ∈ q.support, z ∈ p.support.toFinset) →
      ∀ (hu : u ∈ p.support.toFinset) (hw : w ∈ p.support.toFinset),
        (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u w q
    induction q with
    | nil => intro _ hu hw; exact SimpleGraph.Reachable.refl _
    | @cons a b _ hab q' ih =>
      intro hsub ha hw
      have hb : b ∈ p.support.toFinset :=
        hsub b (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem a q'.start_mem_support)
      have hstep : (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hstep.reachable.trans (ih (fun z hz =>
        hsub z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz)) hb hw)
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨s, hs⟩⟩
  have ha_reach : (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Reachable ⟨s, hs⟩ a := by
    have ha_supp : a.1 ∈ p.support := List.mem_toFinset.mp a.2
    exact hlift (p.takeUntil a.1 ha_supp)
      (fun z hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support ha_supp hz)) hs a.2
  have hb_reach : (Γ.induce {v : Fin n | v ∈ p.support.toFinset}).Reachable ⟨s, hs⟩ b := by
    have hb_supp : b.1 ∈ p.support := List.mem_toFinset.mp b.2
    exact hlift (p.takeUntil b.1 hb_supp)
      (fun z hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support hb_supp hz)) hs b.2
  exact ha_reach.symm.trans hb_reach

/-- Minimal interior subpath extraction: given any walk `p : Γ.Walk x y` starting in `A`
and ending in `B`, where `A` and `B` are disjoint and non-adjacent in `Γ`, there exists a
nonempty connected subset `S ⊆ p.support.toFinset` disjoint from both `A` and `B` that has
at least one neighbor in `A` and at least one neighbor in `B`. -/
private theorem extract_minimal_bridge_subpath {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hnadj : ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) :
    ∀ {x y : Fin n} (p : Γ.Walk x y), x ∈ A → y ∈ B →
      ∃ S : Finset (Fin n),
        S.Nonempty ∧
        S ⊆ p.support.toFinset ∧
        Disjoint S A ∧
        Disjoint S B ∧
        (Γ.induce {v : Fin n | v ∈ S}).Connected ∧
        (∃ u ∈ A, ∃ v ∈ S, Γ.Adj u v) ∧
        (∃ u ∈ B, ∃ v ∈ S, Γ.Adj u v) := by
  classical
  -- Step 1: peel off the prefix up to the LAST visit to `A` (by induction on `p.length`).
  have hlastA : ∀ k : ℕ, ∀ {x y : Fin n} (p : Γ.Walk x y), p.length ≤ k → x ∈ A → y ∈ B →
      ∃ (a a' : Fin n) (q : Γ.Walk a' y),
        a ∈ A ∧ a' ∉ A ∧ Γ.Adj a a' ∧
        (∀ z ∈ q.support, z ∈ p.support) ∧
        (∀ z ∈ q.support, z ∉ A) := by
    intro k
    induction k with
    | zero =>
      intro x y p hlen hxA hyB
      cases p with
      | nil => exact absurd hyB (Finset.disjoint_left.mp hdisj hxA)
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro x y p hlen hxA hyB
      cases p with
      | nil => exact absurd hyB (Finset.disjoint_left.mp hdisj hxA)
      | @cons _ v _ huv p' =>
        by_cases hex : ∃ z ∈ p'.support, z ∈ A
        · obtain ⟨z, hz_supp, hzA⟩ := hex
          let q0 : Γ.Walk z y := p'.dropUntil z hz_supp
          have hq0_len : q0.length ≤ k := by
            have h1 : q0.length ≤ p'.length := by
              have hspec := p'.take_spec hz_supp
              have hlen_eq : (p'.takeUntil z hz_supp).length + q0.length = p'.length := by
                rw [← SimpleGraph.Walk.length_append, hspec]
              omega
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          obtain ⟨a, a', q, haA, ha'A, haa', hq_sub, hq_out⟩ := ih q0 hq0_len hzA hyB
          refine ⟨a, a', q, haA, ha'A, haa', fun w hw => ?_, hq_out⟩
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem x
            (p'.support_dropUntil_subset_support hz_supp (hq_sub w hw))
        · push Not at hex
          exact ⟨x, v, p', hxA, hex v p'.start_mem_support, huv,
            fun w hw => by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x hw, hex⟩
  -- Step 2: take the prefix up to the FIRST visit to `B`.
  have hfirstB : ∀ {u y : Fin n} (q : Γ.Walk u y), u ∉ B → y ∈ B →
      ∃ (b' b : Fin n) (r : Γ.Walk u b'),
        b ∈ B ∧ Γ.Adj b' b ∧
        (∀ z ∈ r.support, z ∈ q.support) ∧
        (∀ z ∈ r.support, z ∉ B) := by
    intro u y q
    induction q with
    | nil => intro huB hyB; exact absurd hyB huB
    | @cons x v _ hxv q' ih =>
      intro hxB hyB
      by_cases hvB : v ∈ B
      · refine ⟨x, v, SimpleGraph.Walk.nil, hvB, hxv, ?_, ?_⟩
        · intro z hz
          have : z = x := by simpa using hz
          subst this
          exact SimpleGraph.Walk.start_mem_support _
        · intro z hz
          have : z = x := by simpa using hz
          subst this; exact hxB
      · obtain ⟨b', b, r', hbB, hbb', hr'_sub, hr'_out⟩ := ih hvB hyB
        refine ⟨b', b, SimpleGraph.Walk.cons hxv r', hbB, hbb', ?_, ?_⟩
        · intro z hz
          rw [SimpleGraph.Walk.support_cons] at hz ⊢
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hr'_sub z hz')
        · intro z hz
          rw [SimpleGraph.Walk.support_cons] at hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxB
          · exact hr'_out z hz'
  intro x y p hxA hyB
  obtain ⟨a, a', q, haA, _, haa', hq_sub, hq_outA⟩ := hlastA p.length p le_rfl hxA hyB
  have ha'_notB : a' ∉ B := fun ha'B => hnadj a haA a' ha'B haa'
  obtain ⟨b', b, r, hbB, hbb', hr_sub, hr_outB⟩ := hfirstB q ha'_notB hyB
  let S : Finset (Fin n) := r.support.toFinset
  refine ⟨S, ⟨a', List.mem_toFinset.mpr r.start_mem_support⟩, ?_, ?_, ?_,
    walk_support_connected r, ?_, ?_⟩
  · intro z hz
    exact List.mem_toFinset.mpr (hq_sub z (hr_sub z (List.mem_toFinset.mp hz)))
  · rw [Finset.disjoint_left]
    intro z hzS hzA
    exact hq_outA z (hr_sub z (List.mem_toFinset.mp hzS)) hzA
  · rw [Finset.disjoint_left]
    intro z hzS hzB
    exact hr_outB z (List.mem_toFinset.mp hzS) hzB
  · exact ⟨a, haA, a', List.mem_toFinset.mpr r.start_mem_support, haa'⟩
  · exact ⟨b, hbB, b', List.mem_toFinset.mpr r.end_mem_support, hbb'.symm⟩

/-! ### 3b. Degree-≤-3 Host Graph `Γ_sub` (2-Subdivision of the Path-Blowup of `K_h`) -/

/-- Vertices of the degree-≤-3 host graph `Γ_sub(h)`:
- `clustV i k` (`i, k : Fin h`): the `k`-th vertex along the `h`-vertex path for branch `i`;
- `midL p`, `midR p` (`p : Subdiv1Pair h`): the two internal subdivision vertices on the
  3-edge path joining `clustV p.1.1 p.1.2` to `clustV p.1.2 p.1.1`. -/
private inductive HostV (h : ℕ) : Type
  | clustV (i k : Fin h)
  | midL (p : Subdiv1Pair h)
  | midR (p : Subdiv1Pair h)
  deriving DecidableEq

private noncomputable instance (h : ℕ) : Fintype (HostV h) :=
  Fintype.ofEquiv ((Fin h × Fin h) ⊕ (Subdiv1Pair h ⊕ Subdiv1Pair h))
    { toFun := fun
        | Sum.inl (i, k) => HostV.clustV i k
        | Sum.inr (Sum.inl p) => HostV.midL p
        | Sum.inr (Sum.inr p) => HostV.midR p
      invFun := fun
        | HostV.clustV i k => Sum.inl (i, k)
        | HostV.midL p => Sum.inr (Sum.inl p)
        | HostV.midR p => Sum.inr (Sum.inr p)
      left_inv := fun x => by rcases x with ⟨i, k⟩ | (p | p) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Edges of the degree-≤-3 host graph `Γ_sub(h)`:
- `clustE i k` (`k : Fin (h - 1)`): path edge `(i, k) -- (i, k + 1)` inside cluster `i`;
- `legL p`: `(i, j) -- midL p` for `p = (i, j)` (`i < j`);
- `bridgeE p`: `midL p -- midR p`;
- `legR p`: `midR p -- (j, i)`. -/
private inductive HostE (h : ℕ) : Type
  | clustE (i : Fin h) (k : Fin (h - 1))
  | legL (p : Subdiv1Pair h)
  | bridgeE (p : Subdiv1Pair h)
  | legR (p : Subdiv1Pair h)
  deriving DecidableEq

private noncomputable instance (h : ℕ) : Fintype (HostE h) :=
  Fintype.ofEquiv
    ((Fin h × Fin (h - 1)) ⊕ (Subdiv1Pair h ⊕ (Subdiv1Pair h ⊕ Subdiv1Pair h)))
    { toFun := fun
        | Sum.inl (i, k) => HostE.clustE i k
        | Sum.inr (Sum.inl p) => HostE.legL p
        | Sum.inr (Sum.inr (Sum.inl p)) => HostE.bridgeE p
        | Sum.inr (Sum.inr (Sum.inr p)) => HostE.legR p
      invFun := fun
        | HostE.clustE i k => Sum.inl (i, k)
        | HostE.legL p => Sum.inr (Sum.inl p)
        | HostE.bridgeE p => Sum.inr (Sum.inr (Sum.inl p))
        | HostE.legR p => Sum.inr (Sum.inr (Sum.inr p))
      left_inv := fun x => by rcases x with ⟨i, k⟩ | (p | p | p) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def hostSrc {h : ℕ} : HostE h → HostV h
  | HostE.clustE i k => HostV.clustV i ⟨k.val, by omega⟩
  | HostE.legL p => HostV.clustV p.1.1 p.1.2
  | HostE.bridgeE p => HostV.midL p
  | HostE.legR p => HostV.midR p

private def hostDst {h : ℕ} : HostE h → HostV h
  | HostE.clustE i k => HostV.clustV i ⟨k.val + 1, by omega⟩
  | HostE.legL p => HostV.midL p
  | HostE.bridgeE p => HostV.midR p
  | HostE.legR p => HostV.clustV p.1.2 p.1.1

private def hostEndpts {h : ℕ} (e : HostE h) : Finset (HostV h) :=
  {hostSrc e, hostDst e}

/-- Exact cardinality bound `2 * |HostE h| ≤ 5 * h ^ 2`. -/
private theorem two_mul_card_hostE_le (h : ℕ) :
    2 * Fintype.card (HostE h) ≤ 5 * h ^ 2 := by
  classical
  have hcard_pair : 2 * Fintype.card (Subdiv1Pair h) ≤ h ^ 2 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin h × Fin h => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact lt_asymm ‹_› ‹_›
    have heq : (Finset.univ.filter (fun p : Fin h × Fin h => p.2 < p.1)).card =
        (Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hle : (Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2)).card +
        (Finset.univ.filter (fun p : Fin h × Fin h => p.2 < p.1)).card ≤
        (Finset.univ : Finset (Fin h × Fin h)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hsub : Fintype.card (Subdiv1Pair h) =
        (Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2)).card := by
      rw [Fintype.card_subtype]
    have hprod : (Finset.univ : Finset (Fin h × Fin h)).card = h ^ 2 := by
      simp [pow_two]
    omega
  have hE : Fintype.card (HostE h) =
      h * (h - 1) + 3 * Fintype.card (Subdiv1Pair h) := by
    have heq := Fintype.card_congr
      ({ toFun := fun
            | HostE.clustE i k => Sum.inl (i, k)
            | HostE.legL p => Sum.inr (Sum.inl p)
            | HostE.bridgeE p => Sum.inr (Sum.inr (Sum.inl p))
            | HostE.legR p => Sum.inr (Sum.inr (Sum.inr p))
         invFun := fun
            | Sum.inl (i, k) => HostE.clustE i k
            | Sum.inr (Sum.inl p) => HostE.legL p
            | Sum.inr (Sum.inr (Sum.inl p)) => HostE.bridgeE p
            | Sum.inr (Sum.inr (Sum.inr p)) => HostE.legR p
         left_inv := fun x => by cases x <;> rfl
         right_inv := fun x => by rcases x with ⟨i, k⟩ | (p | p | p) <;> rfl } :
        HostE h ≃ (Fin h × Fin (h - 1)) ⊕ (Subdiv1Pair h ⊕ (Subdiv1Pair h ⊕ Subdiv1Pair h)))
    rw [heq]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have h1 : h * (h - 1) ≤ h ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_left h (Nat.sub_le h 1)
  omega

/-- Every vertex of the host graph `Γ_sub(h)` is incident to at most `3` edges. -/
private theorem hostDeg_le_three (h : ℕ) (v : HostV h) :
    (Finset.univ.filter (fun e : HostE h => v ∈ hostEndpts e)).card ≤ 3 := by
  classical
  cases v with
  | midL p =>
    have hsub : Finset.univ.filter (fun e : HostE h => HostV.midL p ∈ hostEndpts e) ⊆
        {HostE.legL p, HostE.bridgeE p} := by
      intro e he
      have hm := (Finset.mem_filter.mp he).2
      simp only [hostEndpts, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      cases e with
      | clustE i k => simp [hostSrc, hostDst] at hm
      | legL q => simp [hostSrc, hostDst] at hm; exact Or.inl (congrArg HostE.legL hm.symm)
      | bridgeE q => simp [hostSrc, hostDst] at hm; exact Or.inr (congrArg HostE.bridgeE hm.symm)
      | legR q => simp [hostSrc, hostDst] at hm
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  | midR p =>
    have hsub : Finset.univ.filter (fun e : HostE h => HostV.midR p ∈ hostEndpts e) ⊆
        {HostE.bridgeE p, HostE.legR p} := by
      intro e he
      have hm := (Finset.mem_filter.mp he).2
      simp only [hostEndpts, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      cases e with
      | clustE i k => simp [hostSrc, hostDst] at hm
      | legL q => simp [hostSrc, hostDst] at hm
      | bridgeE q => simp [hostSrc, hostDst] at hm; exact Or.inl (congrArg HostE.bridgeE hm.symm)
      | legR q => simp [hostSrc, hostDst] at hm; exact Or.inr (congrArg HostE.legR hm.symm)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  | clustV i k =>
    let S1 : Finset (HostE h) :=
      if hk : k.val < h - 1 then {HostE.clustE i ⟨k.val, hk⟩} else ∅
    let S2 : Finset (HostE h) :=
      if hk : 0 < k.val then {HostE.clustE i ⟨k.val - 1, by omega⟩} else ∅
    let S3 : Finset (HostE h) :=
      if hlt : i < k then {HostE.legL ⟨(i, k), hlt⟩}
      else if hgt : k < i then {HostE.legR ⟨(k, i), hgt⟩}
      else ∅
    have hsub : Finset.univ.filter (fun e : HostE h => HostV.clustV i k ∈ hostEndpts e) ⊆
        S1 ∪ S2 ∪ S3 := by
      intro e he
      have hm := (Finset.mem_filter.mp he).2
      simp only [hostEndpts, Finset.mem_insert, Finset.mem_singleton] at hm
      cases e with
      | clustE j l =>
        simp only [hostSrc, hostDst, HostV.clustV.injEq] at hm
        rcases hm with ⟨rfl, hkl⟩ | ⟨rfl, hkl⟩
        · have hklt : k.val < h - 1 := by
            have := congrArg Fin.val hkl; simp at this; omega
          have heq : l = ⟨k.val, hklt⟩ :=
            Fin.ext (by have := congrArg Fin.val hkl; simpa using this.symm)
          subst heq
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [S1, hklt]))
        · have hkpos : 0 < k.val := by
            have := congrArg Fin.val hkl; simp at this; omega
          have hlval : k.val = l.val + 1 := by
            have := congrArg Fin.val hkl; simpa using this
          have heq : l = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S2, hkpos]))
      | legL p =>
        simp only [hostSrc, hostDst, HostV.clustV.injEq, reduceCtorEq, or_false] at hm
        rcases hm with ⟨h1, h2⟩
        have hlt : i < k := by rw [h1, h2]; exact p.2
        have hp : p = ⟨(i, k), hlt⟩ := Subtype.ext (Prod.ext h1.symm h2.symm)
        subst hp
        exact Finset.mem_union_right _ (by simp [S3, hlt])
      | bridgeE p => simp [hostSrc, hostDst] at hm
      | legR p =>
        simp only [hostSrc, hostDst, HostV.clustV.injEq, reduceCtorEq, false_or] at hm
        rcases hm with ⟨h1, h2⟩
        have hgt : k < i := by rw [h1, h2]; exact p.2
        have hnot : ¬ i < k := lt_asymm hgt
        have hp : p = ⟨(k, i), hgt⟩ := Subtype.ext (Prod.ext h2.symm h1.symm)
        subst hp
        exact Finset.mem_union_right _ (by simp [S3, hnot, hgt])
    have hc1 : S1.card ≤ 1 := by dsimp [S1]; split_ifs <;> simp
    have hc2 : S2.card ≤ 1 := by dsimp [S2]; split_ifs <;> simp
    have hc3 : S3.card ≤ 1 := by dsimp [S3]; split_ifs <;> simp
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    omega

/-- Ordered pairs of vertex-disjoint host edges `(e₁, e₂)` indexing LLL bad events. -/
private abbrev HostBadPair (h : ℕ) :=
  { pair : HostE h × HostE h // Disjoint (hostEndpts pair.1) (hostEndpts pair.2) }

/-- Dependency neighborhood of a bad pair `idx = (e₁, e₂)`: all bad pairs `(f₁, f₂)` whose
4 endpoints intersect the 4 endpoints of `(e₁, e₂)`. -/
private noncomputable def hostDep {h : ℕ} (idx : HostBadPair h) : Finset (HostBadPair h) :=
  Finset.univ.filter (fun idx' : HostBadPair h =>
    ¬ Disjoint (hostEndpts idx.1.1 ∪ hostEndpts idx.1.2)
      (hostEndpts idx'.1.1 ∪ hostEndpts idx'.1.2))

/-- Dependency degree bound: `(hostDep idx).card ≤ 60 * h ^ 2`. -/
private theorem card_hostDep_le (h : ℕ) (idx : HostBadPair h) :
    (hostDep idx).card ≤ 60 * h ^ 2 := by
  classical
  let A : Finset (HostV h) := hostEndpts idx.1.1 ∪ hostEndpts idx.1.2
  have hA_card : A.card ≤ 4 := by
    have h1 : (hostEndpts idx.1.1).card ≤ 2 := by
      unfold hostEndpts; exact (Finset.card_insert_le _ _).trans (by simp)
    have h2 : (hostEndpts idx.1.2).card ≤ 2 := by
      unfold hostEndpts; exact (Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.card_union_le _ _).trans (by omega)
  let touchE : Finset (HostE h) :=
    A.biUnion (fun v => Finset.univ.filter (fun e : HostE h => v ∈ hostEndpts e))
  have htouch_card : touchE.card ≤ 12 := by
    calc
      touchE.card ≤ ∑ v ∈ A, (Finset.univ.filter (fun e : HostE h => v ∈ hostEndpts e)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A, 3 := Finset.sum_le_sum fun v _ => hostDeg_le_three h v
      _ = A.card * 3 := by simp
      _ ≤ 12 := by omega
  let rawPairs : Finset (HostE h × HostE h) :=
    (touchE ×ˢ (Finset.univ : Finset (HostE h))) ∪
      ((Finset.univ : Finset (HostE h)) ×ˢ touchE)
  have hmap : (hostDep idx).card ≤ rawPairs.card := by
    refine Finset.card_le_card_of_injOn (fun x : HostBadPair h => x.1) ?_
      (fun a _ b _ hab => Subtype.ext hab)
    intro idx' hidx'
    have hnd := (Finset.mem_filter.mp hidx').2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hvA, hvB⟩ := hnd
    simp only [rawPairs, Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
      and_true, true_and]
    rcases Finset.mem_union.mp hvB with hv1 | hv2
    · left
      exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
    · right
      exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩
  have hraw : rawPairs.card ≤ 24 * Fintype.card (HostE h) := by
    have h1 : rawPairs.card ≤
        (touchE ×ˢ (Finset.univ : Finset (HostE h))).card +
          ((Finset.univ : Finset (HostE h)) ×ˢ touchE).card :=
      Finset.card_union_le _ _
    simp only [Finset.card_product, Finset.card_univ] at h1
    have h2 : touchE.card * Fintype.card (HostE h) ≤ 12 * Fintype.card (HostE h) :=
      Nat.mul_le_mul_right _ htouch_card
    have h3 : Fintype.card (HostE h) * touchE.card ≤ Fintype.card (HostE h) * 12 :=
      Nat.mul_le_mul_left _ htouch_card
    omega
  have hE := two_mul_card_hostE_le h
  omega

open Classical in
/-- The edges of `Γ_sub(h)` belonging to cluster `i : Fin h`: all `clustE i k`, all `legL p`
with `p.1.1 = i`, and all `legR p` with `p.1.2 = i`. -/
private noncomputable def clusterEdges {h : ℕ} (i : Fin h) : Finset (HostE h) :=
  Finset.univ.filter fun e =>
    match e with
    | HostE.clustE j _ => j = i
    | HostE.legL p => p.1.1 = i
    | HostE.bridgeE _ => False
    | HostE.legR p => p.1.2 = i

/-- Every endpoint of an edge in `clusterEdges i` uniquely identifies `i`. -/
private def hostVertOwner {h : ℕ} : HostV h → Fin h
  | HostV.clustV i _ => i
  | HostV.midL p => p.1.1
  | HostV.midR p => p.1.2

private theorem hostVertOwner_of_clusterEdges {h : ℕ} {i : Fin h} {e : HostE h}
    (he : e ∈ clusterEdges i) {v : HostV h} (hv : v ∈ hostEndpts e) :
    hostVertOwner v = i := by
  classical
  have hm := (Finset.mem_filter.mp he).2
  simp only [hostEndpts, Finset.mem_insert, Finset.mem_singleton] at hv
  cases e with
  | clustE j k =>
    rcases hv with rfl | rfl <;> simpa [hostSrc, hostDst, hostVertOwner] using hm
  | legL p =>
    rcases hv with rfl | rfl <;> simpa [hostSrc, hostDst, hostVertOwner] using hm
  | bridgeE p => exact False.elim hm
  | legR p =>
    rcases hv with rfl | rfl <;> simpa [hostSrc, hostDst, hostVertOwner] using hm

/-- Edges in distinct clusters `clusterEdges i` and `clusterEdges j` (`i ≠ j`) are
vertex-disjoint in `HostV h`. -/
private theorem clusterEdges_disjoint_endpts {h : ℕ} {i j : Fin h} (hij : i ≠ j)
    {e₁ e₂ : HostE h} (h1 : e₁ ∈ clusterEdges i) (h2 : e₂ ∈ clusterEdges j) :
    Disjoint (hostEndpts e₁) (hostEndpts e₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have o1 := hostVertOwner_of_clusterEdges h1 hv1
  have o2 := hostVertOwner_of_clusterEdges h2 hv2
  exact hij (o1.symm.trans o2)

/-- `bridgeE p` is vertex-disjoint from every edge in `clusterEdges k` when `k ∉ {p.1.1, p.1.2}`. -/
private theorem bridge_disjoint_clusterEdges {h : ℕ} {p : Subdiv1Pair h} {k : Fin h}
    (hk1 : k ≠ p.1.1) (hk2 : k ≠ p.1.2) {e : HostE h} (he : e ∈ clusterEdges k) :
    Disjoint (hostEndpts (HostE.bridgeE p)) (hostEndpts e) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have ok := hostVertOwner_of_clusterEdges he hv2
  simp only [hostEndpts, hostSrc, hostDst, Finset.mem_insert, Finset.mem_singleton] at hv1
  rcases hv1 with rfl | rfl
  · exact hk1 ok.symm
  · exact hk2 ok.symm

/-- Distinct bridge edges `bridgeE p` and `bridgeE q` (`p ≠ q`) are vertex-disjoint. -/
private theorem bridge_disjoint_bridge {h : ℕ} {p q : Subdiv1Pair h} (hpq : p ≠ q) :
    Disjoint (hostEndpts (HostE.bridgeE p)) (hostEndpts (HostE.bridgeE q)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [hostEndpts, hostSrc, hostDst, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
  rcases hv1 with rfl | rfl <;> rcases hv2 with h' | h'
  · exact hpq (HostV.midL.inj h')
  · cases h'
  · cases h'
  · exact hpq (HostV.midR.inj h')

/-- **Model Extraction from a Good Host Routing**:
if `V : HostV h → Fin n` (`2 ≤ h`) and paths `P e : Γ.Path (V (hostSrc e)) (V (hostDst e))`
satisfy that for every pair of vertex-disjoint host edges `(e₁, e₂)`, the paths `P e₁` and
`P e₂` are vertex-disjoint and non-adjacent in `Γ`, then `K_h^{(1)}` is an induced minor of `Γ`. -/
private theorem model_from_good_routing {h n : ℕ} (hh : 2 ≤ h) {Γ : SimpleGraph (Fin n)}
    (V : HostV h → Fin n)
    (P : ∀ e : HostE h, Γ.Path (V (hostSrc e)) (V (hostDst e)))
    (hgood : ∀ e₁ e₂ : HostE h, Disjoint (hostEndpts e₁) (hostEndpts e₂) →
      ∀ u ∈ (P e₁).1.support, ∀ v ∈ (P e₂).1.support, u ≠ v ∧ ¬ Γ.Adj u v) :
    IsInducedMinorOf (subdiv1Clique h) Γ := by
  classical
  let B : Fin h → Finset (Fin n) := fun i =>
    (clusterEdges i).biUnion (fun e => (P e).1.support.toFinset)
  have hwalk_sub_reach : ∀ {S : Finset (Fin n)} {s t : Fin n} (q : Γ.Walk s t),
      (∀ z ∈ q.support, z ∈ S) →
      ∀ (hs : s ∈ S) (ht : t ∈ S),
        (Γ.induce {v : Fin n | v ∈ S}).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
    intro S s t q
    induction q with
    | nil => intro _ hs ht; exact SimpleGraph.Reachable.refl _
    | @cons a b _ hab q' ih =>
      intro hsub ha ht
      have hb : b ∈ S :=
        hsub b (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem a q'.start_mem_support)
      have hstep : (Γ.induce {v : Fin n | v ∈ S}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hstep.reachable.trans (ih (fun z hz =>
        hsub z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz)) hb ht)
  -- Every cluster `B i` contains all `V (clustV i k)` and is nonempty & connected!
  have hclustV_mem : ∀ (i k : Fin h), V (HostV.clustV i k) ∈ B i := by
    intro i k
    by_cases hk : k.val < h - 1
    · let e := HostE.clustE i ⟨k.val, hk⟩
      have he : e ∈ clusterEdges i := by simp [clusterEdges, e]
      refine Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr ?_⟩
      have hsrc : hostSrc e = HostV.clustV i k := by simp [hostSrc, e]
      rw [← hsrc]; exact (P e).1.start_mem_support
    · have hkpos : 0 < k.val := by omega
      let e := HostE.clustE i ⟨k.val - 1, by omega⟩
      have he : e ∈ clusterEdges i := by simp [clusterEdges, e]
      refine Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr ?_⟩
      have hdst : hostDst e = HostV.clustV i k := by
        simp only [hostDst, e]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [← hdst]; exact (P e).1.end_mem_support
  have hB_ne : ∀ i : Fin h, (B i).Nonempty := fun i =>
    ⟨V (HostV.clustV i ⟨0, by omega⟩), hclustV_mem i ⟨0, by omega⟩⟩
  have hB_conn : ∀ i : Fin h, (Γ.induce {v : Fin n | v ∈ B i}).Connected := by
    intro i
    let base : {v : Fin n // v ∈ B i} := ⟨V (HostV.clustV i ⟨0, by omega⟩), hclustV_mem i _⟩
    have hreach_k : ∀ m : ℕ, ∀ (hm : m < h),
        (Γ.induce {v : Fin n | v ∈ B i}).Reachable base
          ⟨V (HostV.clustV i ⟨m, hm⟩), hclustV_mem i ⟨m, hm⟩⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hm' : m < h := by omega
        let e := HostE.clustE i ⟨m, by omega⟩
        have he : e ∈ clusterEdges i := by simp [clusterEdges, e]
        have hsub : ∀ z ∈ (P e).1.support, z ∈ B i := fun z hz =>
          Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr hz⟩
        have hstep :=
          hwalk_sub_reach (P e).1 hsub (hclustV_mem i ⟨m, hm'⟩) (hclustV_mem i ⟨m + 1, hm⟩)
        exact (ih hm').trans hstep
    have hreach_all : ∀ a : {v : Fin n // v ∈ B i},
        (Γ.induce {v : Fin n | v ∈ B i}).Reachable base a := by
      intro a
      obtain ⟨e, he, ha_supp⟩ := Finset.mem_biUnion.mp a.2
      have ha_list : a.1 ∈ (P e).1.support := List.mem_toFinset.mp ha_supp
      have hsub : ∀ z ∈ (P e).1.support, z ∈ B i := fun z hz =>
        Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr hz⟩
      have hhm := (Finset.mem_filter.mp he).2
      cases e with
      | clustE j k =>
        dsimp only at hhm; subst hhm
        have hq := hwalk_sub_reach ((P (HostE.clustE j k)).1.takeUntil a.1 ha_list)
          (fun z hz => hsub z ((P _).1.support_takeUntil_subset_support ha_list hz))
          (hclustV_mem j ⟨k.val, by omega⟩) a.2
        exact (hreach_k k.val (by omega)).trans hq
      | legL p =>
        dsimp only at hhm; subst hhm
        have hq := hwalk_sub_reach ((P (HostE.legL p)).1.takeUntil a.1 ha_list)
          (fun z hz => hsub z ((P _).1.support_takeUntil_subset_support ha_list hz))
          (hclustV_mem p.1.1 p.1.2) a.2
        exact (hreach_k p.1.2.val p.1.2.isLt).trans hq
      | bridgeE p => exact False.elim hhm
      | legR p =>
        dsimp only at hhm; subst hhm
        have hq := hwalk_sub_reach ((P (HostE.legR p)).1.dropUntil a.1 ha_list)
          (fun z hz => hsub z ((P _).1.support_dropUntil_subset_support ha_list hz))
          a.2 (hclustV_mem p.1.2 p.1.1)
        exact (hreach_k p.1.1.val p.1.1.isLt).trans hq.symm
    exact @SimpleGraph.Connected.mk _ _ (fun a b => (hreach_all a).symm.trans (hreach_all b)) ⟨base⟩
  have hBB_sep : ∀ i j : Fin h, i ≠ j →
      Disjoint (B i) (B j) ∧ ∀ u ∈ B i, ∀ v ∈ B j, ¬ Γ.Adj u v := by
    intro i j hij
    have hboth : ∀ u ∈ B i, ∀ v ∈ B j, u ≠ v ∧ ¬ Γ.Adj u v := by
      intro u hu v hv
      obtain ⟨e₁, he₁, hu₁⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨e₂, he₂, hv₂⟩ := Finset.mem_biUnion.mp hv
      exact hgood e₁ e₂ (clusterEdges_disjoint_endpts hij he₁ he₂) u
        (List.mem_toFinset.mp hu₁) v (List.mem_toFinset.mp hv₂)
    refine ⟨Finset.disjoint_left.mpr fun u hui huj => (hboth u hui u huj).1 rfl,
      fun u hu v hv => (hboth u hu v hv).2⟩
  -- For each `p : Subdiv1Pair h`, extract minimal bridge set `E p ⊆ (P (bridgeE p)).1.support`.
  have hexE : ∀ p : Subdiv1Pair h,
      ∃ S : Finset (Fin n),
        S.Nonempty ∧
        S ⊆ (P (HostE.bridgeE p)).1.support.toFinset ∧
        Disjoint S (B p.1.1) ∧
        Disjoint S (B p.1.2) ∧
        (Γ.induce {v : Fin n | v ∈ S}).Connected ∧
        (∃ u ∈ B p.1.1, ∃ v ∈ S, Γ.Adj u v) ∧
        (∃ u ∈ B p.1.2, ∃ v ∈ S, Γ.Adj u v) := by
    intro p
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hsep := hBB_sep p.1.1 p.1.2 hne
    have hstart : V (HostV.midL p) ∈ B p.1.1 := by
      have he : HostE.legL p ∈ clusterEdges p.1.1 := by simp [clusterEdges]
      exact Finset.mem_biUnion.mpr ⟨HostE.legL p, he,
        List.mem_toFinset.mpr (P (HostE.legL p)).1.end_mem_support⟩
    have hend : V (HostV.midR p) ∈ B p.1.2 := by
      have he : HostE.legR p ∈ clusterEdges p.1.2 := by simp [clusterEdges]
      exact Finset.mem_biUnion.mpr ⟨HostE.legR p, he,
        List.mem_toFinset.mpr (P (HostE.legR p)).1.start_mem_support⟩
    exact extract_minimal_bridge_subpath hsep.1 hsep.2 (P (HostE.bridgeE p)).1 hstart hend
  let E : Subdiv1Pair h → Finset (Fin n) := fun p => Classical.choose (hexE p)
  have hE_spec : ∀ p : Subdiv1Pair h,
      (E p).Nonempty ∧
      E p ⊆ (P (HostE.bridgeE p)).1.support.toFinset ∧
      Disjoint (E p) (B p.1.1) ∧
      Disjoint (E p) (B p.1.2) ∧
      (Γ.induce {v : Fin n | v ∈ E p}).Connected ∧
      (∃ u ∈ B p.1.1, ∃ v ∈ E p, Γ.Adj u v) ∧
      (∃ u ∈ B p.1.2, ∃ v ∈ E p, Γ.Adj u v) := fun p => Classical.choose_spec (hexE p)
  refine isInducedMinorOf_subdiv1Clique_of_parts B E hB_ne (fun p => (hE_spec p).1) hB_conn
    (fun p => (hE_spec p).2.2.2.2.1) (fun i j hij => (hBB_sep i j hij).1) ?_ ?_
    (fun i j hij => (hBB_sep i j hij).2) ?_ ?_
  · intro p q hpq
    rw [Finset.disjoint_left]; intro u hup huq
    have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hup)
    have h2 := List.mem_toFinset.mp ((hE_spec q).2.1 huq)
    exact (hgood (HostE.bridgeE p) (HostE.bridgeE q) (bridge_disjoint_bridge hpq) u h1 u h2).1 rfl
  · intro i p
    by_cases hi1 : i = p.1.1
    · subst hi1; exact (hE_spec p).2.2.1.symm
    · by_cases hi2 : i = p.1.2
      · subst hi2; exact (hE_spec p).2.2.2.1.symm
      · rw [Finset.disjoint_left]; intro u hui hup
        obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hui
        have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hup)
        have h2 := List.mem_toFinset.mp hue
        exact (hgood (HostE.bridgeE p) e (bridge_disjoint_clusterEdges hi1 hi2 he) u h1 u h2).1 rfl
  · intro p q hpq u hup v hvq
    have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hup)
    have h2 := List.mem_toFinset.mp ((hE_spec q).2.1 hvq)
    exact (hgood (HostE.bridgeE p) (HostE.bridgeE q) (bridge_disjoint_bridge hpq) u h1 v h2).2
  · intro i p
    constructor
    · rintro ⟨u, hui, v, hvp, huv⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hui
      have h1 := List.mem_toFinset.mp ((hE_spec p).2.1 hvp)
      have h2 := List.mem_toFinset.mp hue
      exact (hgood (HostE.bridgeE p) e (bridge_disjoint_clusterEdges hnot.1 hnot.2 he)
        v h1 u h2).2 huv.symm
    · rintro (rfl | rfl)
      · exact (hE_spec p).2.2.2.2.2.1
      · exact (hE_spec p).2.2.2.2.2.2

/-! ### 3c. Concurrent Flows, Finite Product Probability Space, and LLL Congestion Lower Bound -/

section ConcurrentFlow

/-- Every host edge has distinct endpoints. -/
private theorem hostSrc_ne_hostDst {h : ℕ} (e : HostE h) : hostSrc e ≠ hostDst e := by
  cases e with
  | clustE i k =>
    intro heq
    have hv := congrArg Fin.val (HostV.clustV.inj heq).2
    simp at hv
  | legL p => intro heq; cases heq
  | bridgeE p => intro heq; cases heq
  | legR p => intro heq; cases heq

/-- Type of concurrent flows on `Γ`: assigns a real weight to every simple `(s, t)`-path. -/
private abbrev FlowType {n : ℕ} (Γ : SimpleGraph (Fin n)) :=
  ∀ s t : Fin n, Γ.Path s t → ℝ

open Classical in
/-- The compact convex simplex of valid concurrent flows on `Γ`. -/
private def FlowSimplex {n : ℕ} (Γ : SimpleGraph (Fin n)) : Set (FlowType Γ) :=
  { F | (∀ s t p, 0 ≤ F s t p) ∧ (∀ s t, ∑ p : Γ.Path s t, F s t p = 1) }

open Classical in
/-- Vertex congestion `ν_F(v)` of a concurrent flow `F` under demand measure `μ`. -/
private noncomputable def flowCong {n : ℕ} {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    (F : FlowType Γ) (v : Fin n) : ℝ :=
  ∑ s : Fin n, ∑ t : Fin n, μ s * μ t *
    ∑ p : Γ.Path s t, F s t p * (if v ∈ p.1.support then (1 : ℝ) else 0)

open Classical in
private theorem flowCong_nonneg {n : ℕ} {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    {F : FlowType Γ} (hF : F ∈ FlowSimplex Γ) (v : Fin n) :
    0 ≤ flowCong μ F v :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (le_of_lt (μ.pos s)) (le_of_lt (μ.pos t)))
      (Finset.sum_nonneg fun p _ => mul_nonneg (hF.1 s t p) (by split_ifs <;> norm_num))

/-- Finite sample space for the LLL routing of `Γ_sub(h)` into `Γ`:
samples `V : HostV h → Fin n` and a path `P e : Γ.Path (V (hostSrc e)) (V (hostDst e))`
for each host edge `e`. -/
private abbrev HostSample (h n : ℕ) (Γ : SimpleGraph (Fin n)) :=
  Σ V : HostV h → Fin n, ∀ e : HostE h, Γ.Path (V (hostSrc e)) (V (hostDst e))

private noncomputable def hostProb {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (μ : ProbMeasure n) (F : FlowType Γ) (ω : HostSample h n Γ) : ℝ :=
  (∏ a : HostV h, μ (ω.1 a)) *
    (∏ e : HostE h, F (ω.1 (hostSrc e)) (ω.1 (hostDst e)) (ω.2 e))

private theorem hostProb_nonneg {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (μ : ProbMeasure n) {F : FlowType Γ} (hF : F ∈ FlowSimplex Γ)
    (ω : HostSample h n Γ) : 0 ≤ hostProb μ F ω :=
  mul_nonneg (Finset.prod_nonneg fun a _ => le_of_lt (μ.pos (ω.1 a)))
    (Finset.prod_nonneg fun e _ => hF.1 _ _ (ω.2 e))

/-- Helper: sum of a product over a dependent Pi type splits across any subset `E ⊆ α`. -/
private theorem sum_pi_split_subset {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (E : Finset α) (g : (∀ a : α, β a) → ℝ) :
    ∑ f : (∀ a : α, β a), g f =
      ∑ f₁ : (∀ a : E, β a.1), ∑ f₂ : (∀ a : {a : α // a ∉ E}, β a.1),
        g (fun a => if ha : a ∈ E then f₁ ⟨a, ha⟩ else f₂ ⟨a, ha⟩) := by
  let e : (∀ a : α, β a) ≃ (∀ a : E, β a.1) × (∀ a : {a : α // a ∉ E}, β a.1) :=
    { toFun := fun f => (fun a => f a.1, fun a => f a.1)
      invFun := fun p a => if ha : a ∈ E then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
      left_inv := fun f => by funext a; by_cases ha : a ∈ E <;> simp [ha]
      right_inv := fun ⟨f₁, f₂⟩ => by
        ext ⟨a, ha⟩
        · simp [ha]
        · simp [ha] }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e g _ (fun f => by
    congr 1; funext a; by_cases ha : a ∈ E <;> simp [e, ha])

open Classical in
/-- Helper: for any subset `E ⊆ HostE h` and `f` depending only on `P|_E`, summing
`(∏ e, F _ _ (P e)) * f (P|_E)` over all `P` collapses the unused edges `e ∉ E` to `1`. -/
private theorem sum_paths_restrict {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    {F : FlowType Γ} (hF : F ∈ FlowSimplex Γ)
    (V : HostV h → Fin n) (E : Finset (HostE h))
    (φ : (∀ e : E, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))) → ℝ) :
    ∑ P : (∀ e : HostE h, Γ.Path (V (hostSrc e)) (V (hostDst e))),
      (∏ e : HostE h, F (V (hostSrc e)) (V (hostDst e)) (P e)) * φ (fun e => P e.1) =
    ∑ P₁ : (∀ e : E, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))),
      (∏ e : E, F (V (hostSrc e.1)) (V (hostDst e.1)) (P₁ e)) * φ P₁ := by
  classical
  rw [sum_pi_split_subset E]
  apply Finset.sum_congr rfl; intro P₁ _
  have hprod : ∀ P₂ : (∀ e : {e : HostE h // e ∉ E}, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))),
      (∏ e : HostE h, F (V (hostSrc e)) (V (hostDst e))
        (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩)) *
      φ (fun e => if he : e.1 ∈ E then P₁ ⟨e.1, he⟩ else P₂ ⟨e.1, he⟩) =
      ((∏ e : E, F (V (hostSrc e.1)) (V (hostDst e.1)) (P₁ e)) * φ P₁) *
        (∏ e : {e : HostE h // e ∉ E}, F (V (hostSrc e.1)) (V (hostDst e.1)) (P₂ e)) := by
    intro P₂
    have hφ : (fun e : E => if he : e.1 ∈ E then P₁ ⟨e.1, he⟩ else P₂ ⟨e.1, he⟩) = P₁ := by
      funext e; simp [e.2]
    rw [hφ]
    have hsplit : ∏ e : HostE h, F (V (hostSrc e)) (V (hostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩) =
        (∏ e ∈ E, F (V (hostSrc e)) (V (hostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩)) *
        (∏ e ∈ Finset.univ \ E, F (V (hostSrc e)) (V (hostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ E)]
    have h1 : ∏ e ∈ E, F (V (hostSrc e)) (V (hostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩) =
        ∏ e : E, F (V (hostSrc e.1)) (V (hostDst e.1)) (P₁ e) := by
      rw [← Finset.prod_attach E, Finset.univ_eq_attach]
      exact Finset.prod_congr rfl fun e _ => by simp [e.2]
    have h2 : ∏ e ∈ Finset.univ \ E, F (V (hostSrc e)) (V (hostDst e))
          (if he : e ∈ E then P₁ ⟨e, he⟩ else P₂ ⟨e, he⟩) =
        ∏ e : {e : HostE h // e ∉ E}, F (V (hostSrc e.1)) (V (hostDst e.1)) (P₂ e) := by
      rw [← Finset.prod_coe_sort (Finset.univ \ E)]
      refine Fintype.prod_equiv
        ({ toFun := fun e => ⟨e.1, (Finset.mem_sdiff.mp e.2).2⟩
           invFun := fun e => ⟨e.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } :
          {e : HostE h // e ∈ Finset.univ \ E} ≃ {e : HostE h // e ∉ E}) _ _ ?_
      intro e; simp [(Finset.mem_sdiff.mp e.2).2]
    rw [hsplit, h1, h2]; ring
  rw [Finset.sum_congr rfl (fun P₂ _ => hprod P₂), ← Finset.mul_sum]
  have hsum1 : ∑ P₂ : (∀ e : {e : HostE h // e ∉ E}, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))),
      ∏ e : {e : HostE h // e ∉ E}, F (V (hostSrc e.1)) (V (hostDst e.1)) (P₂ e) = 1 := by
    rw [← Fintype.prod_sum]
    apply Finset.prod_eq_one; intro e _
    exact hF.2 (V (hostSrc e.1)) (V (hostDst e.1))
  rw [hsum1, mul_one]

open Classical in
/-- Total probability mass on `HostSample h n Γ` equals `1`. -/
private theorem hostProb_sum_eq_one {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (μ : ProbMeasure n) {F : FlowType Γ} (hF : F ∈ FlowSimplex Γ) :
    ∑ ω : HostSample h n Γ, hostProb μ F ω = 1 := by
  classical
  rw [Fintype.sum_sigma]
  have hinner : ∀ V : HostV h → Fin n,
      ∑ P : (∀ e : HostE h, Γ.Path (V (hostSrc e)) (V (hostDst e))),
        hostProb μ F ⟨V, P⟩ = ∏ a : HostV h, μ (V a) := by
    intro V
    unfold hostProb
    dsimp only
    rw [← Finset.mul_sum, ← Fintype.prod_sum, Finset.prod_eq_one (fun e _ => hF.2 _ _), mul_one]
  rw [Finset.sum_congr rfl (fun V _ => hinner V), ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one

open Classical in
/-- **Master Independence / Factorization Theorem on `HostSample h n Γ`**:
if `A ⊆ HostV h`, `E₁, E₂ ⊆ HostE h` are disjoint with all endpoints of `E₁` in `A` and all
endpoints of `E₂` outside `A`, and `φ₁, φ₂ : HostSample h n Γ → ℝ` depend only on the paths
indexed by `E₁` and `E₂` respectively, then their expectations multiply:
`E[φ₁ · φ₂] = E[φ₁] · E[φ₂]`. -/
private theorem hostProb_expect_mul_of_disjoint {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (μ : ProbMeasure n) {F : FlowType Γ} (hF : F ∈ FlowSimplex Γ)
    (A : Finset (HostV h)) (E₁ E₂ : Finset (HostE h))
    (hE₁ : ∀ e ∈ E₁, hostSrc e ∈ A ∧ hostDst e ∈ A)
    (hE₂ : ∀ e ∈ E₂, hostSrc e ∉ A ∧ hostDst e ∉ A)
    (φ₁ φ₂ : HostSample h n Γ → ℝ)
    (hφ₁ : ∀ ω ω' : HostSample h n Γ,
      (∀ e ∈ E₁, (ω.2 e).1.support = (ω'.2 e).1.support) → φ₁ ω = φ₁ ω')
    (hφ₂ : ∀ ω ω' : HostSample h n Γ,
      (∀ e ∈ E₂, (ω.2 e).1.support = (ω'.2 e).1.support) → φ₂ ω = φ₂ ω') :
    (∑ ω : HostSample h n Γ, hostProb μ F ω * (φ₁ ω * φ₂ ω)) =
      (∑ ω : HostSample h n Γ, hostProb μ F ω * φ₁ ω) *
        (∑ ω : HostSample h n Γ, hostProb μ F ω * φ₂ ω) := by
  classical
  have hE_disj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (hE₂ e h2).1 (hE₁ e h1).1
  -- Define canonical representatives on `A` and `Aᶜ` so `φ₁`, `φ₂` factor cleanly!
  -- Even simpler: pick ANY dummy vertex `v₀ : Fin n` and dummy path from `v₀` to `v₀`.
  let v₀ : Fin n := ⟨0, μ.pos_n⟩
  -- For any `V_A : A → Fin n`, extend it to `HostV h → Fin n` by `v₀` outside `A`, and
  -- define `Φ₁ V_A` as the weighted sum over `P₁` on `E₁`!
  let extA : (A → Fin n) → (HostV h → Fin n) := fun VA a => if ha : a ∈ A then VA ⟨a, ha⟩ else v₀
  let extB : ({a : HostV h // a ∉ A} → Fin n) → (HostV h → Fin n) :=
    fun VB a => if ha : a ∈ A then v₀ else VB ⟨a, ha⟩
  -- For any `V : HostV h → Fin n`, lift a partial path family on `E₁` to a full `HostSample`
  -- using `SimpleGraph.Path.nil` on dummy edges (or any path when `V` matches `extA VA`).
  -- Wait: on `E₁` only, `φ₁` depends ONLY on `fun e : E₁ => (P e).1.support`!
  -- Define `ψ₁` on `E₁ → List (Fin n)` and `ψ₂` on `E₂ → List (Fin n)`!
  let ψ₁ : (E₁ → List (Fin n)) → ℝ := fun L =>
    if h : ∃ ω : HostSample h n Γ, ∀ e : E₁, (ω.2 e.1).1.support = L e then
      φ₁ (Classical.choose h)
    else 0
  let ψ₂ : (E₂ → List (Fin n)) → ℝ := fun L =>
    if h : ∃ ω : HostSample h n Γ, ∀ e : E₂, (ω.2 e.1).1.support = L e then
      φ₂ (Classical.choose h)
    else 0
  have hψ₁ : ∀ ω : HostSample h n Γ, φ₁ ω = ψ₁ (fun e => (ω.2 e.1).1.support) := by
    intro ω
    have hex : ∃ ω' : HostSample h n Γ, ∀ e : E₁, (ω'.2 e.1).1.support = (ω.2 e.1).1.support :=
      ⟨ω, fun _ => rfl⟩
    dsimp only [ψ₁]; rw [dif_pos hex]
    exact hφ₁ ω (Classical.choose hex) (fun e he => (Classical.choose_spec hex ⟨e, he⟩).symm)
  have hψ₂ : ∀ ω : HostSample h n Γ, φ₂ ω = ψ₂ (fun e => (ω.2 e.1).1.support) := by
    intro ω
    have hex : ∃ ω' : HostSample h n Γ, ∀ e : E₂, (ω'.2 e.1).1.support = (ω.2 e.1).1.support :=
      ⟨ω, fun _ => rfl⟩
    dsimp only [ψ₂]; rw [dif_pos hex]
    exact hφ₂ ω (Classical.choose hex) (fun e he => (Classical.choose_spec hex ⟨e, he⟩).symm)
  -- Define the factored quantities `I₁` (depending only on `VA : A → Fin n`) and `I₂` (on `VB`).
  let I₁ : (A → Fin n) → ℝ := fun VA =>
    ∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩)
        (VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩)),
      (∏ e : E₁, F _ _ (P₁ e)) * ψ₁ (fun e => (P₁ e).1.support)
  let I₂ : ({a : HostV h // a ∉ A} → Fin n) → ℝ := fun VB =>
    ∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩)
        (VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩)),
      (∏ e : E₂, F _ _ (P₂ e)) * ψ₂ (fun e => (P₂ e).1.support)
  -- Master identity for ANY `g₁, g₂` (applied to `(ψ₁, ψ₂)`, `(ψ₁, 1)`, `(1, ψ₂)`!).
  have hfactor : ∀ (g₁ : (E₁ → List (Fin n)) → ℝ) (g₂ : (E₂ → List (Fin n)) → ℝ),
      (∑ ω : HostSample h n Γ, hostProb μ F ω *
          (g₁ (fun e => (ω.2 e.1).1.support) * g₂ (fun e => (ω.2 e.1).1.support))) =
        (∑ VA : A → Fin n, (∏ a : A, μ (VA a)) *
          ∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩)
              (VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩)),
            (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support)) *
        (∑ VB : {a : HostV h // a ∉ A} → Fin n, (∏ a : {a : HostV h // a ∉ A}, μ (VB a)) *
          ∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩)
              (VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩)),
            (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support)) := by
    intro g₁ g₂
    rw [Fintype.sum_sigma]
    -- Collapse paths outside `E₁ ∪ E₂`, then split `E₁ ∪ E₂` into `E₁` and `E₂`!
    have hinner : ∀ V : HostV h → Fin n,
        (∑ P : (∀ e : HostE h, Γ.Path (V (hostSrc e)) (V (hostDst e))),
          hostProb μ F ⟨V, P⟩ *
            (g₁ (fun e => (P e.1).1.support) * g₂ (fun e => (P e.1).1.support))) =
        (∏ a : HostV h, μ (V a)) *
          ((∑ P₁ : (∀ e : E₁, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))),
              (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support)) *
           (∑ P₂ : (∀ e : E₂, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))),
              (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support))) := by
      intro V
      unfold hostProb
      have hpull : ∀ P : (∀ e : HostE h, Γ.Path (V (hostSrc e)) (V (hostDst e))),
          (∏ a : HostV h, μ (V a)) * (∏ e : HostE h, F (V (hostSrc e)) (V (hostDst e)) (P e)) *
            (g₁ (fun e => (P e.1).1.support) * g₂ (fun e => (P e.1).1.support)) =
          (∏ a : HostV h, μ (V a)) *
            ((∏ e : HostE h, F (V (hostSrc e)) (V (hostDst e)) (P e)) *
              (g₁ (fun e => (P e.1).1.support) * g₂ (fun e => (P e.1).1.support))) :=
        fun _ => by ring
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      let φ12 : (∀ e : (E₁ ∪ E₂ : Finset (HostE h)),
          Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))) → ℝ := fun P12 =>
        g₁ (fun e => (P12 ⟨e.1, Finset.mem_union_left E₂ e.2⟩).1.support) *
        g₂ (fun e => (P12 ⟨e.1, Finset.mem_union_right E₁ e.2⟩).1.support)
      have hstep1 := sum_paths_restrict hF V (E₁ ∪ E₂) φ12
      rw [hstep1]
      -- Split `∀ e : E₁ ∪ E₂, ...` into `(∀ e : E₁, ...) × (∀ e : E₂, ...)`!
      let eSplit : (∀ e : (E₁ ∪ E₂ : Finset (HostE h)),
            Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))) ≃
          (∀ e : E₁, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))) ×
          (∀ e : E₂, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))) :=
        { toFun := fun P =>
            (fun e => P ⟨e.1, Finset.mem_union_left E₂ e.2⟩,
             fun e => P ⟨e.1, Finset.mem_union_right E₁ e.2⟩)
          invFun := fun ⟨P₁, P₂⟩ e =>
            if h1 : e.1 ∈ E₁ then P₁ ⟨e.1, h1⟩
            else P₂ ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h1⟩
          left_inv := fun P => by
            funext ⟨e, he⟩
            by_cases h1 : e ∈ E₁ <;> simp [h1]
          right_inv := fun ⟨P₁, P₂⟩ => by
            ext ⟨e, he⟩
            · simp [he]
            · have hnot : e ∉ E₁ := Finset.disjoint_right.mp hE_disj he
              simp [hnot] }
      rw [Fintype.sum_equiv eSplit _ (fun q =>
        ((∏ e : E₁, F _ _ (q.1 e)) * g₁ (fun e => (q.1 e).1.support)) *
        ((∏ e : E₂, F _ _ (q.2 e)) * g₂ (fun e => (q.2 e).1.support)))]
      · rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum]
      · intro P12
        have hprod_u : (∏ e : (E₁ ∪ E₂ : Finset (HostE h)), F _ _ (P12 e)) =
            (∏ e : E₁, F _ _ (P12 ⟨e.1, Finset.mem_union_left E₂ e.2⟩)) *
            (∏ e : E₂, F _ _ (P12 ⟨e.1, Finset.mem_union_right E₁ e.2⟩)) := by
          let Fext : HostE h → ℝ := fun e =>
            if he : e ∈ E₁ ∪ E₂ then F _ _ (P12 ⟨e, he⟩) else 1
          have hlhs : ∏ e : (E₁ ∪ E₂ : Finset (HostE h)), F _ _ (P12 e) =
              ∏ e ∈ E₁ ∪ E₂, Fext e := by
            rw [← Finset.prod_attach (E₁ ∪ E₂), Finset.univ_eq_attach]
            exact Finset.prod_congr rfl fun e _ => by dsimp only [Fext]; rw [dif_pos e.2]
          have hr1 : ∏ e : E₁, F _ _ (P12 ⟨e.1, Finset.mem_union_left E₂ e.2⟩) =
              ∏ e ∈ E₁, Fext e := by
            rw [← Finset.prod_attach E₁, Finset.univ_eq_attach]
            exact Finset.prod_congr rfl fun e _ => by
              dsimp only [Fext]; rw [dif_pos (Finset.mem_union_left E₂ e.2)]
          have hr2 : ∏ e : E₂, F _ _ (P12 ⟨e.1, Finset.mem_union_right E₁ e.2⟩) =
              ∏ e ∈ E₂, Fext e := by
            rw [← Finset.prod_attach E₂, Finset.univ_eq_attach]
            exact Finset.prod_congr rfl fun e _ => by
              dsimp only [Fext]; rw [dif_pos (Finset.mem_union_right E₁ e.2)]
          rw [hlhs, hr1, hr2, Finset.prod_union hE_disj]
        simp only [φ12, eSplit, Equiv.coe_fn_mk]
        rw [hprod_u]; ring
    rw [Finset.sum_congr rfl (fun V _ => hinner V)]
    -- Now split `V : HostV h → Fin n` into `(VA : A → Fin n) × (VB : Aᶜ → Fin n)`!
    rw [sum_pi_split_subset A, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro VA _
    apply Finset.sum_congr rfl; intro VB _
    let V : HostV h → Fin n := fun a => if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩
    have hμ_split : (∏ a : HostV h, μ (V a)) =
        (∏ a : A, μ (VA a)) * (∏ a : {a : HostV h // a ∉ A}, μ (VB a)) := by
      have h1 : ∏ a : HostV h, μ (V a) =
          (∏ a ∈ A, μ (V a)) * (∏ a ∈ Finset.univ \ A, μ (V a)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ A)]
      have hA : ∏ a ∈ A, μ (V a) = ∏ a : A, μ (VA a) := by
        rw [← Finset.prod_attach A, Finset.univ_eq_attach]
        exact Finset.prod_congr rfl fun a _ => by simp [V, a.2]
      have hB : ∏ a ∈ Finset.univ \ A, μ (V a) = ∏ a : {a : HostV h // a ∉ A}, μ (VB a) := by
        rw [← Finset.prod_coe_sort (Finset.univ \ A)]
        refine Fintype.prod_equiv
          ({ toFun := fun a => ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
             invFun := fun a => ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl } :
            {a : HostV h // a ∈ Finset.univ \ A} ≃ {a : HostV h // a ∉ A}) _ _ ?_
        intro a; simp [V, (Finset.mem_sdiff.mp a.2).2]
      rw [h1, hA, hB]
    have hP1 : (∑ P₁ : (∀ e : E₁, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))),
          (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support)) =
        ∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩)
            (VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩)),
          (∏ e : E₁, F _ _ (P₁ e)) * g₁ (fun e => (P₁ e).1.support) := by
      have hsrc : ∀ e : E₁, V (hostSrc e.1) = VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩ :=
        fun e => dif_pos (hE₁ e.1 e.2).1
      have hdst : ∀ e : E₁, V (hostDst e.1) = VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩ :=
        fun e => dif_pos (hE₁ e.1 e.2).2
      let castP : (∀ e : E₁, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))) ≃
          (∀ e : E₁, Γ.Path (VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩)
            (VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩)) :=
        Equiv.piCongrRight fun e =>
          { toFun := fun p => ⟨p.1.copy (hsrc e) (hdst e), by simp [p.2]⟩
            invFun := fun p => ⟨p.1.copy (hsrc e).symm (hdst e).symm, by simp [p.2]⟩
            left_inv := fun p => Subtype.ext (by simp)
            right_inv := fun p => Subtype.ext (by simp) }
      refine Fintype.sum_equiv castP _ _ fun P₁ => ?_
      have hF_copy : ∀ {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Γ.Path u₁ v₁),
          F u₁ v₁ p = F u₂ v₂ ⟨p.1.copy hu hv, by simp [p.2]⟩ := by
        intro u₁ u₂ v₁ v₂ hu hv p; subst hu; subst hv; rfl
      have hF_eq : ∀ e : E₁,
          F (V (hostSrc e.1)) (V (hostDst e.1)) (P₁ e) =
            F (VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩) (VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩)
              (castP P₁ e) := fun e => hF_copy (hsrc e) (hdst e) (P₁ e)
      have hsupp : (fun e : E₁ => (P₁ e).1.support) = (fun e : E₁ => (castP P₁ e).1.support) := by
        funext e; simp [castP]
      rw [Finset.prod_congr rfl (fun e _ => hF_eq e), hsupp]
    have hP2 : (∑ P₂ : (∀ e : E₂, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))),
          (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support)) =
        ∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩)
            (VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩)),
          (∏ e : E₂, F _ _ (P₂ e)) * g₂ (fun e => (P₂ e).1.support) := by
      have hsrc : ∀ e : E₂, V (hostSrc e.1) = VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩ :=
        fun e => dif_neg (hE₂ e.1 e.2).1
      have hdst : ∀ e : E₂, V (hostDst e.1) = VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩ :=
        fun e => dif_neg (hE₂ e.1 e.2).2
      let castP : (∀ e : E₂, Γ.Path (V (hostSrc e.1)) (V (hostDst e.1))) ≃
          (∀ e : E₂, Γ.Path (VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩)
            (VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩)) :=
        Equiv.piCongrRight fun e =>
          { toFun := fun p => ⟨p.1.copy (hsrc e) (hdst e), by simp [p.2]⟩
            invFun := fun p => ⟨p.1.copy (hsrc e).symm (hdst e).symm, by simp [p.2]⟩
            left_inv := fun p => Subtype.ext (by simp)
            right_inv := fun p => Subtype.ext (by simp) }
      refine Fintype.sum_equiv castP _ _ fun P₂ => ?_
      have hF_copy : ∀ {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Γ.Path u₁ v₁),
          F u₁ v₁ p = F u₂ v₂ ⟨p.1.copy hu hv, by simp [p.2]⟩ := by
        intro u₁ u₂ v₁ v₂ hu hv p; subst hu; subst hv; rfl
      have hF_eq : ∀ e : E₂,
          F (V (hostSrc e.1)) (V (hostDst e.1)) (P₂ e) =
            F (VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩) (VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩)
              (castP P₂ e) := fun e => hF_copy (hsrc e) (hdst e) (P₂ e)
      have hsupp : (fun e : E₂ => (P₂ e).1.support) = (fun e : E₂ => (castP P₂ e).1.support) := by
        funext e; simp [castP]
      rw [Finset.prod_congr rfl (fun e _ => hF_eq e), hsupp]
    change (∏ a : HostV h, μ (V a)) * _ = _
    rw [hμ_split, hP1, hP2]; ring
  -- Evaluate the two marginal factors using `hfactor` at `(ψ₁, 1)` and `(1, ψ₂)`.
  have hB1 : (∑ VB : {a : HostV h // a ∉ A} → Fin n, (∏ a : {a : HostV h // a ∉ A}, μ (VB a)) *
      ∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩)
          (VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩)),
        (∏ e : E₂, F _ _ (P₂ e)) * (1 : ℝ)) = 1 := by
    have hinner : ∀ VB : {a : HostV h // a ∉ A} → Fin n,
        (∑ P₂ : (∀ e : E₂, Γ.Path (VB ⟨hostSrc e.1, (hE₂ e.1 e.2).1⟩)
            (VB ⟨hostDst e.1, (hE₂ e.1 e.2).2⟩)),
          (∏ e : E₂, F _ _ (P₂ e)) * (1 : ℝ)) = 1 := by
      intro VB
      simp only [mul_one]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun e _ => hF.2 _ _
    simp_rw [hinner, mul_one]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one
  have hA1 : (∑ VA : A → Fin n, (∏ a : A, μ (VA a)) *
      ∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩)
          (VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩)),
        (∏ e : E₁, F _ _ (P₁ e)) * (1 : ℝ)) = 1 := by
    have hinner : ∀ VA : A → Fin n,
        (∑ P₁ : (∀ e : E₁, Γ.Path (VA ⟨hostSrc e.1, (hE₁ e.1 e.2).1⟩)
            (VA ⟨hostDst e.1, (hE₁ e.1 e.2).2⟩)),
          (∏ e : E₁, F _ _ (P₁ e)) * (1 : ℝ)) = 1 := by
      intro VA
      simp only [mul_one]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun e _ => hF.2 _ _
    simp_rw [hinner, mul_one]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one
  have h12 := hfactor ψ₁ ψ₂
  have h10 := hfactor ψ₁ (fun _ => 1)
  have h02 := hfactor (fun _ => 1) ψ₂
  rw [hB1, mul_one] at h10
  rw [hA1, one_mul] at h02
  simp only [mul_one] at h10
  simp only [one_mul] at h02
  have heq12 : ∑ ω : HostSample h n Γ, hostProb μ F ω * (φ₁ ω * φ₂ ω) =
      ∑ ω : HostSample h n Γ, hostProb μ F ω *
        (ψ₁ (fun e => (ω.2 e.1).1.support) * ψ₂ (fun e => (ω.2 e.1).1.support)) :=
    Finset.sum_congr rfl fun ω _ => by rw [hψ₁ ω, hψ₂ ω]
  have heq1 : ∑ ω : HostSample h n Γ, hostProb μ F ω * φ₁ ω =
      ∑ ω : HostSample h n Γ, hostProb μ F ω * ψ₁ (fun e => (ω.2 e.1).1.support) :=
    Finset.sum_congr rfl fun ω _ => by rw [hψ₁ ω]
  have heq2 : ∑ ω : HostSample h n Γ, hostProb μ F ω * φ₂ ω =
      ∑ ω : HostSample h n Γ, hostProb μ F ω * ψ₂ (fun e => (ω.2 e.1).1.support) :=
    Finset.sum_congr rfl fun ω _ => by rw [hψ₂ ω]
  rw [heq12, heq1, heq2, h12, h10, h02]

open Classical in
/-- Marginal single-edge hitting probability: `Pr[v ∈ (P e).support] = flowCong μ F v`. -/
private theorem hostProb_hit_single_edge {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (μ : ProbMeasure n) {F : FlowType Γ} (hF : F ∈ FlowSimplex Γ)
    (e : HostE h) (v : Fin n) :
    ∑ ω : HostSample h n Γ, hostProb μ F ω *
        (if v ∈ (ω.2 e).1.support then (1 : ℝ) else 0) =
      flowCong μ F v := by
  classical
  let A : Finset (HostV h) := hostEndpts e
  have hne : hostSrc e ≠ hostDst e := hostSrc_ne_hostDst e
  rw [Fintype.sum_sigma]
  have hinner : ∀ V : HostV h → Fin n,
      ∑ P : (∀ e' : HostE h, Γ.Path (V (hostSrc e')) (V (hostDst e'))),
        hostProb μ F ⟨V, P⟩ * (if v ∈ (P e).1.support then (1 : ℝ) else 0) =
      (∏ a : HostV h, μ (V a)) *
        ∑ p : Γ.Path (V (hostSrc e)) (V (hostDst e)),
          F (V (hostSrc e)) (V (hostDst e)) p * (if v ∈ p.1.support then (1 : ℝ) else 0) := by
    intro V
    unfold hostProb
    have hpull : ∀ P : (∀ e' : HostE h, Γ.Path (V (hostSrc e')) (V (hostDst e'))),
        (∏ a : HostV h, μ (V a)) * (∏ e' : HostE h, F _ _ (P e')) *
          (if v ∈ (P e).1.support then (1 : ℝ) else 0) =
        (∏ a : HostV h, μ (V a)) *
          ((∏ e' : HostE h, F _ _ (P e')) * (if v ∈ (P e).1.support then (1 : ℝ) else 0)) :=
      fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    let φ : (∀ e' : ({e} : Finset (HostE h)),
        Γ.Path (V (hostSrc e'.1)) (V (hostDst e'.1))) → ℝ :=
      fun P₁ => if v ∈ (P₁ ⟨e, Finset.mem_singleton_self e⟩).1.support then (1 : ℝ) else 0
    have h1 := sum_paths_restrict hF V {e} φ
    rw [h1]
    let eSing : (∀ e' : ({e} : Finset (HostE h)),
          Γ.Path (V (hostSrc e'.1)) (V (hostDst e'.1))) ≃
        Γ.Path (V (hostSrc e)) (V (hostDst e)) :=
      { toFun := fun P₁ => P₁ ⟨e, Finset.mem_singleton_self e⟩
        invFun := fun p e' =>
          have he' : e'.1 = e := Finset.mem_singleton.mp e'.2
          ⟨p.1.copy (by rw [he']) (by rw [he']), by simp [p.2]⟩
        left_inv := fun P₁ => by
          funext ⟨e', he'⟩
          have hEq : e' = e := Finset.mem_singleton.mp he'
          subst hEq; rfl
        right_inv := fun p => Subtype.ext (by simp) }
    refine Fintype.sum_equiv eSing _ _ fun P₁ => ?_
    have hprod : ∏ e' : ({e} : Finset (HostE h)), F _ _ (P₁ e') =
        F (V (hostSrc e)) (V (hostDst e)) (P₁ ⟨e, Finset.mem_singleton_self e⟩) := by
      rw [Finset.prod_eq_single ⟨e, Finset.mem_singleton_self e⟩]
      · intro e' _ hne'; exact absurd (Subtype.ext (Finset.mem_singleton.mp e'.2)) hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod]; rfl
  rw [Finset.sum_congr rfl (fun V _ => hinner V), sum_pi_split_subset A]
  have hsumB : ∀ VA : A → Fin n,
      ∑ VB : {a : HostV h // a ∉ A} → Fin n,
        (∏ a : HostV h, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) *
          ∑ p : Γ.Path (if ha : hostSrc e ∈ A then VA ⟨hostSrc e, ha⟩ else VB ⟨hostSrc e, ha⟩)
              (if ha : hostDst e ∈ A then VA ⟨hostDst e, ha⟩ else VB ⟨hostDst e, ha⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0) =
      (∏ a : A, μ (VA a)) *
        ∑ p : Γ.Path (VA ⟨hostSrc e, Finset.mem_insert_self _ _⟩)
            (VA ⟨hostDst e, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
          F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0) := by
    intro VA
    have hsrcA : hostSrc e ∈ A := Finset.mem_insert_self _ _
    have hdstA : hostDst e ∈ A := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hterm : ∀ VB : {a : HostV h // a ∉ A} → Fin n,
        (∏ a : HostV h, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) *
          (∑ p : Γ.Path (if ha : hostSrc e ∈ A then VA ⟨hostSrc e, ha⟩ else VB ⟨hostSrc e, ha⟩)
              (if ha : hostDst e ∈ A then VA ⟨hostDst e, ha⟩ else VB ⟨hostDst e, ha⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0)) =
        (∏ a : {a : HostV h // a ∉ A}, μ (VB a)) *
          ((∏ a : A, μ (VA a)) *
            ∑ p : Γ.Path (VA ⟨hostSrc e, hsrcA⟩) (VA ⟨hostDst e, hdstA⟩),
              F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0)) := by
      intro VB
      have hμ_split : (∏ a : HostV h, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) =
          (∏ a : A, μ (VA a)) * (∏ a : {a : HostV h // a ∉ A}, μ (VB a)) := by
        have h1 : ∏ a : HostV h, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩) =
            (∏ a ∈ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) *
            (∏ a ∈ Finset.univ \ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩)) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ A)]
        have hA : ∏ a ∈ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩) =
            ∏ a : A, μ (VA a) := by
          rw [← Finset.prod_attach A, Finset.univ_eq_attach]
          exact Finset.prod_congr rfl fun a _ => by simp [a.2]
        have hB : ∏ a ∈ Finset.univ \ A, μ (if ha : a ∈ A then VA ⟨a, ha⟩ else VB ⟨a, ha⟩) =
            ∏ a : {a : HostV h // a ∉ A}, μ (VB a) := by
          rw [← Finset.prod_coe_sort (Finset.univ \ A)]
          refine Fintype.prod_equiv
            ({ toFun := fun a => ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
               invFun := fun a => ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
               left_inv := fun _ => rfl
               right_inv := fun _ => rfl } :
              {a : HostV h // a ∈ Finset.univ \ A} ≃ {a : HostV h // a ∉ A}) _ _ ?_
          intro a; simp [(Finset.mem_sdiff.mp a.2).2]
        rw [h1, hA, hB]
      have hsrc_eq : (if ha : hostSrc e ∈ A then VA ⟨hostSrc e, ha⟩ else VB ⟨hostSrc e, ha⟩) =
          VA ⟨hostSrc e, hsrcA⟩ := dif_pos hsrcA
      have hdst_eq : (if ha : hostDst e ∈ A then VA ⟨hostDst e, ha⟩ else VB ⟨hostDst e, ha⟩) =
          VA ⟨hostDst e, hdstA⟩ := dif_pos hdstA
      have hpath_eq :
          (∑ p : Γ.Path (if ha : hostSrc e ∈ A then VA ⟨hostSrc e, ha⟩ else VB ⟨hostSrc e, ha⟩)
              (if ha : hostDst e ∈ A then VA ⟨hostDst e, ha⟩ else VB ⟨hostDst e, ha⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0)) =
          ∑ p : Γ.Path (VA ⟨hostSrc e, hsrcA⟩) (VA ⟨hostDst e, hdstA⟩),
            F _ _ p * (if v ∈ p.1.support then (1 : ℝ) else 0) := by
        let castP : Γ.Path (if ha : hostSrc e ∈ A then VA ⟨hostSrc e, ha⟩ else VB ⟨hostSrc e, ha⟩)
              (if ha : hostDst e ∈ A then VA ⟨hostDst e, ha⟩ else VB ⟨hostDst e, ha⟩) ≃
            Γ.Path (VA ⟨hostSrc e, hsrcA⟩) (VA ⟨hostDst e, hdstA⟩) :=
          { toFun := fun p => ⟨p.1.copy hsrc_eq hdst_eq, by simp [p.2]⟩
            invFun := fun p => ⟨p.1.copy hsrc_eq.symm hdst_eq.symm, by simp [p.2]⟩
            left_inv := fun p => Subtype.ext (by simp)
            right_inv := fun p => Subtype.ext (by simp) }
        have hF_copy : ∀ {u₁ u₂ v₁ v₂ : Fin n} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Γ.Path u₁ v₁),
            F u₁ v₁ p = F u₂ v₂ ⟨p.1.copy hu hv, by simp [p.2]⟩ := by
          intro u₁ u₂ v₁ v₂ hu hv p; subst hu; subst hv; rfl
        refine Fintype.sum_equiv castP _ _ fun p => ?_
        have h1 := hF_copy hsrc_eq hdst_eq p
        have h2 : (castP p).1.support = p.1.support := by simp [castP]
        rw [h1, h2]; rfl
      rw [hμ_split, hpath_eq]; ring
    rw [Finset.sum_congr rfl (fun VB _ => hterm VB), ← Finset.sum_mul]
    have hsum1 : ∑ VB : {a : HostV h // a ∉ A} → Fin n,
        ∏ a : {a : HostV h // a ∉ A}, μ (VB a) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => μ.sum_eq_one
    rw [hsum1, one_mul]
  rw [Finset.sum_congr rfl (fun VA _ => hsumB VA)]
  -- Identify `A → Fin n` with `Fin n × Fin n` via `(VA src, VA dst)`.
  let sA : A := ⟨hostSrc e, Finset.mem_insert_self _ _⟩
  let dA : A := ⟨hostDst e, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hsd_ne : sA ≠ dA := fun h => hne (congrArg Subtype.val h)
  let ePair : (A → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun VA => (VA sA, VA dA)
      invFun := fun p a => if a = sA then p.1 else p.2
      left_inv := fun VA => by
        funext ⟨a, ha⟩
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp [sA]
        · have hEq : a = hostDst e := Finset.mem_singleton.mp ha'
          subst hEq
          have hne' : (⟨hostDst e, ha⟩ : A) ≠ sA := hsd_ne.symm
          simp [hne', dA]
      right_inv := fun ⟨s, t⟩ => by dsimp only; rw [if_pos rfl, if_neg hsd_ne.symm] }
  unfold flowCong
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ePair _ _ fun VA => ?_
  have hprodA : ∏ a : A, μ (VA a) = μ (VA sA) * μ (VA dA) := by
    have hunivA : (Finset.univ : Finset A) = {sA, dA} := by
      ext ⟨a, ha⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Or.inl rfl
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp ha'))
    rw [hunivA, Finset.prod_pair hsd_ne]
  rw [hprodA]; rfl

open Classical in
/-- **Concurrent-Flow Congestion Lower Bound (Korhonen–Lokshtanov via Symmetric LLL)**:
if `2 ≤ h`, `2 ≤ n`, `Γ` is connected and excludes `K_h^{(1)}` as an induced minor, then every
concurrent flow `F ∈ FlowSimplex Γ` satisfies
`1 / (500 * (h : ℝ) ^ 2) < ∑ v : Fin n, (deg Γ v : ℝ) * (flowCong μ F v) ^ 2`. -/
private theorem concurrentFlow_congestion_lower_bound {n h : ℕ} (hh : 2 ≤ h) (hn : 2 ≤ n)
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    (hfree : IsKSubdivInducedMinorFree h Γ) (μ : ProbMeasure n)
    {F : FlowType Γ} (hF : F ∈ FlowSimplex Γ) :
    1 / (500 * (h : ℝ) ^ 2) < ∑ v : Fin n, (deg Γ v : ℝ) * (flowCong μ F v) ^ 2 := by
  classical
  by_contra hle
  push Not at hle
  set ν : Fin n → ℝ := flowCong μ F
  set S : ℝ := ∑ v : Fin n, (deg Γ v : ℝ) * (ν v) ^ 2
  set p : ℝ := 2 * S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hp_nn : 0 ≤ p := by positivity
  -- Every vertex in a connected graph with `2 ≤ n` has degree at least `1`.
  have hdeg_ge1 : ∀ v : Fin n, (1 : ℝ) ≤ (deg Γ v : ℝ) := by
    intro v
    have hex : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [hv] at this⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    obtain ⟨w, hwv⟩ := hex
    obtain ⟨q⟩ := hconn v w
    cases q with
    | nil => exact absurd rfl hwv
    | @cons _ u _ hvu _ =>
      have hpos : 0 < deg Γ v := Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩⟩
      exact_mod_cast hpos
  -- Bad event for each vertex-disjoint host edge pair `idx = (e₁, e₂)`.
  let Bad : HostBadPair h → Set (HostSample h n Γ) := fun idx =>
    { ω | ∃ u ∈ (ω.2 idx.1.1).1.support, ∃ w ∈ (ω.2 idx.1.2).1.support, u = w ∨ Γ.Adj u w }
  -- (1) Upper bound `Pr[Bad idx] ≤ 2 * S = p`.
  have hprob : ∀ idx : HostBadPair h,
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), hostProb μ F ω) ≤ p := by
    intro idx
    let e₁ := idx.1.1
    let e₂ := idx.1.2
    have hdisj : Disjoint (hostEndpts e₁) (hostEndpts e₂) := idx.2
    have hpt : ∀ ω : HostSample h n Γ,
        (if ω ∈ Bad idx then (1 : ℝ) else 0) ≤
          ∑ u : Fin n, ∑ w : Fin n,
            (if u = w ∨ Γ.Adj u w then
              (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
            else 0) := by
      intro ω
      by_cases hB : ω ∈ Bad idx
      · rw [if_pos hB]
        obtain ⟨u₀, hu₀, w₀, hw₀, hadj⟩ := hB
        have h1 : (1 : ℝ) ≤ ∑ w : Fin n,
            (if u₀ = w ∨ Γ.Adj u₀ w then
              (if u₀ ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
            else 0) := by
          have hsingle := Finset.single_le_sum
            (f := fun w => if u₀ = w ∨ Γ.Adj u₀ w then
              (if u₀ ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0) else 0)
            (fun w _ => by split_ifs <;> positivity) (Finset.mem_univ w₀)
          have hlhs : (1 : ℝ) = if u₀ = w₀ ∨ Γ.Adj u₀ w₀ then
              (if u₀ ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                (if w₀ ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0) else 0 := by
            rw [if_pos hadj, if_pos hu₀, if_pos hw₀, mul_one]
          exact hlhs.le.trans hsingle
        exact h1.trans (Finset.single_le_sum
          (f := fun u => ∑ w : Fin n, if u = w ∨ Γ.Adj u w then
            (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
              (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0) else 0)
          (fun u _ => Finset.sum_nonneg fun w _ => by split_ifs <;> positivity)
          (Finset.mem_univ u₀))
      · rw [if_neg hB]
        exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by
          split_ifs <;> positivity
    have hsum_le : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), hostProb μ F ω) ≤
        ∑ u : Fin n, ∑ w : Fin n, if u = w ∨ Γ.Adj u w then ν u * ν w else 0 := by
      have hL : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), hostProb μ F ω) =
          ∑ ω : HostSample h n Γ, hostProb μ F ω * (if ω ∈ Bad idx then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      rw [hL]
      calc
        ∑ ω : HostSample h n Γ, hostProb μ F ω * (if ω ∈ Bad idx then (1 : ℝ) else 0)
            ≤ ∑ ω : HostSample h n Γ, hostProb μ F ω *
                ∑ u : Fin n, ∑ w : Fin n,
                  (if u = w ∨ Γ.Adj u w then
                    (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                      (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
                  else 0) :=
              Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hpt ω) (hostProb_nonneg μ hF ω)
        _ = ∑ u : Fin n, ∑ w : Fin n,
              ∑ ω : HostSample h n Γ, hostProb μ F ω *
                (if u = w ∨ Γ.Adj u w then
                  (if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0) *
                    (if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
                else 0) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u : Fin n, ∑ w : Fin n, if u = w ∨ Γ.Adj u w then ν u * ν w else 0 := by
              apply Finset.sum_congr rfl; intro u _
              apply Finset.sum_congr rfl; intro w _
              by_cases hadj : u = w ∨ Γ.Adj u w
              · rw [if_pos hadj]
                simp only [if_pos hadj]
                have hfac := hostProb_expect_mul_of_disjoint μ hF (hostEndpts e₁) {e₁} {e₂}
                  (fun e he => by
                    have : e = e₁ := Finset.mem_singleton.mp he; subst this
                    exact ⟨Finset.mem_insert_self _ _,
                      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
                  (fun e he => by
                    have : e = e₂ := Finset.mem_singleton.mp he; subst this
                    exact ⟨Finset.disjoint_right.mp hdisj (Finset.mem_insert_self _ _),
                      Finset.disjoint_right.mp hdisj
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
                  (fun ω => if u ∈ (ω.2 e₁).1.support then (1 : ℝ) else 0)
                  (fun ω => if w ∈ (ω.2 e₂).1.support then (1 : ℝ) else 0)
                  (fun ω ω' h => by rw [h e₁ (Finset.mem_singleton_self e₁)])
                  (fun ω ω' h => by rw [h e₂ (Finset.mem_singleton_self e₂)])
                rw [hfac, hostProb_hit_single_edge μ hF e₁ u, hostProb_hit_single_edge μ hF e₂ w]
              · simp [hadj]
    have ham : ∑ u : Fin n, ∑ w : Fin n, (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤ 2 * S := by
      have hsplit : ∀ u w : Fin n,
          (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤
            (if u = w then (ν u) ^ 2 else 0) +
              (if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) := by
        intro u w
        by_cases heq : u = w
        · subst heq
          simp [pow_two]
        · by_cases hadj : Γ.Adj u w
          · simp only [heq, hadj, or_true, ↓reduceIte, zero_add]
            nlinarith [sq_nonneg (ν u - ν w)]
          · simp [heq, hadj]
      have h1 : ∑ u : Fin n, ∑ w : Fin n, (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤
          (∑ u : Fin n, (ν u) ^ 2) +
            ∑ u : Fin n, ∑ w : Fin n, if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0 := by
        have hle1 : ∑ u : Fin n, ∑ w : Fin n, (if u = w ∨ Γ.Adj u w then ν u * ν w else 0) ≤
            ∑ u : Fin n, ∑ w : Fin n,
              ((if u = w then (ν u) ^ 2 else 0) +
                if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => hsplit u w
        simp_rw [Finset.sum_add_distrib] at hle1
        have hdiag : ∑ u : Fin n, ∑ w : Fin n, (if u = w then (ν u) ^ 2 else 0) =
            ∑ u : Fin n, (ν u) ^ 2 := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_eq_single u]
          · simp
          · intro w _ hwu; simp [Ne.symm hwu]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      have h2 : ∑ u : Fin n, ∑ w : Fin n,
          (if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) = S := by
        have hterm : ∀ u w : Fin n,
            (if Γ.Adj u w then ((ν u) ^ 2 + (ν w) ^ 2) / 2 else 0) =
              (1 / 2 : ℝ) * (if Γ.Adj u w then (ν u) ^ 2 else 0) +
              (1 / 2 : ℝ) * (if Γ.Adj u w then (ν w) ^ 2 else 0) := by
          intro u w; split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsym : ∑ u : Fin n, ∑ w : Fin n, (if Γ.Adj u w then (ν w) ^ 2 else 0) =
            ∑ u : Fin n, ∑ w : Fin n, (if Γ.Adj u w then (ν u) ^ 2 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
            by_cases h : Γ.Adj w u
            · simp [h, h.symm]
            · have h' : ¬ Γ.Adj u w := fun h1 => h h1.symm
              simp [h, h']
        rw [hsym]
        have hdeg_eq : ∑ u : Fin n, ∑ w : Fin n, (if Γ.Adj u w then (ν u) ^ 2 else 0) = S := by
          dsimp only [S]
          apply Finset.sum_congr rfl; intro u _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl
        rw [hdeg_eq]; ring
      have h3 : ∑ u : Fin n, (ν u) ^ 2 ≤ S := by
        dsimp only [S]
        exact Finset.sum_le_sum fun u _ => by nlinarith [hdeg_ge1 u, sq_nonneg (ν u)]
      linarith
    exact hsum_le.trans ham
  -- (2) Mutual independence for `hostDep`.
  have hind : ∀ (idx : HostBadPair h) (Sset : Finset (HostBadPair h)),
      idx ∉ Sset → Disjoint (hostDep idx) Sset →
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx ∧ ∀ j ∈ Sset, ω ∉ Bad j), hostProb μ F ω) =
        (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), hostProb μ F ω) *
          (∑ ω ∈ Finset.univ.filter (fun ω => ∀ j ∈ Sset, ω ∉ Bad j), hostProb μ F ω) := by
    intro idx Sset _ hdisj_dep
    let A : Finset (HostV h) := hostEndpts idx.1.1 ∪ hostEndpts idx.1.2
    let E₁ : Finset (HostE h) := {idx.1.1, idx.1.2}
    let E₂ : Finset (HostE h) := Sset.biUnion (fun j => {j.1.1, j.1.2})
    have hE₁ : ∀ e ∈ E₁, hostSrc e ∈ A ∧ hostDst e ∈ A := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
          Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      · have : e = idx.1.2 := Finset.mem_singleton.mp he'; subst this
        exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
          Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hE₂ : ∀ e ∈ E₂, hostSrc e ∉ A ∧ hostDst e ∉ A := by
      intro e he
      obtain ⟨j, hjS, hej⟩ := Finset.mem_biUnion.mp he
      have hj_not : j ∉ hostDep idx := Finset.disjoint_right.mp hdisj_dep hjS
      have hdisj_A : Disjoint A (hostEndpts j.1.1 ∪ hostEndpts j.1.2) := by
        by_contra hnd
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩)
      rcases Finset.mem_insert.mp hej with rfl | hej'
      · exact ⟨Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
          Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
      · have : e = j.1.2 := Finset.mem_singleton.mp hej'; subst this
        exact ⟨Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
          Finset.disjoint_right.mp hdisj_A
            (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    have hfac := hostProb_expect_mul_of_disjoint μ hF A E₁ E₂ hE₁ hE₂
      (fun ω => if ω ∈ Bad idx then (1 : ℝ) else 0)
      (fun ω => if ∀ j ∈ Sset, ω ∉ Bad j then (1 : ℝ) else 0)
      (fun ω ω' h => by
        have h1 := h idx.1.1 (Finset.mem_insert_self _ _)
        have h2 := h idx.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [Bad, Set.mem_setOf_eq, h1, h2])
      (fun ω ω' h => by
        have hiff : (∀ j ∈ Sset, ω ∉ Bad j) ↔ (∀ j ∈ Sset, ω' ∉ Bad j) := by
          apply forall_congr'; intro j
          apply imp_congr_right; intro hj
          have h1 := h j.1.1 (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩)
          have h2 := h j.1.2 (Finset.mem_biUnion.mpr
            ⟨j, hj, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
          simp only [Bad, Set.mem_setOf_eq, h1, h2]
        simp only [hiff])
    have hL : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx ∧ ∀ j ∈ Sset, ω ∉ Bad j),
          hostProb μ F ω) =
        ∑ ω : HostSample h n Γ, hostProb μ F ω *
          ((if ω ∈ Bad idx then (1 : ℝ) else 0) *
            (if ∀ j ∈ Sset, ω ∉ Bad j then (1 : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by
        by_cases h1 : ω ∈ Bad idx
        · by_cases h2 : ∀ j ∈ Sset, ω ∉ Bad j
          · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
          · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]; ring
        · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    have hR1 : (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ Bad idx), hostProb μ F ω) =
        ∑ ω : HostSample h n Γ, hostProb μ F ω * (if ω ∈ Bad idx then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    have hR2 : (∑ ω ∈ Finset.univ.filter (fun ω => ∀ j ∈ Sset, ω ∉ Bad j), hostProb μ F ω) =
        ∑ ω : HostSample h n Γ, hostProb μ F ω *
          (if ∀ j ∈ Sset, ω ∉ Bad j then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hL, hR1, hR2, hfac]
  -- (3) Check LLL condition `4 * p * (60 * h^2 + 1) ≤ 1` and extract the induced minor!
  have hlll : 4 * p * (((60 * h ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
    have hh2 : (4 : ℝ) ≤ (h : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      nlinarith
    have hcast : ((60 * h ^ 2 : ℕ) : ℝ) + 1 ≤ 61 * (h : ℝ) ^ 2 := by
      push_cast; linarith
    have h1 : 4 * p * (((60 * h ^ 2 : ℕ) : ℝ) + 1) ≤ 4 * (2 * S) * (61 * (h : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    have h2 : 4 * (2 * S) * (61 * (h : ℝ) ^ 2) = 488 * (h : ℝ) ^ 2 * S := by ring
    have h3 : 488 * (h : ℝ) ^ 2 * S ≤ 488 * (h : ℝ) ^ 2 * (1 / (500 * (h : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h4 : 488 * (h : ℝ) ^ 2 * (1 / (500 * (h : ℝ) ^ 2)) = 488 / 500 := by
      have hne : (h : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  obtain ⟨ω, _, hgood_all⟩ := symmetric_lovasz_local_lemma_exists (hostProb μ F)
    (hostProb_nonneg μ hF) (hostProb_sum_eq_one μ hF) Bad hostDep hp_nn
    (fun idx => by convert hprob idx) (card_hostDep_le h)
    (fun idx Sset h1 h2 => by convert hind idx Sset h1 h2) hlll
  apply hfree
  refine model_from_good_routing hh ω.1 ω.2 fun e₁ e₂ hdisj u hu v hv => ?_
  have hnot := hgood_all ⟨(e₁, e₂), hdisj⟩
  simp only [Bad, Set.mem_setOf_eq, not_exists, not_and, not_or] at hnot
  exact hnot u hu v hv

/-! ### 3d. Compact Convex Minimization & Dual Vertex-Length Spread Lower Bound -/

/-- **Korhonen–Lokshtanov Dual Vertex-Length Spread Lower Bound (Self-Contained, Zero Axioms)**:
if `2 ≤ h`, `2 ≤ n`, `Γ` is connected and excludes `K_h^{(1)}` as an induced minor,
`μ : ProbMeasure n` satisfies `∀ v, μ v ≤ 1 / 2`, and positive vertex costs `c : Fin n → ℝ`
satisfy `(deg Γ v : ℝ) * c v ≤ C` (`0 < C`), then there exist nonnegative vertex lengths `ℓ`
with `∑ v, c v * (ℓ v)² ≤ 1` and `1 / (200 * (h : ℝ) * Real.sqrt C) ≤ avgVertexDist Γ μ ℓ`. -/
theorem kSubdivInducedMinorFree_exists_dualLengths_spread {n h : ℕ} (hh : 2 ≤ h) (hn : 2 ≤ n)
    {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    (hfree : IsKSubdivInducedMinorFree h Γ)
    (μ : ProbMeasure n) (hμ : ∀ v : Fin n, μ v ≤ 1 / 2)
    {c : Fin n → ℝ} (hc : ∀ v : Fin n, 0 < c v)
    {C : ℝ} (hC : 0 < C) (hdegC : ∀ v : Fin n, (deg Γ v : ℝ) * c v ≤ C) :
    ∃ ℓ : Fin n → ℝ,
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∑ v : Fin n, c v * (ℓ v) ^ 2 ≤ 1) ∧
      1 / (200 * (h : ℝ) * Real.sqrt C) ≤ avgVertexDist Γ μ ℓ := by
  classical
  -- Step 1: `FlowSimplex Γ` is nonempty, compact, and convex in `FlowType Γ`.
  have hS_ne : (FlowSimplex Γ).Nonempty := by
    let pick : ∀ s t : Fin n, Γ.Path s t := fun s t => (Classical.choice (hconn s t)).toPath
    refine ⟨fun s t p => if p = pick s t then 1 else 0,
      fun s t p => by dsimp only; split_ifs <;> norm_num, fun s t => ?_⟩
    rw [Finset.sum_eq_single (pick s t)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_comp : IsCompact (FlowSimplex Γ) := by
    let box : Set (FlowType Γ) :=
      Set.univ.pi fun s => Set.univ.pi fun t => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : FlowSimplex Γ ⊆ box := by
      intro F hF s _ t _ p _
      refine ⟨hF.1 s t p, ?_⟩
      have hle := Finset.single_le_sum (f := fun q : Γ.Path s t => F s t q)
        (fun q _ => hF.1 s t q) (Finset.mem_univ p)
      linarith [hF.2 s t]
    have hcl : IsClosed (FlowSimplex Γ) := by
      have heq : FlowSimplex Γ =
          (⋂ s : Fin n, ⋂ t : Fin n, ⋂ p : Γ.Path s t, { F : FlowType Γ | 0 ≤ F s t p }) ∩
          (⋂ s : Fin n, ⋂ t : Fin n, { F : FlowType Γ | ∑ p : Γ.Path s t, F s t p = 1 }) := by
        ext F; simp [FlowSimplex]
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun p =>
          isClosed_le continuous_const
            ((continuous_apply p).comp ((continuous_apply t).comp (continuous_apply s)))
      · exact isClosed_iInter fun s => isClosed_iInter fun t =>
          isClosed_eq (continuous_finsetSum Finset.univ fun p _ =>
            (continuous_apply p).comp ((continuous_apply t).comp (continuous_apply s)))
            continuous_const
    exact hbox.of_isClosed_subset hcl hsub
  -- Step 2: Minimize the quadratic `Φ F := ∑ v, (flowCong μ F v)² / c v` on `FlowSimplex Γ`.
  let Φ : FlowType Γ → ℝ := fun F => ∑ v : Fin n, (flowCong μ F v) ^ 2 / c v
  have hcoord_cont : ∀ (s t : Fin n) (p : Γ.Path s t), Continuous (fun F : FlowType Γ => F s t p) :=
    fun s t p => (continuous_apply p).comp ((continuous_apply t).comp (continuous_apply s))
  have hcong_cont : ∀ v : Fin n, Continuous (fun F : FlowType Γ => flowCong μ F v) := fun v => by
    unfold flowCong
    exact continuous_finsetSum Finset.univ fun s _ =>
      continuous_finsetSum Finset.univ fun t _ =>
        continuous_const.mul (continuous_finsetSum Finset.univ fun p _ =>
          (hcoord_cont s t p).mul continuous_const)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun v _ => ((hcong_cont v).pow 2).div_const (c v)
  obtain ⟨Fstar, hFstar_mem, hFstar_min⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
  set νstar : Fin n → ℝ := flowCong μ Fstar
  set Φstar : ℝ := Φ Fstar
  -- Step 3: Strict positive lower bound `1 / (500 * h^2 * C) < Φstar`.
  have hΦstar_gt : 1 / (500 * (h : ℝ) ^ 2 * C) < Φstar := by
    have hkl := concurrentFlow_congestion_lower_bound hh hn hconn hfree μ hFstar_mem
    have hCΦ : ∑ v : Fin n, (deg Γ v : ℝ) * (νstar v) ^ 2 ≤ C * Φstar := by
      dsimp only [Φstar, Φ]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro v _
      have h1 : (deg Γ v : ℝ) ≤ C / c v := (le_div_iff₀ (hc v)).mpr (hdegC v)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (νstar v))
      linarith [show C / c v * (νstar v) ^ 2 = C * ((νstar v) ^ 2 / c v) by ring]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 500 * (h : ℝ) ^ 2 * C)]
    have hkl' : 1 < (500 * (h : ℝ) ^ 2) * ∑ v : Fin n, (deg Γ v : ℝ) * (νstar v) ^ 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 500 * (h : ℝ) ^ 2)).mp hkl
      linarith
    have hmul := mul_le_mul_of_nonneg_left hCΦ (by positivity : (0 : ℝ) ≤ 500 * (h : ℝ) ^ 2)
    linarith [show 500 * (h : ℝ) ^ 2 * (C * Φstar) = Φstar * (500 * (h : ℝ) ^ 2 * C) by ring]
  have hΦstar_pos : 0 < Φstar := lt_trans (by positivity) hΦstar_gt
  have hsΦ_pos : 0 < Real.sqrt Φstar := Real.sqrt_pos.mpr hΦstar_pos
  -- Step 4: Define `ℓ v := (νstar v / c v) / √Φstar` and verify unit budget & optimality!
  let ℓ : Fin n → ℝ := fun v => (νstar v / c v) / Real.sqrt Φstar
  have hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v := fun v =>
    div_nonneg (div_nonneg (flowCong_nonneg μ hFstar_mem v) (le_of_lt (hc v))) (le_of_lt hsΦ_pos)
  have hℓ_budget : ∑ v : Fin n, c v * (ℓ v) ^ 2 ≤ 1 := by
    have heq : ∑ v : Fin n, c v * (ℓ v) ^ 2 = (∑ v : Fin n, (νstar v) ^ 2 / c v) / Φstar := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      dsimp only [ℓ]
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hΦstar_pos)]
      field_simp [ne_of_gt (hc v), ne_of_gt hΦstar_pos]
    have hnum : (∑ v : Fin n, (νstar v) ^ 2 / c v) = Φstar := rfl
    rw [heq, hnum, div_self (ne_of_gt hΦstar_pos)]
  -- First-order optimality on the convex set `FlowSimplex Γ`:
  -- `∀ F ∈ FlowSimplex Γ, Real.sqrt Φstar ≤ ∑ v, ℓ v * flowCong μ F v`.
  have hopt : ∀ F ∈ FlowSimplex Γ, Real.sqrt Φstar ≤ ∑ v : Fin n, ℓ v * flowCong μ F v := by
    intro F hF
    set ν : Fin n → ℝ := flowCong μ F
    have hlin : ∑ v : Fin n, (νstar v / c v) * (ν v - νstar v) ≥ 0 := by
      by_contra hneg
      push Not at hneg
      set B := ∑ v : Fin n, (νstar v / c v) * (ν v - νstar v)
      set Q := ∑ v : Fin n, (ν v - νstar v) ^ 2 / c v
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun v _ => div_nonneg (sq_nonneg _) (le_of_lt (hc v))
      let θ : ℝ := min 1 (-B / (Q + 1))
      have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have hθ_le1 : θ ≤ 1 := min_le_left _ _
      have hθ_leB : θ ≤ -B / (Q + 1) := min_le_right _ _
      let Fθ : FlowType Γ := fun s t p => (1 - θ) * Fstar s t p + θ * F s t p
      have hFθ_mem : Fθ ∈ FlowSimplex Γ := by
        refine ⟨fun s t p => add_nonneg (mul_nonneg (by linarith) (hFstar_mem.1 s t p))
          (mul_nonneg (le_of_lt hθ_pos) (hF.1 s t p)), fun s t => ?_⟩
        dsimp only [Fθ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hFstar_mem.2 s t, hF.2 s t]
        ring
      have hcong_θ : ∀ v : Fin n, flowCong μ Fθ v = νstar v + θ * (ν v - νstar v) := by
        intro v
        have h1 : flowCong μ Fθ v = (1 - θ) * νstar v + θ * ν v := by
          dsimp only [νstar, ν]
          unfold flowCong
          dsimp only [Fθ]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro t _
          have hinner : ∑ p : Γ.Path s t,
                ((1 - θ) * Fstar s t p + θ * F s t p) * (if v ∈ p.1.support then (1 : ℝ) else 0) =
              (1 - θ) * (∑ p : Γ.Path s t, Fstar s t p * (if v ∈ p.1.support then (1 : ℝ) else 0)) +
              θ * (∑ p : Γ.Path s t, F s t p * (if v ∈ p.1.support then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
          rw [hinner]; ring
        linarith
      have hmin_le : Φstar ≤ Φ Fθ := hFstar_min hFθ_mem
      have hΦ_exp : Φ Fθ = Φstar + 2 * θ * B + θ ^ 2 * Q := by
        dsimp only [Φ, Φstar, B, Q]
        have hterm : ∀ v : Fin n,
            (flowCong μ Fθ v) ^ 2 / c v =
              (νstar v) ^ 2 / c v + 2 * θ * ((νstar v / c v) * (ν v - νstar v)) +
                θ ^ 2 * ((ν v - νstar v) ^ 2 / c v) := by
          intro v; rw [hcong_θ v]; field_simp [ne_of_gt (hc v)]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      rw [hΦ_exp] at hmin_le
      have hθQ : θ * Q ≤ -B := by
        have h1 : θ * (Q + 1) ≤ -B := (le_div_iff₀ (by linarith)).mp hθ_leB
        nlinarith only [h1, hθ_pos]
      have hneg_quad : 2 * θ * B + θ ^ 2 * Q < 0 := by
        have h1 : θ * (2 * B + θ * Q) ≤ θ * B :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hθ_pos)
        have h2 : θ * B < 0 := mul_neg_of_pos_of_neg hθ_pos hneg
        nlinarith only [h1, h2]
      linarith
    have hge_Φ : Φstar ≤ ∑ v : Fin n, (νstar v / c v) * ν v := by
      have hsub : ∑ v : Fin n, (νstar v / c v) * (ν v - νstar v) =
          (∑ v : Fin n, (νstar v / c v) * ν v) - Φstar := by
        dsimp only [Φstar, Φ]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by field_simp [ne_of_gt (hc v)]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hge_Φ (le_of_lt hsΦ_pos)
    have hL : Φstar / Real.sqrt Φstar = Real.sqrt Φstar := by
      rw [div_eq_iff (ne_of_gt hsΦ_pos), Real.mul_self_sqrt (le_of_lt hΦstar_pos)]
    have hR : (∑ v : Fin n, (νstar v / c v) * ν v) / Real.sqrt Φstar = ∑ v : Fin n, ℓ v * ν v := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by dsimp only [ℓ]; ring
    linarith
  -- Step 5: Test `hopt` on the deterministic shortest-path flow `Fshort`!
  let pShort : ∀ s t : Fin n, Γ.Path s t :=
    fun s t => Classical.choose (exists_shortest_path hconn hℓ_nn s t)
  have hpShort : ∀ s t : Fin n, vertexPathLen ℓ (pShort s t).1 = vertexDist Γ ℓ s t :=
    fun s t => Classical.choose_spec (exists_shortest_path hconn hℓ_nn s t)
  let Fshort : FlowType Γ := fun s t p => if p = pShort s t then 1 else 0
  have hFshort_mem : Fshort ∈ FlowSimplex Γ := by
    refine ⟨fun s t p => by dsimp [Fshort]; split_ifs <;> norm_num, fun s t => ?_⟩
    dsimp only [Fshort]
    rw [Finset.sum_eq_single (pShort s t)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hshort_eval : ∑ v : Fin n, ℓ v * flowCong μ Fshort v =
      avgVertexDist Γ μ ℓ + ∑ v : Fin n, μ v * ℓ v := by
    have h1 : ∀ v : Fin n, flowCong μ Fshort v =
        ∑ s : Fin n, ∑ t : Fin n, μ s * μ t *
          (if v ∈ (pShort s t).1.support then (1 : ℝ) else 0) := by
      intro v; unfold flowCong Fshort
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      congr 1
      rw [Finset.sum_eq_single (pShort s t)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc
      ∑ v : Fin n, ℓ v * flowCong μ Fshort v
          = ∑ v : Fin n, ∑ s : Fin n, ∑ t : Fin n,
              μ s * μ t * (if v ∈ (pShort s t).1.support then ℓ v else 0) := by
            apply Finset.sum_congr rfl; intro v _
            rw [h1 v, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t _
            split_ifs <;> ring
      _ = ∑ s : Fin n, ∑ t : Fin n, μ s * μ t *
            ∑ v : Fin n, (if v ∈ (pShort s t).1.support then ℓ v else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            rw [Finset.mul_sum]
      _ = ∑ s : Fin n, ∑ t : Fin n, μ s * μ t *
            (vertexDist Γ ℓ s t + (ℓ s + ℓ t) / 2) := by
            apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro t _
            congr 1
            have hfilt : ∑ v : Fin n, (if v ∈ (pShort s t).1.support then ℓ v else 0) =
                ∑ v ∈ (pShort s t).1.support.toFinset, ℓ v := by
              rw [← Finset.sum_filter]
              congr 1; ext v; simp
            rw [hfilt, sum_support_toFinset_eq_vertexPathLen ℓ (pShort s t).1 (pShort s t).2,
              hpShort s t]
      _ = avgVertexDist Γ μ ℓ + ∑ v : Fin n, μ v * ℓ v := by
            unfold avgVertexDist
            have hsplit : ∀ s t : Fin n,
                μ s * μ t * (vertexDist Γ ℓ s t + (ℓ s + ℓ t) / 2) =
                  μ s * μ t * vertexDist Γ ℓ s t +
                    ((1 / 2 : ℝ) * ((μ s * ℓ s) * μ t) + (1 / 2 : ℝ) * (μ s * (μ t * ℓ t))) :=
              fun _ _ => by ring
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              μ.sum_eq_one]
            ring
  have h3avg : Real.sqrt Φstar ≤ 3 * avgVertexDist Γ μ ℓ := by
    have h1 := hopt Fshort hFshort_mem
    have h2 := sum_mu_ell_le_two_avgVertexDist hconn μ hμ hℓ_nn
    linarith
  have hsΦ_ge : 1 / (23 * (h : ℝ) * Real.sqrt C) ≤ Real.sqrt Φstar := by
    have hden_pos : 0 < 23 * (h : ℝ) * Real.sqrt C := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      positivity
    rw [Real.le_sqrt (by positivity) (le_of_lt hΦstar_pos), div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hC)]
    have h529 : 500 * (h : ℝ) ^ 2 * C ≤ (23 : ℝ) ^ 2 * (h : ℝ) ^ 2 * C := by
      have : 0 ≤ (h : ℝ) ^ 2 * C := by positivity
      nlinarith only [this]
    have hinv : 1 / ((23 : ℝ) ^ 2 * (h : ℝ) ^ 2 * C) ≤ 1 / (500 * (h : ℝ) ^ 2 * C) :=
      one_div_le_one_div_of_le (by positivity) h529
    have hone : (1 : ℝ) ^ 2 = 1 := one_pow 2
    rw [hone]
    exact hinv.trans (le_of_lt hΦstar_gt)
  refine ⟨ℓ, hℓ_nn, hℓ_budget, ?_⟩
  have h69 : 1 / (200 * (h : ℝ) * Real.sqrt C) ≤ 1 / (69 * (h : ℝ) * Real.sqrt C) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.sqrt_pos.mpr hC])
  have h69_eq : (1 / (23 * (h : ℝ) * Real.sqrt C)) / 3 = 1 / (69 * (h : ℝ) * Real.sqrt C) := by
    ring
  linarith

end ConcurrentFlow

/-! ## Section 4: Unconditional Separators, `γ_{5/3}`, and Cut-or-Cluster Rounding Bridge -/

section UnconditionalSep

/-- Positive scaling of vertex lengths scales `vertexPathLen` linearly. -/
private theorem vertexPathLen_mul {n : ℕ} {Γ : SimpleGraph (Fin n)} (α : ℝ) (ℓ : Fin n → ℝ) :
    ∀ {u v : Fin n} (p : Γ.Walk u v),
      vertexPathLen (fun w => α * ℓ w) p = α * vertexPathLen ℓ p
  | _, _, .nil => by simp [vertexPathLen]
  | _, _, .cons _ p => by
    simp only [vertexPathLen]
    rw [vertexPathLen_mul α ℓ p]
    ring

/-- Positive scaling of vertex lengths scales `vertexDist` linearly. -/
private theorem vertexDist_mul {n : ℕ} (Γ : SimpleGraph (Fin n)) {α : ℝ} (hα : 0 < α)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (u v : Fin n) :
    vertexDist Γ (fun w => α * ℓ w) u v = α * vertexDist Γ ℓ u v := by
  by_cases hr : Γ.Reachable u v
  · obtain ⟨p₀⟩ := hr
    have hne : { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p }.Nonempty :=
      ⟨vertexPathLen ℓ p₀, p₀, rfl⟩
    have hne' : { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen (fun w => α * ℓ w) p }.Nonempty :=
      ⟨vertexPathLen (fun w => α * ℓ w) p₀, p₀, rfl⟩
    apply le_antisymm
    · rw [← div_le_iff₀' hα]
      apply le_csInf hne
      rintro r ⟨p, rfl⟩
      rw [div_le_iff₀' hα]
      have h1 := vertexDist_le_walkLen Γ (fun w => mul_nonneg (le_of_lt hα) (hℓ w)) p
      rwa [vertexPathLen_mul] at h1
    · apply le_csInf hne'
      rintro r ⟨p, rfl⟩
      rw [vertexPathLen_mul]
      exact mul_le_mul_of_nonneg_left (vertexDist_le_walkLen Γ hℓ p) (le_of_lt hα)
  · have hemp1 : { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p } = ∅ := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩; exact hr ⟨p⟩
    have hemp2 : { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen (fun w => α * ℓ w) p } = ∅ := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩; exact hr ⟨p⟩
    unfold vertexDist
    rw [hemp1, hemp2, Real.sInf_empty, mul_zero]

/-- Positive scaling of vertex lengths scales `avgVertexDist` linearly. -/
private theorem avgVertexDist_mul {n : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {α : ℝ} (hα : 0 < α) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    avgVertexDist Γ μ (fun w => α * ℓ w) = α * avgVertexDist Γ μ ℓ := by
  unfold avgVertexDist
  simp_rw [vertexDist_mul Γ hα hℓ, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  ring

/-- Single-source shortest-path distance on a connected graph is edge-Lipschitz. -/
private theorem vertexDist_from_isEdgeVertexLip {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (v₀ : Fin n) :
    IsEdgeVertexLip Γ ℓ (fun u => vertexDist Γ ℓ v₀ u) := by
  intro u v huv
  have h1 : vertexDist Γ ℓ v₀ u ≤ vertexDist Γ ℓ v₀ v + (ℓ u + ℓ v) / 2 := by
    have ht := vertexDist_triangle Γ hℓ (hconn v₀ v) huv.symm.reachable
    have ha := vertexDist_le_adj Γ hℓ huv.symm
    linarith
  have h2 : vertexDist Γ ℓ v₀ v ≤ vertexDist Γ ℓ v₀ u + (ℓ u + ℓ v) / 2 := by
    have ht := vertexDist_triangle Γ hℓ (hconn v₀ u) huv.reachable
    have ha := vertexDist_le_adj Γ hℓ huv
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite telescoping sum of adjacent differences along `x : Fin M → ℝ`. -/
private theorem finTelescopeSubrange {M : ℕ} (x : Fin M → ℝ)
    {p q : ℕ} (hpq : p ≤ q) (hq : q < M) :
    ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => p ≤ i.val ∧ i.val < q),
      (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) =
      x ⟨q, hq⟩ - x ⟨p, by omega⟩ := by
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; simp
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with heq | hlt
    · subst heq
      have hemp : (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => q + 1 ≤ i.val ∧ i.val < q + 1) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty, sub_self]
    · have hpq' : p ≤ q := by omega
      have hq' : q < M := by omega
      let iq : Fin (M - 1) := ⟨q, by omega⟩
      have hsplit : (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => p ≤ i.val ∧ i.val < q + 1) =
          insert iq ((Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => p ≤ i.val ∧ i.val < q)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, iq]; omega
      have hnot : iq ∉ (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => p ≤ i.val ∧ i.val < q) := by simp [iq]
      rw [hsplit, Finset.sum_insert hnot, ih hpq' hq']
      dsimp only [iq]; ring

/-- Finite telescoping sum over a sub-interval `[lo, hi]` whose endpoints lie in the
range of a strictly increasing grid `x : Fin M ↪o ℝ`. -/
private theorem finTelescopeInterval {M : ℕ} (x : Fin M ↪o ℝ) {lo hi : ℝ}
    (hlo : ∃ p : Fin M, x p = lo) (hhi : ∃ q : Fin M, x q = hi) (hle : lo ≤ hi) :
    ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
      (fun i => lo ≤ x ⟨i.val, by omega⟩ ∧ x ⟨i.val + 1, by omega⟩ ≤ hi),
      (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) = hi - lo := by
  obtain ⟨p, rfl⟩ := hlo
  obtain ⟨q, rfl⟩ := hhi
  have hpq : p.val ≤ q.val := x.le_iff_le.mp hle
  have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
      (fun i => x p ≤ x ⟨i.val, by omega⟩ ∧ x ⟨i.val + 1, by omega⟩ ≤ x q) =
      (Finset.univ : Finset (Fin (M - 1))).filter (fun i => p.val ≤ i.val ∧ i.val < q.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x.le_iff_le, Fin.le_def]; omega
  rw [hfilt]
  exact finTelescopeSubrange x hpq q.isLt

/-- Extract a strictly increasing enumeration `x : Fin M ↪o ℝ` of a finite breakpoint set
`P` containing `a < b` and contained in `[a, b]`. -/
private theorem sortedGridIcc (P : Finset ℝ) {a b : ℝ}
    (haP : a ∈ P) (hbP : b ∈ P) (hab : a < b)
    (hsub : ∀ t ∈ P, a ≤ t ∧ t ≤ b) :
    ∃ (M : ℕ) (hM : 2 ≤ M) (x : Fin M ↪o ℝ),
      x ⟨0, by omega⟩ = a ∧
      x ⟨M - 1, by omega⟩ = b ∧
      (∀ t ∈ P, ∃ j : Fin M, x j = t) ∧
      (∀ j : Fin M, x j ∈ P) ∧
      (∀ (i : Fin (M - 1)) (t : ℝ), t ∈ P → x ⟨i.val, by omega⟩ < t →
        x ⟨i.val + 1, by omega⟩ ≤ t) := by
  let M := P.card
  have hM : 2 ≤ M := by
    have hpair : ({a, b} : Finset ℝ) ⊆ P := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hpair
    rw [Finset.card_pair (ne_of_lt hab)] at hcard
    exact hcard
  let e : Fin M ≃o (P : Set ℝ) := P.orderIsoOfFin rfl
  let x : Fin M ↪o ℝ := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hx_mem : ∀ j : Fin M, x j ∈ P := fun j => (e j).2
  have hmem : ∀ t ∈ P, ∃ j : Fin M, x j = t := fun t ht =>
    ⟨e.symm ⟨t, ht⟩, by simp [x]⟩
  have hx0 : x ⟨0, by omega⟩ = a := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := hmem a haP
      rw [← hj]
      exact x.monotone (show (⟨0, by omega⟩ : Fin M) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le j.val))
    · exact (hsub _ (hx_mem ⟨0, by omega⟩)).1
  have hxlast : x ⟨M - 1, by omega⟩ = b := by
    apply le_antisymm
    · exact (hsub _ (hx_mem ⟨M - 1, by omega⟩)).2
    · obtain ⟨j, hj⟩ := hmem b hbP
      rw [← hj]
      exact x.monotone (show j.val ≤ M - 1 by omega)
  have hstep : ∀ (i : Fin (M - 1)) (t : ℝ), t ∈ P →
      x ⟨i.val, by omega⟩ < t → x ⟨i.val + 1, by omega⟩ ≤ t := by
    intro i t ht hlt
    obtain ⟨j, rfl⟩ := hmem t ht
    have hij : i.val < j.val := x.lt_iff_lt.mp hlt
    exact x.monotone (show i.val + 1 ≤ j.val by omega)
  exact ⟨M, hM, x, hx0, hxlast, hmem, hx_mem, hstep⟩

open Classical in
/-- **Weighted Charging Threshold Sweep**:
on a connected graph `Γ` with probability measure `μ`, vertex lengths `ℓ ≥ 0` with
`1 ≤ avgVertexDist Γ μ ℓ`, and source `i₀`, sweeping `h_d(u) := vertexDist Γ ℓ i₀ u` over
`(1 / 8, M)` finds a threshold `θ > 1 / 8` where the dropped side `threshB ∪ threshS` has
positive `μ`-measure and the separator size is charged linearly to the dropped mass:
`|threshS| ≤ (8 / 3) * (∑ u, ℓ u) * μ(threshB ∪ threshS)`. -/
private theorem weighted_sweep_charge_exists {k : ℕ} {Γ : SimpleGraph (Fin k)}
    (hconn : Γ.Connected) (μ : ProbMeasure k) {ℓ : Fin k → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    (havg : 1 ≤ avgVertexDist Γ μ ℓ) (i₀ : Fin k) :
    let h_d : Fin k → ℝ := fun i => vertexDist Γ ℓ i₀ i
    ∃ θ : ℝ, 1 / 8 < θ ∧
      0 < μ.measure (threshB h_d ℓ θ ∪ threshS h_d ℓ θ) ∧
      ((threshS h_d ℓ θ).card : ℝ) ≤
        (8 / 3 : ℝ) * (∑ i : Fin k, ℓ i) *
          μ.measure (threshB h_d ℓ θ ∪ threshS h_d ℓ θ) := by
  classical
  intro h_d
  have hhd_nn : ∀ i : Fin k, 0 ≤ h_d i := fun i => vertexDist_nonneg Γ hℓ i₀ i
  -- Step 1: Triangle inequality gives `1 / 2 ≤ ∑ i, μ i * h_d i`.
  have hmean : (1 / 2 : ℝ) ≤ ∑ i : Fin k, μ i * h_d i := by
    have htri : avgVertexDist Γ μ ℓ ≤
        ∑ u : Fin k, ∑ v : Fin k, μ u * μ v * (h_d u + h_d v) := by
      unfold avgVertexDist
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
      have h1 := vertexDist_triangle Γ hℓ (hconn u i₀) (hconn i₀ v)
      rw [vertexDist_symm Γ ℓ u i₀] at h1
      exact h1
    have hsum : ∑ u : Fin k, ∑ v : Fin k, μ u * μ v * (h_d u + h_d v) =
        2 * ∑ u : Fin k, μ u * h_d u := by
      have hsp : ∀ u v : Fin k,
          μ u * μ v * (h_d u + h_d v) =
            (μ u * h_d u) * μ v + μ u * (μ v * h_d v) := fun _ _ => by ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, μ.sum_eq_one]
      ring
    linarith
  -- Step 2: `3 / 8 ≤ ∑ i, μ i * max 0 (h_d i + ℓ i / 2 - 1 / 8)`.
  have htail_ge : (3 / 8 : ℝ) ≤
      ∑ i : Fin k, μ i * max 0 (h_d i + ℓ i / 2 - 1 / 8) := by
    have h1 : (∑ i : Fin k, μ i * h_d i) - 1 / 8 =
        ∑ i : Fin k, μ i * (h_d i - 1 / 8) := by
      have hsp : ∀ i : Fin k, μ i * (h_d i - 1 / 8) = μ i * h_d i - (1 / 8 : ℝ) * μ i :=
        fun _ => by ring
      simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_eq_one, mul_one]
    have h2 : ∑ i : Fin k, μ i * (h_d i - 1 / 8) ≤
        ∑ i : Fin k, μ i * max 0 (h_d i + ℓ i / 2 - 1 / 8) := by
      apply Finset.sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (μ.pos i))
      exact le_trans (by linarith [hℓ i]) (le_max_right 0 _)
    linarith
  -- Step 3: Finite breakpoint grid on `[1 / 8, M]`.
  let M : ℝ := 1 + ∑ i : Fin k, (h_d i + ℓ i / 2)
  have hM_gt : ∀ i : Fin k, h_d i + ℓ i / 2 < M := by
    intro i
    have hle : h_d i + ℓ i / 2 ≤ ∑ j : Fin k, (h_d j + ℓ j / 2) :=
      Finset.single_le_sum (f := fun j => h_d j + ℓ j / 2)
        (fun j _ => by linarith [hhd_nn j, hℓ j]) (Finset.mem_univ i)
    dsimp only [M]; linarith
  have h18_lt_M : (1 / 8 : ℝ) < M := by
    have hsum_nn : 0 ≤ ∑ j : Fin k, (h_d j + ℓ j / 2) :=
      Finset.sum_nonneg (fun j _ => by linarith [hhd_nn j, hℓ j])
    dsimp only [M]; linarith
  let rawP : Finset ℝ :=
    ({(1 / 8 : ℝ), M} : Finset ℝ) ∪
      Finset.univ.image (fun i => h_d i - ℓ i / 2) ∪
      Finset.univ.image (fun i => h_d i + ℓ i / 2)
  let P : Finset ℝ := rawP.filter (fun t => 1 / 8 ≤ t ∧ t ≤ M)
  have h18P : (1 / 8 : ℝ) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_rfl, le_of_lt h18_lt_M⟩
  have hMP : M ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_of_lt h18_lt_M, le_rfl⟩
  have hsubP : ∀ t ∈ P, 1 / 8 ≤ t ∧ t ≤ M := fun t ht => (Finset.mem_filter.mp ht).2
  obtain ⟨N, hN, x, hx0, hxlast, hmem, hx_mem, hstep⟩ :=
    sortedGridIcc P h18P hMP h18_lt_M hsubP
  let L_end : Fin (N - 1) → ℝ := fun j => x ⟨j.val, by omega⟩
  let R_end : Fin (N - 1) → ℝ := fun j => x ⟨j.val + 1, by omega⟩
  let mid : Fin (N - 1) → ℝ := fun j => (L_end j + R_end j) / 2
  have hlen_pos : ∀ j : Fin (N - 1), 0 < R_end j - L_end j := fun j => by
    have hlt : L_end j < R_end j := x.lt_iff_lt.mpr (by change j.val < j.val + 1; omega)
    linarith
  have hmid_gt : ∀ j : Fin (N - 1), 1 / 8 < mid j := fun j => by
    have h1 := (hsubP _ (hx_mem ⟨j.val, by omega⟩)).1
    have h2 := hlen_pos j
    dsimp only [mid]; linarith
  -- Numerator bound: `∑ j, (R_end j - L_end j) * |threshS(mid j)| ≤ ∑ i, ℓ i`.
  have hcontain : ∀ (i : Fin k) (j : Fin (N - 1)), i ∈ threshS h_d ℓ (mid j) →
      h_d i - ℓ i / 2 ≤ L_end j ∧ R_end j ≤ h_d i + ℓ i / 2 := by
    intro i j hiS
    have habs := abs_le.mp (Finset.mem_filter.mp hiS).2
    have hLj := hsubP _ (hx_mem ⟨j.val, by omega⟩)
    have hRj := hsubP _ (hx_mem ⟨j.val + 1, by omega⟩)
    constructor
    · by_contra hgt; push Not at hgt
      have hmem_lo : h_d i - ℓ i / 2 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
         by linarith, by linarith [hM_gt i, hℓ i]⟩
      have hge := hstep j (h_d i - ℓ i / 2) hmem_lo hgt
      dsimp only [mid] at habs; linarith
    · by_contra hlt; push Not at hlt
      have hmem_hi : h_d i + ℓ i / 2 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
         by dsimp only [mid] at habs; linarith, le_of_lt (hM_gt i)⟩
      have hge := hstep j (h_d i + ℓ i / 2) hmem_hi (by dsimp only [mid] at habs; linarith)
      linarith
  have hper_i : ∀ i : Fin k,
      (∑ j : Fin (N - 1), if i ∈ threshS h_d ℓ (mid j) then R_end j - L_end j else 0) ≤ ℓ i := by
    intro i
    by_cases hex : ∃ j : Fin (N - 1), i ∈ threshS h_d ℓ (mid j)
    · obtain ⟨j₀, hj₀⟩ := hex
      have hc₀ := hcontain i j₀ hj₀
      have hL₀ := hsubP _ (hx_mem ⟨j₀.val, by omega⟩)
      have hR₀ := hsubP _ (hx_mem ⟨j₀.val + 1, by omega⟩)
      let loV : ℝ := max (1 / 8) (h_d i - ℓ i / 2)
      let hiV : ℝ := min M (h_d i + ℓ i / 2)
      have hloV_P : loV ∈ P := by
        dsimp only [loV]
        rcases le_total (1 / 8 : ℝ) (h_d i - ℓ i / 2) with h1 | h1
        · rw [max_eq_right h1]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
             h1, by linarith [hM_gt i, hℓ i]⟩
        · rw [max_eq_left h1]; exact h18P
      have hhiV_P : hiV ∈ P := by
        dsimp only [hiV]
        rw [min_eq_right (le_of_lt (hM_gt i))]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
           by linarith, le_of_lt (hM_gt i)⟩
      have hlo_le_hi : loV ≤ hiV := by
        dsimp only [loV, hiV]
        exact max_le (le_min (le_of_lt h18_lt_M) (by linarith [hℓ i]))
          (le_min (by linarith [hM_gt i, hℓ i]) (by linarith [hℓ i]))
      have hsub_sum :
          (∑ j : Fin (N - 1), if i ∈ threshS h_d ℓ (mid j) then R_end j - L_end j else 0) ≤
          ∑ j ∈ (Finset.univ : Finset (Fin (N - 1))).filter
            (fun j => loV ≤ L_end j ∧ R_end j ≤ hiV), (R_end j - L_end j) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => le_of_lt (hlen_pos j))
        intro j hj
        have hiS := (Finset.mem_filter.mp hj).2
        have hc := hcontain i j hiS
        have hLj := hsubP _ (hx_mem ⟨j.val, by omega⟩)
        have hRj := hsubP _ (hx_mem ⟨j.val + 1, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, max_le hLj.1 hc.1, le_min hRj.2 hc.2⟩
      have htel := finTelescopeInterval x (hmem loV hloV_P) (hmem hiV hhiV_P) hlo_le_hi
      have hdiff_le : hiV - loV ≤ ℓ i := by
        dsimp only [loV, hiV]
        have h1 : min M (h_d i + ℓ i / 2) ≤ h_d i + ℓ i / 2 := min_le_right _ _
        have h2 : h_d i - ℓ i / 2 ≤ max (1 / 8) (h_d i - ℓ i / 2) := le_max_right _ _
        linarith
      linarith
    · push Not at hex
      have hzero : (∑ j : Fin (N - 1),
          if i ∈ threshS h_d ℓ (mid j) then R_end j - L_end j else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [if_neg (hex j)])
      rw [hzero]; exact hℓ i
  have hnum_le : ∑ j : Fin (N - 1), (R_end j - L_end j) * ((threshS h_d ℓ (mid j)).card : ℝ) ≤
      ∑ i : Fin k, ℓ i := by
    have heq : ∑ j : Fin (N - 1), (R_end j - L_end j) * ((threshS h_d ℓ (mid j)).card : ℝ) =
        ∑ i : Fin k, ∑ j : Fin (N - 1),
          if i ∈ threshS h_d ℓ (mid j) then R_end j - L_end j else 0 := by
      have hrow : ∀ j : Fin (N - 1),
          (R_end j - L_end j) * ((threshS h_d ℓ (mid j)).card : ℝ) =
            ∑ i : Fin k, if i ∈ threshS h_d ℓ (mid j) then R_end j - L_end j else 0 := by
        intro j
        have hf : Finset.univ.filter (fun i => i ∈ threshS h_d ℓ (mid j)) =
            threshS h_d ℓ (mid j) := by ext i; simp
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [hrow]
      exact Finset.sum_comm
    rw [heq]
    exact Finset.sum_le_sum (fun i _ => hper_i i)
  -- Denominator bound: `3 / 8 ≤ ∑ j, (R_end j - L_end j) * μ(threshB ∪ threshS)`.
  have hmem_BS : ∀ (i : Fin k) (θ : ℝ),
      i ∈ threshB h_d ℓ θ ∪ threshS h_d ℓ θ ↔ θ ≤ h_d i + ℓ i / 2 := by
    intro i θ
    simp only [Finset.mem_union, threshB, threshS, Finset.mem_filter, Finset.mem_univ,
      true_and, abs_le]
    constructor
    · rintro (h | ⟨_, h⟩) <;> linarith [hℓ i]
    · intro h
      by_cases hgt : θ + ℓ i / 2 < h_d i
      · exact Or.inl hgt
      · exact Or.inr ⟨by linarith [hℓ i], by linarith⟩
  have hden_per_i : ∀ i : Fin k,
      max 0 (h_d i + ℓ i / 2 - 1 / 8) ≤
        ∑ j : Fin (N - 1),
          if i ∈ threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)
          then R_end j - L_end j else 0 := by
    intro i
    by_cases hge : (1 / 8 : ℝ) ≤ h_d i + ℓ i / 2
    · rw [max_eq_right (by linarith)]
      have hhiP : h_d i + ℓ i / 2 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
         hge, le_of_lt (hM_gt i)⟩
      have htel := finTelescopeInterval x (hmem (1 / 8) h18P) (hmem _ hhiP) hge
      rw [← htel, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => le_of_lt (hlen_pos j))
      intro j hj
      obtain ⟨_, hRj⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hmem_BS i (mid j)).mpr ?_⟩
      have hlt : mid j < R_end j := by dsimp only [mid]; linarith [hlen_pos j]
      linarith
    · rw [max_eq_left (by linarith)]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> linarith [hlen_pos j])
  have hden_ge : (3 / 8 : ℝ) ≤
      ∑ j : Fin (N - 1),
        (R_end j - L_end j) * μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) := by
    have heq :
        ∑ j : Fin (N - 1),
          (R_end j - L_end j) * μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) =
        ∑ i : Fin k, μ i * ∑ j : Fin (N - 1),
          if i ∈ threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)
          then R_end j - L_end j else 0 := by
      have hrow : ∀ j : Fin (N - 1),
          (R_end j - L_end j) * μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) =
            ∑ i : Fin k, μ i *
              (if i ∈ threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)
               then R_end j - L_end j else 0) := by
        intro j
        unfold ProbMeasure.measure
        rw [Finset.mul_sum]
        have h1 :
            ∑ i ∈ threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j), (R_end j - L_end j) * μ i =
            ∑ i : Fin k, if i ∈ threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)
              then (R_end j - L_end j) * μ i else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp
        rw [h1]
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> ring
      simp_rw [hrow]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum]
    rw [heq]
    exact htail_ge.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hden_per_i i) (le_of_lt (μ.pos i)))
  -- Restrict to intervals `J` with positive dropped mass `μ(threshB ∪ threshS) > 0`.
  let J : Finset (Fin (N - 1)) :=
    Finset.univ.filter (fun j => 0 < μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)))
  have hzero_off : ∀ j : Fin (N - 1), j ∉ J →
      μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) = 0 ∧
      ((threshS h_d ℓ (mid j)).card : ℝ) = 0 := by
    intro j hj
    have hle0 : μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) ≤ 0 := by
      have : ¬ 0 < μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) := fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      linarith
    have hnn : 0 ≤ μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) :=
      Finset.sum_nonneg (fun i _ => le_of_lt (μ.pos i))
    have heq0 : μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) = 0 :=
      le_antisymm hle0 hnn
    have hemp : threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j) = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) :=
        lt_of_lt_of_le (μ.pos i) (Finset.single_le_sum (fun u _ => le_of_lt (μ.pos u)) hi)
      linarith
    have hSemp : threshS h_d ℓ (mid j) = ∅ :=
      Finset.subset_empty.mp (Finset.subset_union_right.trans (by rw [hemp]))
    exact ⟨heq0, by simp [hSemp]⟩
  have hden_J : (3 / 8 : ℝ) ≤
      ∑ j ∈ J, (R_end j - L_end j) *
        μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) := by
    have hsub : ∑ j ∈ J, (R_end j - L_end j) *
          μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) =
        ∑ j : Fin (N - 1), (R_end j - L_end j) *
          μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) := by
      apply Finset.sum_subset (Finset.subset_univ J)
      intro j _ hj
      rw [(hzero_off j hj).1, mul_zero]
    rw [hsub]; exact hden_ge
  have hnum_J : ∑ j ∈ J, (R_end j - L_end j) * ((threshS h_d ℓ (mid j)).card : ℝ) ≤
      ∑ i : Fin k, ℓ i := by
    have hsub : ∑ j ∈ J, (R_end j - L_end j) * ((threshS h_d ℓ (mid j)).card : ℝ) =
        ∑ j : Fin (N - 1), (R_end j - L_end j) * ((threshS h_d ℓ (mid j)).card : ℝ) := by
      apply Finset.sum_subset (Finset.subset_univ J)
      intro j _ hj
      rw [(hzero_off j hj).2, mul_zero]
    rw [hsub]; exact hnum_le
  have hJ_ne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hden_J
    norm_num at hden_J
  -- Pigeonhole on nonempty `J`.
  have hex : ∃ j ∈ J,
      ((threshS h_d ℓ (mid j)).card : ℝ) ≤
        (8 / 3 : ℝ) * (∑ i : Fin k, ℓ i) *
          μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) := by
    by_contra hall
    push Not at hall
    have hL_nn : 0 ≤ ∑ i : Fin k, ℓ i := Finset.sum_nonneg (fun i _ => hℓ i)
    have hstrict := Finset.sum_lt_sum_of_nonempty hJ_ne (fun j hj =>
      mul_lt_mul_of_pos_left (hall j hj) (hlen_pos j))
    have hrhs_eq :
        ∑ j ∈ J, (R_end j - L_end j) *
          ((8 / 3 : ℝ) * (∑ i : Fin k, ℓ i) *
            μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j))) =
        (8 / 3 : ℝ) * (∑ i : Fin k, ℓ i) *
          ∑ j ∈ J, (R_end j - L_end j) *
            μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) := by
      rw [show (8 / 3 : ℝ) * (∑ i : Fin k, ℓ i) *
          ∑ j ∈ J, (R_end j - L_end j) *
            μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) =
          ∑ j ∈ J, ((8 / 3 : ℝ) * (∑ i : Fin k, ℓ i)) *
            ((R_end j - L_end j) *
              μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)))
        from Finset.mul_sum J _ _]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hrhs_eq] at hstrict
    have hlo : ∑ i : Fin k, ℓ i ≤
        (8 / 3 : ℝ) * (∑ i : Fin k, ℓ i) *
          ∑ j ∈ J, (R_end j - L_end j) *
            μ.measure (threshB h_d ℓ (mid j) ∪ threshS h_d ℓ (mid j)) := by
      have := mul_le_mul_of_nonneg_left hden_J (by positivity : (0 : ℝ) ≤ (8 / 3) * ∑ i, ℓ i)
      linarith
    linarith
  obtain ⟨j, hjJ, hj_le⟩ := hex
  exact ⟨mid j, hmid_gt j, (Finset.mem_filter.mp hjJ).2, hj_le⟩

open Classical in
/-- Auxiliary component-vertex finset inside `U \ Z`. -/
private noncomputable def subCompVerts {n : ℕ} (Γ : SimpleGraph (Fin n)) (U Z : Finset (Fin n))
    (c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent) : Finset (Fin n) :=
  Finset.univ.filter (fun v =>
    ∃ hv : v ∈ U \ Z, (Γ.induce {x : Fin n | x ∈ U \ Z}).connectedComponentMk ⟨v, hv⟩ = c)

/-- Lift a walk in `Γ.induce S` to `Γ.induce T` when all vertices of the walk lie in `T`. -/
private theorem induce_walk_lift {n : ℕ} {Γ : SimpleGraph (Fin n)} {S T : Set (Fin n)} :
    ∀ {a b : S} (p : (Γ.induce S).Walk a b),
      (∀ u ∈ p.support, u.1 ∈ T) →
      ∀ (ha : a.1 ∈ T) (hb : b.1 ∈ T),
        (Γ.induce T).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | _, _, .nil, _, _, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons (u := x) (v := y) hadj q, hsup, hx, hz =>
    have hy : y.1 ∈ T :=
      hsup y (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support q))
    have hstep : (Γ.induce T).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hadj
    hstep.reachable.trans (induce_walk_lift q (fun u hu => hsup u (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem x hu)) hy hz)

/-- Disjointness is preserved under image by an injective function. -/
private theorem disjoint_image_of_inj {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro b hbs hbt
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hbs
  obtain ⟨a₂, ha₂, hfeq⟩ := Finset.mem_image.mp hbt
  exact Finset.disjoint_left.mp h ha₁ (hf hfeq ▸ ha₂)

open Classical in
/-- If `U \ Z = (A \ ZA) ∪ B` with `Disjoint (A \ ZA) B` and no `Γ`-edge between `A \ ZA` and
`B`, then every component of `Γ.induce (U \ Z)` has `μ`-measure bounded by the maximum of the
components of `Γ.induce (A \ ZA)` and `μ.measure B`. -/
private theorem subCompVerts_union_bound {n : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {U Z A ZA B : Finset (Fin n)} {θ : ℝ}
    (hUZ : U \ Z = (A \ ZA) ∪ B)
    (hdisj : Disjoint (A \ ZA) B)
    (hnoEdge : ∀ u ∈ A \ ZA, ∀ v ∈ B, ¬ Γ.Adj u v)
    (hA_comp : ∀ c : (Γ.induce {v : Fin n | v ∈ A \ ZA}).ConnectedComponent,
      μ.measure (subCompVerts Γ A ZA c) ≤ θ)
    (hB_le : μ.measure B ≤ θ)
    (c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent) :
    μ.measure (subCompVerts Γ U Z c) ≤ θ := by
  classical
  obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
  have hmem : ∀ v : Fin n, v ∈ U \ Z → v ∈ A \ ZA ∨ v ∈ B := fun v hv =>
    Finset.mem_union.mp (hUZ ▸ hv)
  have hstay : ∀ {a b : {x : Fin n // x ∈ U \ Z}},
      (Γ.induce {x : Fin n | x ∈ U \ Z}).Walk a b → (a.1 ∈ A \ ZA ↔ b.1 ∈ A \ ZA) := by
    intro a b q
    induction q with
    | nil => exact Iff.rfl
    | @cons x y _ hadj _ ihq =>
      have hstep : x.1 ∈ A \ ZA ↔ y.1 ∈ A \ ZA := by
        constructor
        · intro hxA
          rcases hmem y.1 y.2 with hyA | hyB
          · exact hyA
          · exact absurd hadj (hnoEdge x.1 hxA y.1 hyB)
        · intro hyA
          rcases hmem x.1 x.2 with hxA | hxB
          · exact hxA
          · exact absurd hadj.symm (hnoEdge y.1 hyA x.1 hxB)
      exact hstep.trans ihq
  rcases hmem w hw with hwA | hwB
  · let cA := (Γ.induce {x : Fin n | x ∈ A \ ZA}).connectedComponentMk ⟨w, hwA⟩
    have hsub : subCompVerts Γ U Z c ⊆ subCompVerts Γ A ZA cA := by
      intro v hv
      obtain ⟨hvUZ, hcv⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
      have hvA : v ∈ A \ ZA := (hstay q).mp hwA
      have hsup : ∀ u ∈ q.support, u.1 ∈ A \ ZA := fun u hu =>
        (hstay (q.takeUntil u hu)).mp hwA
      have hreachA := induce_walk_lift q hsup hwA hvA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvA,
        (SimpleGraph.ConnectedComponent.sound hreachA).symm⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => le_of_lt (μ.pos v))).trans (hA_comp cA)
  · have hsub : subCompVerts Γ U Z c ⊆ B := by
      intro v hv
      obtain ⟨hvUZ, hcv⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
      have hv_notA : v ∉ A \ ZA := fun hvA =>
        Finset.disjoint_left.mp hdisj ((hstay q).mpr hvA) hwB
      rcases hmem v hvUZ with hvA | hvB
      · exact absurd hvA hv_notA
      · exact hvB
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => le_of_lt (μ.pos v))).trans hB_le

open Classical in
/-- Helper for the disconnected case of `kSubdivInducedMinorFree_sep_ind`. -/
private theorem sep_ind_disconnected {n : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {L₀ : ℝ} (hL₀_nn : 0 ≤ L₀) (hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 1))
    {m : ℕ} {U : Finset (Fin n)} (hU : U.card ≤ m + 1)
    (hnotConn : ¬ (Γ.induce {v : Fin n | v ∈ U}).Connected)
    (ih : ∀ C : Finset (Fin n), C.card ≤ m →
      ∃ Z : Finset (Fin n), Z ⊆ C ∧
        (Z.card : ℝ) ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ + 4 * L₀ * μ.measure C ∧
        ∀ c : (Γ.induce {v : Fin n | v ∈ C \ Z}).ConnectedComponent,
          μ.measure (subCompVerts Γ C Z c) ≤ 2 / 3) :
    ∃ Z : Finset (Fin n), Z ⊆ U ∧
      (Z.card : ℝ) ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ + 4 * L₀ * μ.measure U ∧
      ∀ c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent,
        μ.measure (subCompVerts Γ U Z c) ≤ 2 / 3 := by
  classical
  have hΨ_nn : 0 ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ + 4 * L₀ * μ.measure U := by
    have hμU : 0 ≤ μ.measure U := Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
    positivity
  by_cases hbig : ∃ c : (Γ.induce {v : Fin n | v ∈ U}).ConnectedComponent,
      (2 / 3 : ℝ) < μ.measure (Finset.univ.filter (fun v =>
        ∃ hv : v ∈ U, (Γ.induce {x : Fin n | x ∈ U}).connectedComponentMk ⟨v, hv⟩ = c))
  · obtain ⟨c₀, hc₀_big⟩ := hbig
    let C : Finset (Fin n) := Finset.univ.filter (fun v =>
      ∃ hv : v ∈ U, (Γ.induce {x : Fin n | x ∈ U}).connectedComponentMk ⟨v, hv⟩ = c₀)
    have hC_sub : C ⊆ U := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hC_strict : C.card < U.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hC_sub]
      by_contra hall
      push Not at hall
      apply hnotConn
      haveI : Nonempty ↑{v : Fin n | v ∈ U} := by
        obtain ⟨w, _⟩ := c₀.exists_rep; exact ⟨w⟩
      exact SimpleGraph.Connected.mk fun a b => by
        obtain ⟨_, hca⟩ := (Finset.mem_filter.mp (hall a.1 a.2)).2
        obtain ⟨_, hcb⟩ := (Finset.mem_filter.mp (hall b.1 b.2)).2
        exact SimpleGraph.ConnectedComponent.exact (hca.trans hcb.symm)
    obtain ⟨ZC, hZC_sub, hZC_card, hZC_comp⟩ := ih C (by omega)
    have hnoEdge_C : ∀ u ∈ C \ ZC, ∀ v ∈ U \ C, ¬ Γ.Adj u v := by
      intro u huC v hvUC huv
      obtain ⟨huU, hcu⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huC).1).2
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hvUC).1
      have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hvUC).2
      have hadj : (Γ.induce {x : Fin n | x ∈ U}).Adj ⟨u, huU⟩ ⟨v, hvU⟩ := huv
      have hcv : (Γ.induce {x : Fin n | x ∈ U}).connectedComponentMk ⟨v, hvU⟩ = c₀ :=
        (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hcu
      exact hv_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU, hcv⟩)
    have hUC_small : μ.measure (U \ C) ≤ 2 / 3 := by
      have hadd : μ.measure (U \ C) + μ.measure C = μ.measure U := by
        unfold ProbMeasure.measure; exact Finset.sum_sdiff hC_sub
      have hU_le1 : μ.measure U ≤ 1 := μ.measure_le_one U
      linarith
    have hUZ : U \ ZC = (C \ ZC) ∪ (U \ C) := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hvU, hvZ⟩
        by_cases hvC : v ∈ C
        · exact Or.inl ⟨hvC, hvZ⟩
        · exact Or.inr ⟨hvU, hvC⟩
      · rintro (⟨hvC, hvZ⟩ | ⟨hvU, hvC⟩)
        · exact ⟨hC_sub hvC, hvZ⟩
        · exact ⟨hvU, fun hvZ => hvC (hZC_sub hvZ)⟩
    have hdisj : Disjoint (C \ ZC) (U \ C) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
    refine ⟨ZC, hZC_sub.trans hC_sub, ?_, fun c =>
      subCompVerts_union_bound Γ μ hUZ hdisj hnoEdge_C hZC_comp hUC_small c⟩
    have hμC_le : μ.measure C ≤ μ.measure U :=
      Finset.sum_le_sum_of_subset_of_nonneg hC_sub (fun v _ _ => le_of_lt (μ.pos v))
    nlinarith
  · push Not at hbig
    refine ⟨∅, Finset.empty_subset U, by simpa using hΨ_nn, fun c => ?_⟩
    obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    let cU := (Γ.induce {x : Fin n | x ∈ U}).connectedComponentMk ⟨w, hwU⟩
    have hsub : subCompVerts Γ U ∅ c ⊆ Finset.univ.filter (fun v =>
        ∃ hv : v ∈ U, (Γ.induce {x : Fin n | x ∈ U}).connectedComponentMk ⟨v, hv⟩ = cU) := by
      intro v hv
      obtain ⟨hvU0, hcv⟩ := (Finset.mem_filter.mp hv).2
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hvU0).1
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
      have hreachU := induce_walk_lift q (fun u _ => (Finset.mem_sdiff.mp u.2).1) hwU hvU
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU,
        (SimpleGraph.ConnectedComponent.sound hreachU).symm⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => le_of_lt (μ.pos v))).trans (hbig cU)

open Classical in
/-- Helper for the no-heavy-ball case of `kSubdivInducedMinorFree_sep_ind`:
lifts `ballGrowing_vertexWeighted_sep` from `(Γ.comap ι, μU)` back to `U ⊆ Fin n`. -/
private theorem sep_ind_ball_growing {n k : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {U : Finset (Fin n)} (eU : Fin k ≃ U) {ι : Fin k ↪ Fin n}
    (hι_def : ∀ i : Fin k, ι i = (eU i).1)
    (μU : ProbMeasure k)
    (hμU_meas : ∀ S : Finset (Fin k), μ.measure (S.image ι) = μ.measure U * μU.measure S)
    {L₀ : ℝ} (hL₀_nn : 0 ≤ L₀) (hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 1))
    {ℓ : Fin k → ℝ} (hℓ_nn : ∀ i, 0 ≤ ℓ i) (hsum_ℓ_le : ∑ i : Fin k, ℓ i ≤ L₀)
    (hnoHeavy : ∀ i : Fin k, μU.measure (vertexBall (Γ.comap ι) ℓ i (1 / 8)) < 1 / 2) :
    ∃ Z : Finset (Fin n), Z ⊆ U ∧
      (Z.card : ℝ) ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ + 4 * L₀ * μ.measure U ∧
      ∀ c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent,
        μ.measure (subCompVerts Γ U Z c) ≤ 2 / 3 := by
  classical
  obtain ⟨Z₀, hZ₀_card, hZ₀_comp⟩ :=
    ballGrowing_vertexWeighted_sep (Γ.comap ι) μU hℓ_nn hnoHeavy
  let Z : Finset (Fin n) := Z₀.image ι
  have hZ_sub : Z ⊆ U := Finset.image_subset_iff.mpr (fun i _ => hι_def i ▸ (eU i).2)
  refine ⟨Z, hZ_sub, ?_, fun c => ?_⟩
  · have hZcard : (Z.card : ℝ) = (Z₀.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injective Z₀ ι.injective
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
      have hcard_eq : k = U.card := by
        simpa [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr eU
      have hle : U.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ U)
      exact_mod_cast hcard_eq.symm ▸ hle.trans_eq (Finset.card_fin n)
    have hlog_le : Real.log ((k : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) + 1 := by
      have hk_posR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith [Real.log_le_log hk_posR (by linarith : (k : ℝ) + 1 ≤ (n : ℝ) + 1)]
    have h1 : (Z.card : ℝ) ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ := by
      rw [hZcard]
      calc (Z₀.card : ℝ)
          ≤ 16 * Real.log ((k : ℝ) + 1) * ∑ i : Fin k, ℓ i := hZ₀_card
        _ ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hsum_ℓ_le
              (Finset.sum_nonneg fun i _ => hℓ_nn i) (by positivity)
    have hμU_nn : 0 ≤ μ.measure U := Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
    have h2 : 0 ≤ 4 * L₀ * μ.measure U := by positivity
    linarith
  · obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    let iw : Fin k := eU.symm ⟨w, hwU⟩
    have hiw_eq : ι iw = w := by rw [hι_def]; simp [iw]
    have hiw_notZ₀ : iw ∉ Z₀ := fun h =>
      (Finset.mem_sdiff.mp hw).2 (hiw_eq ▸ Finset.mem_image_of_mem ι h)
    let c₀ := ((Γ.comap ι).induce {i : Fin k | i ∉ Z₀}).connectedComponentMk ⟨iw, hiw_notZ₀⟩
    have hsub : subCompVerts Γ U Z c ⊆ (compVerts (Γ.comap ι) Z₀ c₀).image ι := by
      intro v hv
      obtain ⟨hvUZ, hcv⟩ := (Finset.mem_filter.mp hv).2
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hvUZ).1
      let iv : Fin k := eU.symm ⟨v, hvU⟩
      have hiv_eq : ι iv = v := by rw [hι_def]; simp [iv]
      have hiv_notZ₀ : iv ∉ Z₀ := fun h =>
        (Finset.mem_sdiff.mp hvUZ).2 (hiv_eq ▸ Finset.mem_image_of_mem ι h)
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
      let f : (Γ.induce {x : Fin n | x ∈ U \ Z}) →g
          ((Γ.comap ι).induce {i : Fin k | i ∉ Z₀}) :=
        { toFun := fun x =>
            ⟨eU.symm ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, fun hmem =>
              (Finset.mem_sdiff.mp x.2).2 (by
                have hxeq : ι (eU.symm ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) = x.1 := by
                  rw [hι_def]; simp
                rw [← hxeq]; exact Finset.mem_image_of_mem ι hmem)⟩
          map_rel' := fun {x y} hxy => by
            change Γ.Adj (ι (eU.symm ⟨x.1, _⟩)) (ι (eU.symm ⟨y.1, _⟩))
            rw [hι_def, hι_def]; simpa using hxy }
      have hreach₀ : ((Γ.comap ι).induce {i : Fin k | i ∉ Z₀}).Reachable
          ⟨iw, hiw_notZ₀⟩ ⟨iv, hiv_notZ₀⟩ := ⟨(q.map f).copy rfl rfl⟩
      refine Finset.mem_image.mpr ⟨iv, ?_, hiv_eq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ iv, hiv_notZ₀,
        (SimpleGraph.ConnectedComponent.sound hreach₀).symm⟩
    have h1 : μ.measure (subCompVerts Γ U Z c) ≤
        μ.measure ((compVerts (Γ.comap ι) Z₀ c₀).image ι) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v))
    rw [hμU_meas] at h1
    have h2 := hZ₀_comp c₀
    have hU_le1 : μ.measure U ≤ 1 := μ.measure_le_one U
    have hU_nn : 0 ≤ μ.measure U := Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
    nlinarith

open Classical in
/-- Helper for the heavy-ball case of `kSubdivInducedMinorFree_sep_ind`:
runs `weighted_sweep_charge_exists` from `i₀`, charging `|S| ≤ 4 * L₀ * μ(B ∪ S)` to the
permanently discarded side `B ∪ S` and recursing on `A` if `μ(A) > 2 / 3`. -/
private theorem sep_ind_heavy_ball {n k m : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {U : Finset (Fin n)} (hU : U.card ≤ m + 1) (hU_big : (2 / 3 : ℝ) < μ.measure U)
    {ι : Fin k ↪ Fin n} (hι_mem : ∀ i : Fin k, ι i ∈ U) (hι_img : Finset.univ.image ι = U)
    (hconn : (Γ.comap ι).Connected)
    (μU : ProbMeasure k)
    (hμU_meas : ∀ S : Finset (Fin k), μ.measure (S.image ι) = μ.measure U * μU.measure S)
    {L₀ : ℝ} (hL₀_nn : 0 ≤ L₀) (hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 1))
    {ℓ : Fin k → ℝ} (hℓ_nn : ∀ i, 0 ≤ ℓ i) (hsum_ℓ_le : ∑ i : Fin k, ℓ i ≤ L₀)
    (havg_ge1 : 1 ≤ avgVertexDist (Γ.comap ι) μU ℓ)
    {i₀ : Fin k} (hi₀_ball : (1 / 2 : ℝ) ≤ μU.measure (vertexBall (Γ.comap ι) ℓ i₀ (1 / 8)))
    (ih : ∀ A : Finset (Fin n), A.card ≤ m →
      ∃ Z : Finset (Fin n), Z ⊆ A ∧
        (Z.card : ℝ) ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ + 4 * L₀ * μ.measure A ∧
        ∀ c : (Γ.induce {v : Fin n | v ∈ A \ Z}).ConnectedComponent,
          μ.measure (subCompVerts Γ A Z c) ≤ 2 / 3) :
    ∃ Z : Finset (Fin n), Z ⊆ U ∧
      (Z.card : ℝ) ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ + 4 * L₀ * μ.measure U ∧
      ∀ c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent,
        μ.measure (subCompVerts Γ U Z c) ≤ 2 / 3 := by
  classical
  obtain ⟨θ, hθ_gt, hBS_pos, hS_charge⟩ :=
    weighted_sweep_charge_exists hconn μU hℓ_nn havg_ge1 i₀
  let h_d : Fin k → ℝ := fun i => vertexDist (Γ.comap ι) ℓ i₀ i
  have hLip_d : IsEdgeVertexLip (Γ.comap ι) ℓ h_d :=
    vertexDist_from_isEdgeVertexLip hconn hℓ_nn i₀
  obtain ⟨hAS_d, hAB_d, hSB_d, huniv_d, hnoEdge_d⟩ :=
    thresh_partition (Γ.comap ι) hℓ_nn hLip_d θ
  let A : Finset (Fin n) := (threshA h_d ℓ θ).image ι
  let S : Finset (Fin n) := (threshS h_d ℓ θ).image ι
  let B : Finset (Fin n) := (threshB h_d ℓ θ).image ι
  have hA_sub : A ⊆ U := Finset.image_subset_iff.mpr (fun i _ => hι_mem i)
  have hS_sub : S ⊆ U := Finset.image_subset_iff.mpr (fun i _ => hι_mem i)
  have hB_sub : B ⊆ U := Finset.image_subset_iff.mpr (fun i _ => hι_mem i)
  have hAS_disj : Disjoint A S := disjoint_image_of_inj ι.injective hAS_d
  have hAB_disj : Disjoint A B := disjoint_image_of_inj ι.injective hAB_d
  have hSB_disj : Disjoint S B := disjoint_image_of_inj ι.injective hSB_d
  have hU_eq : A ∪ S ∪ B = U := by
    rw [← Finset.image_union, ← Finset.image_union, huniv_d, hι_img]
  have hnoEdge_AB : ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v := by
    intro u huA v hvB huv
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp huA
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hvB
    exact hnoEdge_d i hiA j hjB huv
  -- `B` is disjoint from `B₀.image ι`, hence `μ(B) ≤ 1 / 2 ≤ 2 / 3`.
  have hB_small : μ.measure B ≤ 2 / 3 := by
    have hdisj_B₀ : Disjoint (threshB h_d ℓ θ) (vertexBall (Γ.comap ι) ℓ i₀ (1 / 8)) := by
      rw [Finset.disjoint_left]
      intro i hiB hiB₀
      have h1 : θ + ℓ i / 2 < h_d i := (Finset.mem_filter.mp hiB).2
      have h2 : h_d i ≤ 1 / 8 := (Finset.mem_filter.mp hiB₀).2.2
      linarith [hℓ_nn i]
    have hsub_compl : threshB h_d ℓ θ ⊆ (vertexBall (Γ.comap ι) ℓ i₀ (1 / 8))ᶜ :=
      Finset.subset_compl_iff_disjoint_right.mpr hdisj_B₀
    have hμU_B : μU.measure (threshB h_d ℓ θ) ≤ 1 / 2 := by
      have h1 : μU.measure (threshB h_d ℓ θ) ≤
          μU.measure (vertexBall (Γ.comap ι) ℓ i₀ (1 / 8))ᶜ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_compl (fun i _ _ => le_of_lt (μU.pos i))
      rw [μU.measure_compl] at h1
      linarith
    rw [hμU_meas (threshB h_d ℓ θ)]
    have hU_le1 : μ.measure U ≤ 1 := μ.measure_le_one U
    nlinarith
  -- Linear charging bound: `|S| ≤ 4 * L₀ * μ(B ∪ S)`.
  have hS_card_le : (S.card : ℝ) ≤ 4 * L₀ * μ.measure (B ∪ S) := by
    have hScard : S.card = (threshS h_d ℓ θ).card :=
      Finset.card_image_of_injective _ ι.injective
    have hBS_img : B ∪ S = (threshB h_d ℓ θ ∪ threshS h_d ℓ θ).image ι :=
      (Finset.image_union (f := ι) _ _).symm
    have hBS_meas : μ.measure (B ∪ S) =
        μ.measure U * μU.measure (threshB h_d ℓ θ ∪ threshS h_d ℓ θ) := by
      rw [hBS_img]; exact hμU_meas _
    have h1 : (S.card : ℝ) ≤ (8 / 3 : ℝ) * L₀ *
        μU.measure (threshB h_d ℓ θ ∪ threshS h_d ℓ θ) := by
      rw [hScard]
      exact hS_charge.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_ℓ_le (by norm_num)) (le_of_lt hBS_pos))
    have h2 : (8 / 3 : ℝ) * L₀ * μU.measure (threshB h_d ℓ θ ∪ threshS h_d ℓ θ) ≤
        4 * L₀ * μ.measure (B ∪ S) := by
      rw [hBS_meas]
      have hcoeff : (8 / 3 : ℝ) * L₀ ≤ 4 * L₀ * μ.measure U := by nlinarith
      have := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hBS_pos)
      linarith
    exact h1.trans h2
  -- Either `μ(A) ≤ 2 / 3` (done with `Z = S`) or recurse on `A`.
  by_cases hA_small : μ.measure A ≤ 2 / 3
  · have hUS_eq : U \ S = (A \ ∅) ∪ B := by
      ext v
      have hvU : v ∈ U ↔ v ∈ A ∨ v ∈ S ∨ v ∈ B := by
        rw [← hU_eq]; simp [Finset.mem_union]
      simp only [Finset.sdiff_empty, Finset.mem_sdiff, Finset.mem_union, hvU]
      constructor
      · rintro ⟨hA | hS | hB, hnS⟩
        · exact Or.inl hA
        · exact absurd hS hnS
        · exact Or.inr hB
      · rintro (hA | hB)
        · exact ⟨Or.inl hA, fun hS => Finset.disjoint_left.mp hAS_disj hA hS⟩
        · exact ⟨Or.inr (Or.inr hB), fun hS => Finset.disjoint_left.mp hSB_disj hS hB⟩
    have hA_comp : ∀ c : (Γ.induce {v : Fin n | v ∈ A \ ∅}).ConnectedComponent,
        μ.measure (subCompVerts Γ A ∅ c) ≤ 2 / 3 := fun c => by
      have hsub : subCompVerts Γ A ∅ c ⊆ A := fun v hv =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2.1).1
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => le_of_lt (μ.pos v))).trans hA_small
    refine ⟨S, hS_sub, ?_, fun c =>
      subCompVerts_union_bound Γ μ hUS_eq (by simpa using hAB_disj)
        (fun u hu v hv => hnoEdge_AB u (Finset.mem_sdiff.mp hu).1 v hv) hA_comp hB_small c⟩
    have hBS_le : μ.measure (B ∪ S) ≤ μ.measure U :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hB_sub hS_sub)
        (fun v _ _ => le_of_lt (μ.pos v))
    have h1 : 4 * L₀ * μ.measure (B ∪ S) ≤ 4 * L₀ * μ.measure U :=
      mul_le_mul_of_nonneg_left hBS_le (by positivity)
    have h2 : 0 ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ := by positivity
    linarith
  · have hBS_ne : (B ∪ S).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have himg : (threshB h_d ℓ θ ∪ threshS h_d ℓ θ).image ι = ∅ := by
        rw [Finset.image_union]; exact hemp
      have h0 : threshB h_d ℓ θ ∪ threshS h_d ℓ θ = ∅ := Finset.image_eq_empty.mp himg
      rw [h0] at hBS_pos; simp [ProbMeasure.measure] at hBS_pos
    have hA_disj_BS : Disjoint A (B ∪ S) :=
      Finset.disjoint_union_right.mpr ⟨hAB_disj, hAS_disj⟩
    have hU_part : A ∪ (B ∪ S) = U := by
      rw [← hU_eq]; ext v; simp [Finset.mem_union]; tauto
    have hA_card : A.card ≤ m := by
      have hsum_c : A.card + (B ∪ S).card = U.card := by
        rw [← Finset.card_union_of_disjoint hA_disj_BS, hU_part]
      have hBS_pos_c : 0 < (B ∪ S).card := Finset.card_pos.mpr hBS_ne
      omega
    obtain ⟨ZA, hZA_sub, hZA_card, hZA_comp⟩ := ih A hA_card
    let Z : Finset (Fin n) := S ∪ ZA
    have hS_disj_ZA : Disjoint S ZA :=
      Finset.disjoint_of_subset_right hZA_sub hAS_disj.symm
    have hμ_part : μ.measure A + μ.measure (B ∪ S) = μ.measure U := by
      unfold ProbMeasure.measure
      rw [← Finset.sum_union hA_disj_BS, hU_part]
    have hUZ_eq : U \ Z = (A \ ZA) ∪ B := by
      ext v
      have hvU : v ∈ U ↔ v ∈ A ∨ v ∈ S ∨ v ∈ B := by
        rw [← hU_eq]; simp [Finset.mem_union]
      simp only [Z, Finset.mem_sdiff, Finset.mem_union, not_or, hvU]
      constructor
      · rintro ⟨hA | hS | hB, hnS, hnZA⟩
        · exact Or.inl ⟨hA, hnZA⟩
        · exact absurd hS hnS
        · exact Or.inr hB
      · rintro (⟨hA, hnZA⟩ | hB)
        · exact ⟨Or.inl hA, fun hS => Finset.disjoint_left.mp hAS_disj hA hS, hnZA⟩
        · exact ⟨Or.inr (Or.inr hB),
            fun hS => Finset.disjoint_left.mp hSB_disj hS hB,
            fun hZA => Finset.disjoint_left.mp hAB_disj (hZA_sub hZA) hB⟩
    have hdisj : Disjoint (A \ ZA) B :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hAB_disj
    refine ⟨Z, Finset.union_subset hS_sub (hZA_sub.trans hA_sub), ?_, fun c =>
      subCompVerts_union_bound Γ μ hUZ_eq hdisj
        (fun u hu v hv => hnoEdge_AB u (Finset.mem_sdiff.mp hu).1 v hv) hZA_comp hB_small c⟩
    have hZcard : (Z.card : ℝ) = (S.card : ℝ) + (ZA.card : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint hS_disj_ZA
    have hcharge_eq : 4 * L₀ * μ.measure A + 4 * L₀ * μ.measure (B ∪ S) = 4 * L₀ * μ.measure U := by
      rw [← hμ_part]; ring
    linarith

open Classical in
/-- Strong-induction core for the unconditional `O(h (log(n+1) + 1) √(2m + n))` balanced
`(2 / 3)`-component separator on `K_h^{(1)}`-induced-minor-free graphs:
uses the charging potential
`Ψ(U) = 16 * (log(n + 1) + 1) * L₀ + 4 * L₀ * μ(U)`
so that every heavy-ball cut charges its separator cost `≤ 4 * L₀ * μ(B ∪ S)` to the
permanently discarded measure `μ(B ∪ S)`, incurring ZERO extra `log n` factor. -/
private theorem kSubdivInducedMinorFree_sep_ind {h n : ℕ} (hh : 2 ≤ h)
    (Γ : SimpleGraph (Fin n)) (hfree : IsKSubdivInducedMinorFree h Γ) (μ : ProbMeasure n) :
    let L₀ : ℝ := 200 * (h : ℝ) * Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1))
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card ≤ m →
      ∃ Z : Finset (Fin n), Z ⊆ U ∧
        (Z.card : ℝ) ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ + 4 * L₀ * μ.measure U ∧
        ∀ c : (Γ.induce {v : Fin n | v ∈ U \ Z}).ConnectedComponent,
          μ.measure (subCompVerts Γ U Z c) ≤ 2 / 3 := by
  classical
  intro L₀
  have hL₀_ge : (400 : ℝ) ≤ L₀ := by
    have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hsum1 : (1 : ℝ) ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) := by
      let v₀ : Fin n := ⟨0, μ.pos_n⟩
      have hv := Finset.single_le_sum (f := fun v : Fin n => ((deg Γ v : ℝ) + 1))
        (fun v _ => by positivity) (Finset.mem_univ v₀)
      linarith [show (0 : ℝ) ≤ (deg Γ v₀ : ℝ) by positivity]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    dsimp only [L₀]; nlinarith
  have hL₀_nn : 0 ≤ L₀ := by linarith
  have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast μ.pos_n
    exact Real.log_nonneg (by linarith)
  intro m
  induction m with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hU0
    refine ⟨∅, Finset.Subset.refl _, ?_, fun c => ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      have hμ0 : 0 ≤ μ.measure ∅ := Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
      positivity
    · obtain ⟨⟨v, hv⟩, _⟩ := c.exists_rep; simp at hv
  | succ m ih =>
    intro U hU
    -- If `μ(U) ≤ 2 / 3`, `Z = ∅` works immediately.
    by_cases hU_small : μ.measure U ≤ 2 / 3
    · refine ⟨∅, Finset.empty_subset U, ?_, fun c => ?_⟩
      · simp only [Finset.card_empty, Nat.cast_zero]
        have hμU : 0 ≤ μ.measure U := Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
        positivity
      · have hsub : subCompVerts Γ U ∅ c ⊆ U := fun v hv =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2.1).1
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun v _ _ => le_of_lt (μ.pos v))).trans hU_small
    push Not at hU_small
    -- Case 1: `Γ.induce U` is disconnected.
    by_cases hconnU : (Γ.induce {v : Fin n | v ∈ U}).Connected
    · -- Case 2: `Γ.induce U` is connected.
      let k := U.card
      let eU : Fin k ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
      let ι : Fin k ↪ Fin n :=
        { toFun := fun i => (eU i).1
          inj' := fun i j hij => eU.injective (Subtype.ext hij) }
      have hι_mem : ∀ i : Fin k, ι i ∈ U := fun i => (eU i).2
      have hι_img : Finset.univ.image ι = U := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ hι_mem i, fun hv => ⟨eU.symm ⟨v, hv⟩, by simp [ι]⟩⟩
      have hU_pos : 0 < μ.measure U := by linarith
      have hk_pos : 0 < k := by
        by_contra hk0
        have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hUe] at hU_pos; simp [ProbMeasure.measure] at hU_pos
      have hsum_ι : ∑ i : Fin k, μ (ι i) = μ.measure U := by
        unfold ProbMeasure.measure
        rw [← hι_img, Finset.sum_image (fun a _ b _ hab => ι.injective hab)]
      let μU : ProbMeasure k :=
        { weight := fun i => μ (ι i) / μ.measure U
          pos := fun i => div_pos (μ.pos (ι i)) hU_pos
          sum_eq_one := by rw [← Finset.sum_div, hsum_ι, div_self (ne_of_gt hU_pos)] }
      have hμU_meas : ∀ S : Finset (Fin k),
          μ.measure (S.image ι) = μ.measure U * μU.measure S := by
        intro S
        unfold ProbMeasure.measure
        rw [Finset.sum_image (fun a _ b _ hab => ι.injective hab), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        change μ (ι i) = μ.measure U * (μ (ι i) / μ.measure U)
        field_simp [ne_of_gt hU_pos]
      -- Subcase 2a: some single vertex has `μU i > 1 / 2` -> `Z = {ι i}`.
      by_cases hheavy_v : ∃ i : Fin k, (1 / 2 : ℝ) < μU i
      · obtain ⟨i₀, hi₀⟩ := hheavy_v
        refine ⟨{ι i₀}, Finset.singleton_subset_iff.mpr (hι_mem i₀), ?_, fun c => ?_⟩
        · simp only [Finset.card_singleton, Nat.cast_one]
          have h1 : 1 ≤ 16 * (Real.log ((n : ℝ) + 1) + 1) * L₀ := by nlinarith
          have h2 : 0 ≤ 4 * L₀ * μ.measure U := by positivity
          linarith
        · have hsub : subCompVerts Γ U {ι i₀} c ⊆ U \ {ι i₀} := fun v hv =>
            (Finset.mem_filter.mp hv).2.1
          have hle1 : μ.measure (subCompVerts Γ U {ι i₀} c) ≤ μ.measure (U \ {ι i₀}) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v))
          have hsplit : μ.measure (U \ {ι i₀}) + μ (ι i₀) = μ.measure U := by
            unfold ProbMeasure.measure
            simpa using Finset.sum_sdiff (f := fun v => μ v)
              (Finset.singleton_subset_iff.mpr (hι_mem i₀))
          have hμ_i₀ : μ.measure U / 2 < μ (ι i₀) := by
            have := (lt_div_iff₀ hU_pos).mp hi₀; linarith
          have hU_le1 : μ.measure U ≤ 1 := μ.measure_le_one U
          linarith
      push Not at hheavy_v
      have hk_ge2 : 2 ≤ k := by
        by_contra hk1
        have hk_eq1 : k = 1 := by omega
        have h1 : (1 : ℝ) = ∑ i : Fin k, μU i := μU.sum_eq_one.symm
        have hle : ∑ i : Fin k, μU i ≤ ∑ _i : Fin k, (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hheavy_v i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hk_eq1, Nat.cast_one, one_mul] at hle
        linarith
      have hconn_comap : (Γ.comap ι).Connected := by
        haveI : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
        exact SimpleGraph.Connected.mk fun a b => by
          obtain ⟨p⟩ := hconnU (eU a) (eU b)
          let f : (Γ.induce {v : Fin n | v ∈ U}) →g (Γ.comap ι) :=
            { toFun := fun x => eU.symm x
              map_rel' := fun {x y} hxy => by
                change Γ.Adj (ι (eU.symm x)) (ι (eU.symm y))
                simpa [ι] using hxy }
          exact ⟨(p.map f).copy (eU.symm_apply_apply a) (eU.symm_apply_apply b)⟩
      -- Extract dual lengths `ℓ₀` on `(Γ.comap ι, μU)` and scale by `200 * h`.
      let c_deg : Fin k → ℝ := fun i => 1 / ((deg (Γ.comap ι) i : ℝ) + 1)
      have hc_pos : ∀ i : Fin k, 0 < c_deg i := fun i => by dsimp only [c_deg]; positivity
      have hdegC : ∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c_deg i ≤ 1 := fun i => by
        dsimp only [c_deg]; rw [mul_one_div, div_le_one (by positivity)]; linarith
      obtain ⟨ℓ₀, hℓ₀_nn, hℓ₀_bud, hℓ₀_avg⟩ :=
        kSubdivInducedMinorFree_exists_dualLengths_spread hh hk_ge2 hconn_comap
          (hfree.comap ι) μU hheavy_v hc_pos (by norm_num : (0 : ℝ) < 1) hdegC
      have h200h_pos : (0 : ℝ) < 200 * (h : ℝ) := by
        have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
        positivity
      let ℓ : Fin k → ℝ := fun i => 200 * (h : ℝ) * ℓ₀ i
      have hℓ_nn : ∀ i : Fin k, 0 ≤ ℓ i := fun i => mul_nonneg (le_of_lt h200h_pos) (hℓ₀_nn i)
      have havg_ge1 : 1 ≤ avgVertexDist (Γ.comap ι) μU ℓ := by
        change 1 ≤ avgVertexDist (Γ.comap ι) μU (fun i => 200 * (h : ℝ) * ℓ₀ i)
        rw [avgVertexDist_mul (Γ.comap ι) μU h200h_pos hℓ₀_nn]
        rw [Real.sqrt_one, mul_one] at hℓ₀_avg
        have := mul_le_mul_of_nonneg_left hℓ₀_avg (le_of_lt h200h_pos)
        rwa [mul_one_div_cancel (ne_of_gt h200h_pos)] at this
      have hsum_ℓ_le : ∑ i : Fin k, ℓ i ≤ L₀ := by
        have hcs : (∑ i : Fin k, ℓ₀ i) ^ 2 ≤
            (∑ i : Fin k, c_deg i * (ℓ₀ i) ^ 2) *
              (∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1)) := by
          have hrew : ∑ i : Fin k, ℓ₀ i =
              ∑ i : Fin k, (Real.sqrt (c_deg i) * ℓ₀ i) *
                Real.sqrt ((deg (Γ.comap ι) i : ℝ) + 1) := by
            apply Finset.sum_congr rfl; intro i _
            have hd_pos : 0 < (deg (Γ.comap ι) i : ℝ) + 1 := by positivity
            calc ℓ₀ i = 1 * ℓ₀ i := (one_mul _).symm
              _ = (Real.sqrt (1 / ((deg (Γ.comap ι) i : ℝ) + 1)) *
                    Real.sqrt ((deg (Γ.comap ι) i : ℝ) + 1)) * ℓ₀ i := by
                  rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel (ne_of_gt hd_pos),
                    Real.sqrt_one]
              _ = (Real.sqrt (c_deg i) * ℓ₀ i) *
                    Real.sqrt ((deg (Γ.comap ι) i : ℝ) + 1) := by dsimp only [c_deg]; ring
          rw [hrew]
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i => Real.sqrt (c_deg i) * ℓ₀ i)
            (fun i => Real.sqrt ((deg (Γ.comap ι) i : ℝ) + 1))
          have hL : ∑ i : Fin k, (Real.sqrt (c_deg i) * ℓ₀ i) ^ 2 =
              ∑ i : Fin k, c_deg i * (ℓ₀ i) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => by
              rw [mul_pow, Real.sq_sqrt (le_of_lt (hc_pos i))])
          have hR : ∑ i : Fin k, Real.sqrt ((deg (Γ.comap ι) i : ℝ) + 1) ^ 2 =
              ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1) :=
            Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (by positivity))
          rwa [hL, hR] at h
        have hdeg_sum : ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1) ≤
            ∑ v : Fin n, ((deg Γ v : ℝ) + 1) := by
          calc ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1)
              ≤ ∑ i : Fin k, ((deg Γ (ι i) : ℝ) + 1) :=
                Finset.sum_le_sum (fun i _ => by
                  have hd : (deg (Γ.comap ι) i : ℝ) ≤ (deg Γ (ι i) : ℝ) :=
                    Nat.cast_le.mpr (deg_comap_le Γ ι i)
                  linarith)
            _ = ∑ v ∈ Finset.univ.image ι, ((deg Γ v : ℝ) + 1) := by
                rw [Finset.sum_image (fun a _ b _ hab => ι.injective hab)]
            _ ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun v _ _ => by positivity)
        have hsq_le : (∑ i : Fin k, ℓ₀ i) ^ 2 ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) := by
          have h1 := hcs.trans (mul_le_mul_of_nonneg_right hℓ₀_bud
            (Finset.sum_nonneg fun i _ => by positivity))
          linarith
        have hℓ₀_sum_le : ∑ i : Fin k, ℓ₀ i ≤ Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) := by
          rw [Real.le_sqrt (Finset.sum_nonneg fun i _ => hℓ₀_nn i)
            (Finset.sum_nonneg fun v _ => by positivity)]
          exact hsq_le
        have hsum_eq : ∑ i : Fin k, ℓ i = 200 * (h : ℝ) * ∑ i : Fin k, ℓ₀ i := by
          dsimp only [ℓ]; rw [← Finset.mul_sum]
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left hℓ₀_sum_le (le_of_lt h200h_pos)
      -- Dispatch to heavy-ball charging sweep vs. ball-growing!
      by_cases hheavy_ball :
          ∃ i₀ : Fin k, (1 / 2 : ℝ) ≤ μU.measure (vertexBall (Γ.comap ι) ℓ i₀ (1 / 8))
      · obtain ⟨i₀, hi₀_ball⟩ := hheavy_ball
        exact sep_ind_heavy_ball Γ μ hU hU_small hι_mem hι_img hconn_comap μU hμU_meas
          hL₀_nn hlogn_nn hℓ_nn hsum_ℓ_le havg_ge1 hi₀_ball ih
      · push Not at hheavy_ball
        exact sep_ind_ball_growing Γ μ eU (fun _ => rfl) μU hμU_meas
          hL₀_nn hlogn_nn hℓ_nn hsum_ℓ_le hheavy_ball
    · exact sep_ind_disconnected Γ μ hL₀_nn hlogn_nn hU hconnU ih

/-- **Unconditional Balanced Separator for `K_h^{(1)}`-Induced-Minor-Free Graphs**:
with ZERO external hypotheses beyond `IsKSubdivInducedMinorFree h Γ` (`2 ≤ h`), every
probability measure `μ` on `Γ` admits a `(2 / 3)`-component separator of size at most
`4000 * h * (log (n + 1) + 1) * √(∑_v (deg_Γ(v) + 1))`
(i.e. `O(h log n √(2m + n))`). -/
theorem kSubdivInducedMinorFree_hasComponentSeparator_unconditional {h n : ℕ} (hh : 2 ≤ h)
    (Γ : SimpleGraph (Fin n)) (hfree : IsKSubdivInducedMinorFree h Γ) (μ : ProbMeasure n) :
    HasComponentSeparator Γ μ
      (4000 * (h : ℝ) * (Real.log ((n : ℝ) + 1) + 1) *
        Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1))) (2 / 3) := by
  classical
  let L₀ : ℝ := 200 * (h : ℝ) * Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1))
  obtain ⟨Z, _, hZ_card, hZ_comp⟩ :=
    kSubdivInducedMinorFree_sep_ind hh Γ hfree μ n Finset.univ (by simp)
  have hL₀_nn : 0 ≤ L₀ := by
    have : (0 : ℝ) ≤ (h : ℝ) := by positivity
    positivity
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast μ.pos_n
    exact Real.log_nonneg (by linarith)
  have hcard_bound : (Z.card : ℝ) ≤
      4000 * (h : ℝ) * (Real.log ((n : ℝ) + 1) + 1) *
        Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) := by
    rw [μ.measure_univ, mul_one] at hZ_card
    have h4 : 4 * L₀ ≤ 4 * (Real.log ((n : ℝ) + 1) + 1) * L₀ := by nlinarith
    have h20 : 20 * (Real.log ((n : ℝ) + 1) + 1) * L₀ =
        4000 * (h : ℝ) * (Real.log ((n : ℝ) + 1) + 1) *
          Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) := by
      dsimp only [L₀]; ring
    linarith
  refine ⟨Z, hcard_bound, fun c => ?_⟩
  obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
  have hw' : w ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
  let c' := (Γ.induce {x : Fin n | x ∈ Finset.univ \ Z}).connectedComponentMk ⟨w, hw'⟩
  have hsub : compVerts Γ Z c ⊆ subCompVerts Γ Finset.univ Z c' := by
    intro v hv
    obtain ⟨hvZ, hcv⟩ := (Finset.mem_filter.mp hv).2
    have hv' : v ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvZ⟩
    obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
    have hreach' := induce_walk_lift q
      (fun u _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1, u.2⟩) hw' hv'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv',
      (SimpleGraph.ConnectedComponent.sound hreach').symm⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun v _ _ => le_of_lt (μ.pos v))).trans (hZ_comp c')

end UnconditionalSep

/-! ## Section 5: Hereditary Line-Embedding `γ_{5/3}` Bound & Cut-or-Cluster Bridge -/

section HereditaryAndCutOrCluster

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-- Hereditary average-distortion-`D` line-embeddability for vertex-weighted shortest-path
metrics: every connected induced subgraph `Γ.comap ι` with any probability measure `μ` and
nonnegative vertex lengths `ℓ` admits an edge-Lipschitz 1D embedding `g` preserving at
least a `1 / D` fraction of `avgVertexDist (Γ.comap ι) μ ℓ`. -/
def HasHereditaryLineAvgDistortion {n : ℕ} (Γ : SimpleGraph (Fin n)) (D : ℝ) : Prop :=
  ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k) (ℓ : Fin k → ℝ),
    (Γ.comap ι).Connected →
    (∀ i : Fin k, 0 ≤ ℓ i) →
    ∃ g : Fin k → ℝ,
      IsEdgeVertexLip (Γ.comap ι) ℓ g ∧
      avgVertexDist (Γ.comap ι) μ ℓ / D ≤ lineSpread μ g

/-- **Balanced Reweighted Eigenvalue Bound (`γ_{5/3}`) for `K_h^{(1)}`-Induced-Minor-Free
Graphs with Hereditary Average-Distortion-`D` Line Embeddings**:
combines `kSubdivInducedMinorFree_exists_dualLengths_spread` with
`gamma_balanced_le_of_lineAvgDistortion` to prove
`γ_{5/3}(G, π, c) ≤ 320000 * D² * h² * C`
whenever `∀ v, π v ≤ 1 / 4` and `∀ v, deg_Γ(v) * c(v) ≤ C`. -/
theorem kSubdivInducedMinorFree_gamma_balanced_le {h n m : ℕ} (hh : 2 ≤ h)
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (hfree : IsKSubdivInducedMinorFree h Γ)
    {D : ℝ} (hD : 0 < D) (hline : HasHereditaryLineAvgDistortion Γ D)
    (π : ProbMeasure n) (hpi : ∀ v : Fin n, π v ≤ 1 / 4)
    {c : Fin n → ℝ} (hc : ∀ v, 0 < c v)
    {C : ℝ} (hC : 0 < C) (hdegC : ∀ v : Fin n, (deg Γ v : ℝ) * c v ≤ C) :
    gammaKappa G π (vertexCostCapacities G c hc) (5 / 3) ≤
      320000 * D ^ 2 * (h : ℝ) ^ 2 * C := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have h2C_pos : 0 < 2 * C := by positivity
  let Δ₀ : ℝ := 1 / (200 * (h : ℝ) * Real.sqrt (2 * C))
  have hΔ₀_pos : 0 < Δ₀ := by dsimp only [Δ₀]; positivity
  have hpi2 : ∀ v : Fin n, π v ≤ 1 / 2 := fun v => by linarith [hpi v]
  have hgam := gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 hc hΔ₀_pos hD
    (fun k ι μ hμ hconn => by
      let c' : Fin k → ℝ := fun i => c (ι i) * μ i / π (ι i)
      have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
        div_pos (mul_pos (hc (ι i)) (μ.pos i)) (π.pos (ι i))
      have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => by linarith [hμ i, hpi (ι i)]
      have hk_ge2 : 2 ≤ k := by
        by_contra hk1
        have hk_eq1 : k = 1 := by have := μ.pos_n; omega
        have h1 : (1 : ℝ) = ∑ i : Fin k, μ i := μ.sum_eq_one.symm
        have hle : ∑ i : Fin k, μ i ≤ ∑ _i : Fin k, (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hμ_half i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hk_eq1, Nat.cast_one, one_mul] at hle
        linarith
      have hdegC' : ∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 2 * C := fun i => by
        have hc'_le : c' i ≤ 2 * c (ι i) := by
          dsimp only [c']
          rw [div_le_iff₀ (π.pos (ι i))]
          have h1 := mul_le_mul_of_nonneg_left (hμ i) (le_of_lt (hc (ι i)))
          linarith
        have hdeg_le : (deg (Γ.comap ι) i : ℝ) ≤ (deg Γ (ι i) : ℝ) :=
          Nat.cast_le.mpr (deg_comap_le Γ ι i)
        calc (deg (Γ.comap ι) i : ℝ) * c' i
            ≤ (deg Γ (ι i) : ℝ) * (2 * c (ι i)) :=
              mul_le_mul hdeg_le hc'_le (le_of_lt (hc' i)) (by positivity)
          _ = 2 * ((deg Γ (ι i) : ℝ) * c (ι i)) := by ring
          _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hdegC (ι i)) (by norm_num)
      obtain ⟨ℓ, hℓ_nn, hℓ_bud, hℓ_avg⟩ :=
        kSubdivInducedMinorFree_exists_dualLengths_spread hh hk_ge2 hconn
          (hfree.comap ι) μ hμ_half hc' h2C_pos hdegC'
      obtain ⟨g, hLip, hspread⟩ := hline k ι μ ℓ hconn hℓ_nn
      exact ⟨ℓ, g, hℓ_nn, hℓ_bud, hℓ_avg, hLip, hspread⟩)
  have hrhs : 4 * D ^ 2 / Δ₀ ^ 2 = 320000 * D ^ 2 * (h : ℝ) ^ 2 * C := by
    dsimp only [Δ₀]
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h2C_pos)]
    field_simp [ne_of_gt hh_pos, ne_of_gt hC]
    ring
  exact hgam.trans_eq hrhs

/-- **Cut-or-Cluster Dichotomy Predicate**:
for every probability measure `π` and nonnegative vertex lengths `ℓ` on `Γ`, either
1. `(Γ, π)` has a `(3 / 4)`-component separator of size at most
   `C_cc * (Real.log (h + 1) + 1) * ∑ v, ℓ v`, OR
2. there exists a cluster `K` of `π`-measure at least `3 / 4` whose pairwise
   `vertexDist Γ ℓ`-diameter is at most `1 / 4`. -/
def HasCutOrCluster {n : ℕ} (Γ : SimpleGraph (Fin n)) (h : ℕ) (C_cc : ℝ) : Prop :=
  ∀ (π : ProbMeasure n) (ℓ : Fin n → ℝ), (∀ v : Fin n, 0 ≤ ℓ v) →
    HasComponentSeparator Γ π
      (C_cc * (Real.log ((h : ℝ) + 1) + 1) * ∑ v : Fin n, ℓ v) (3 / 4) ∨
    ∃ K : Finset (Fin n), (3 / 4 : ℝ) ≤ π.measure K ∧
      ∀ u ∈ K, ∀ v ∈ K, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ 1 / 4

/-- **Cut-or-Cluster Rounding Bridge**:
given a centred embedding `f` with `3 / 4 ≤ normSq π f`, `∀ v, vecNormSq (f v) ≤ κ`
(`1 ≤ κ`), edge-Lipschitz vertex lengths `ℓ ≥ 0`, and `HasCutOrCluster Γ h C_cc`,
either the Cut branch already yields a `(3 / 4)`-component separator of size
`≤ C_cc * (log(h + 1) + 1) * ∑ ℓ`, or the Cluster branch feeds directly into
`heavyBall_singleSource_dijkstra_sep` to yield a `(1 - 1 / (8 κ))`-component separator
of size `≤ 4 * ∑ ℓ`. In both cases, `(Γ, π)` admits a `(1 - 1 / (8 κ))`-component
separator of size at most `max 4 C_cc * (log(h + 1) + 1) * ∑ ℓ`. -/
theorem cutOrCluster_round_sep {n k h : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v : Fin n, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {C_cc : ℝ} (hcc : HasCutOrCluster Γ h C_cc) :
    HasComponentSeparator Γ π
      (max 4 C_cc * (Real.log ((h : ℝ) + 1) + 1) * ∑ v : Fin n, ℓ v)
      (1 - 1 / (8 * κ)) := by
  have hL_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg (fun v _ => hℓ v)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((h : ℝ) + 1) + 1 := by
    have hlog_nn : 0 ≤ Real.log ((h : ℝ) + 1) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h; linarith)
    linarith
  have h34_le : (3 / 4 : ℝ) ≤ 1 - 1 / (8 * κ) := by
    have h1 : 1 / (8 * κ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  rcases hcc π ℓ hℓ with ⟨Z, hZc, hZcomp⟩ | ⟨K, hK_mass, hK_diam⟩
  · refine ⟨Z, hZc.trans ?_, fun c => (hZcomp c).trans h34_le⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 4 C_cc) (by linarith)) hL_nn
  · have hK_ne : K.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hK_mass; simp [ProbMeasure.measure] at hK_mass
      norm_num at hK_mass
    obtain ⟨v₀, hv₀⟩ := hK_ne
    obtain ⟨θ, _, _, hcard, hcomp⟩ := heavyBall_singleSource_dijkstra_sep Γ π hκ hcent hnorm
      hbound hℓ hf_lip (by linarith : (1 / 2 : ℝ) ≤ π.measure K) hK_diam hv₀
    have h4_le : 4 * ∑ v : Fin n, ℓ v ≤
        max 4 C_cc * (Real.log ((h : ℝ) + 1) + 1) * ∑ v : Fin n, ℓ v := by
      have hfac : (4 : ℝ) ≤ max 4 C_cc * (Real.log ((h : ℝ) + 1) + 1) := by
        have h4m : (4 : ℝ) ≤ max 4 C_cc := le_max_left 4 C_cc
        nlinarith
      exact mul_le_mul_of_nonneg_right hfac hL_nn
    exact ⟨threshS (truncVertexDist Γ ℓ v₀ (1 / 2)) ℓ θ, hcard.trans h4_le, hcomp⟩

/-- **Optimal Separator Guarantee for `SpectralSolveInput.accepts` on
`K_h^{(1)}`-Induced-Minor-Free Graphs**:
combining `IsKSubdivInducedMinorFree h Γ` (`2 ≤ h`), `HasHereditaryLineAvgDistortion Γ D`,
and `HasCutOrCluster Γ h C_cc` at inverse-degree capacities `invDegCost n Γ` and `κ = 5 / 3`
(with `∀ v, π v ≤ 1 / 4`), the embedding returned by `TSpectralSolve` rounds to a
`(1 - 1 / (8 * κ_out))`-component separator of size at most
`max 4 C_cc * (log(h + 1) + 1) * ((1200 * D * h + 2 * √(δ / n)) * √(∑_v (deg_Γ(v) + 1)))`
(giving `O(h log² h √(2m + n))` at `D = O(log h)`). -/
theorem accepts_kSubdivInducedMinorFree_optimal_sep (x : SpectralSolveInput) (y : Output)
    (hacc : SpectralSolveInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hpi : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4)
    (hc : x.1.toCapacities x.2 =
      vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
        (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {h : ℕ} (hh : 2 ≤ h) (hfree : IsKSubdivInducedMinorFree h Γ)
    {D : ℝ} (hD : 0 < D) (hline : HasHereditaryLineAvgDistortion Γ D)
    {C_cc : ℝ} (hcc : HasCutOrCluster Γ h C_cc) :
    let π := x.1.toMeasure x.2
    let κ_out : ℝ := 1280 / (3 * x.1.ε)
    let L_ub : ℝ :=
      (1200 * D * (h : ℝ) + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
    HasComponentSeparator Γ π
      (max 4 C_cc * (Real.log ((h : ℝ) + 1) + 1) * L_ub) (1 - 1 / (8 * κ_out)) := by
  dsimp only
  set π := x.1.toMeasure x.2
  set f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
  set κ_out : ℝ := 1280 / (3 * x.1.ε)
  set L_ub : ℝ :=
    (1200 * D * (h : ℝ) + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
      Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by linarith [hpi v]
  have h2n_pos : (0 : ℝ) < 2 * (x.1.n : ℝ) := by
    have : (0 : ℝ) < (x.1.n : ℝ) := Nat.cast_pos.mpr π.pos_n
    positivity
  -- Instantiate `accepts_invDeg_lineAvgDistortion_sep` with `c₀ = 1 / 200`, `h_param = h`.
  have hsep := accepts_invDeg_lineAvgDistortion_sep x y hacc hbi hpi2 hc hk hκ
    (c₀ := 1 / 200) (h := (h : ℝ)) (D := D) (by norm_num) hh_pos hD
    (fun k ι μ hμ hconn hdegC' => by
      let c' : Fin k → ℝ := fun i => invDegCost x.1.n Γ (ι i) * μ i / π (ι i)
      have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
        div_pos (mul_pos (invDegCost_pos Γ π.pos_n (ι i)) (μ.pos i)) (π.pos (ι i))
      have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => by linarith [hμ i, hpi (ι i)]
      have hk_ge2 : 2 ≤ k := by
        by_contra hk1
        have hk_eq1 : k = 1 := by have := μ.pos_n; omega
        have h1 : (1 : ℝ) = ∑ i : Fin k, μ i := μ.sum_eq_one.symm
        have hle : ∑ i : Fin k, μ i ≤ ∑ _i : Fin k, (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hμ_half i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hk_eq1, Nat.cast_one, one_mul] at hle
        linarith
      obtain ⟨ℓ, hℓ_nn, hℓ_bud, hℓ_avg⟩ :=
        kSubdivInducedMinorFree_exists_dualLengths_spread hh hk_ge2 hconn
          (hfree.comap ι) μ hμ_half hc' h2n_pos hdegC'
      obtain ⟨g, hLip, hspread⟩ := hline k ι μ ℓ hconn hℓ_nn
      refine ⟨ℓ, g, hℓ_nn, hℓ_bud, ?_, hLip, hspread⟩
      have heq : (1 / 200 : ℝ) / ((h : ℝ) * Real.sqrt (2 * (x.1.n : ℝ))) =
          1 / (200 * (h : ℝ) * Real.sqrt (2 * (x.1.n : ℝ))) := by ring
      rwa [heq])
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, _, _, _, _⟩ := hsep
  have hLub_eq :
      (6 * D * (h : ℝ) / (1 / 200 : ℝ) + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) = L_ub := by
    dsimp only [L_ub]; ring
  rw [hLub_eq] at hℓ_sum
  -- Extract balancedness of `f` from `hacc`.
  have hε_pos : 0 < x.1.ε := x.2.eps_pos_real
  have hε_le1 : x.1.ε ≤ 1 := by
    unfold DirectedSpectralData.ε
    exact (div_le_one x.2.U_pos_real).mpr (by exact_mod_cast x.2.eps_le)
  have hκ_ge1 : (1 : ℝ) ≤ κ_out := by
    dsimp only [κ_out]
    rw [one_le_div (by positivity : (0 : ℝ) < 3 * x.1.ε)]
    linarith
  have heff : x.1.effKappa = 5 / 3 := by
    unfold DirectedSpectralData.effKappa; rw [if_neg hk, hκ]
  have hκ_eq : 8 * x.1.effKappa / (x.1.ε / 32) = κ_out := by
    rw [heff]; dsimp only [κ_out]; field_simp [ne_of_gt hε_pos]; ring
  obtain ⟨_, _, _, _, _, _, hf_bal_raw, _, _⟩ := hacc
  have hf_bal : IsBalanced π κ_out f := by rwa [hκ_eq] at hf_bal_raw
  obtain ⟨Z, hZc, hZcomp⟩ := cutOrCluster_round_sep Γ π hκ_ge1 hf_bal.1.1
    (by linarith [hf_bal.1.2]) hf_bal.2 hℓ_nn hℓ_lip hcc
  have hfac_nn : 0 ≤ max 4 C_cc * (Real.log ((h : ℝ) + 1) + 1) := by
    have h1 : (0 : ℝ) ≤ max 4 C_cc := le_trans (by norm_num) (le_max_left 4 C_cc)
    have h2 : (0 : ℝ) ≤ Real.log ((h : ℝ) + 1) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (h : ℝ) + 1 by linarith)
      linarith
    exact mul_nonneg h1 h2
  exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hℓ_sum hfac_nn), hZcomp⟩

/-- **Word-RAM `TSpectralSolve` Optimal Separator Corollary for
`K_h^{(1)}`-Induced-Minor-Free Graphs**:
running `tSpectralSolve` on any `K_h^{(1)}`-induced-minor-free bidirected graph with
hereditary average-distortion-`D` line embeddings and `HasCutOrCluster Γ h C_cc` at
inverse-degree capacities `invDegCost n Γ` and `κ = 5 / 3` (`∀ v, π v ≤ 1 / 4`) yields
a `(1 - 1 / (8 * κ_out))`-component separator of size
`O(C_cc * D * h * (log h + 1) * √(2m + n))` (= `O(h log² h √m)` at `D = O(log h)`). -/
theorem tSpectralSolve_kSubdivInducedMinorFree_optimal_sep (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_minor : ℕ}, 2 ≤ h_minor → IsKSubdivInducedMinorFree h_minor Γ →
        ∀ {D : ℝ}, 0 < D → HasHereditaryLineAvgDistortion Γ D →
        ∀ {C_cc : ℝ}, HasCutOrCluster Γ h_minor C_cc →
        let π := x.1.toMeasure x.2
        let κ_out : ℝ := 1280 / (3 * x.1.ε)
        let L_ub : ℝ :=
          (1200 * D * (h_minor : ℝ) + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
            Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
        HasComponentSeparator Γ π
          (max 4 C_cc * (Real.log ((h_minor : ℝ) + 1) + 1) * L_ub)
          (1 - 1 / (8 * κ_out))) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_Γ} hbi hpi hc hk hκ {_h_minor} hh hfree {_D} hD hline {_C_cc} hcc =>
      accepts_kSubdivInducedMinorFree_optimal_sep x y hacc hbi hpi hc hk hκ
        hh hfree hD hline hcc⟩)

end HereditaryAndCutOrCluster

end Formalgo.Algorithms.DirectedSpectralCuts.Math
