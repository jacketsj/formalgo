import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.LineEmbeddingTransfer

set_option linter.all false

/-!
# Weak-Diameter `(O(1), 4)`-Sparse Covers for `K`-Fat-`K_4`-Minor-Free & `K_4^{(1)}`-Induced-Minor-Free Graphs

Self-contained, zero-axiom formalization of weak-diameter constant-stretch, constant-overlap
sparse covers in the vertex-weighted shortest-path metric `(Fin n, vertexDist Γ ℓ)` for
`K`-fat-`K_3`-minor-free (`(60, 2)`-sparse cover), `K_3^{(1)}`-induced-minor-free,
`K`-fat-`K_4`-minor-free (`(60000000, 4)`-sparse cover), and `K_4^{(1)}`-induced-minor-free
graphs:

1. **Heavy-Vertex Peeling & `K`-Fat `K_h`-Minor Bridge (Section 1)**:
   - `HasKFatCliqueMinor`, `IsKFatCliqueMinorFree`,
   - `kFatCliqueMinor_to_subdiv1InducedMinor`: on any graph whose edges have length `< K`,
     every `K`-fat `K_h`-minor yields an exact `K_h^{(1)}` induced minor,
   - `heavyVertex_ball_singleton` and `sparseCover_of_light_components`: peeling heavy vertices
     `ℓ v > 2 r` as singleton clusters reduces sparse covers on `(Γ, ℓ)` to connected components
     of `Γ[V_≤]` (`V_≤ = {v | ℓ v ≤ 2 r}`), where every edge has length `≤ 2 r < 3 r = K`,
   - Exact attainment of `vertexDist` by simple walks (`exists_shortest_walk`), walk trimming
     (`walk_trim_between`), discrete intermediate value theorem along walks (`walk_discrete_ivt`),
     and induced-component boundary lemmas.
2. **1-Round Overlapping BFS Cover for `K_3` (Section 2)**:
   - `kFatK3MinorFree_sparseCover` and `k3SubdivInducedMinorFree_sparseCover`
     (weak diameter `≤ 60 r`, overlap `≤ 2`).
3. **2-Round Thick-Buffer Overlapping BFS Cover for `K_4` (Sections 3–5)**:
   - Half-open overlapping BFS strips `[2 k r, (2 k + 4) r)` with thick buffer `B₁ = 200 K`
     (`K = 3 r`, `R = 1000 K`, `D = 20000 R = 60000000 r`), covering every `r`-ball with
     overlap `≤ 4`,
   - Weak diameter `≤ D` by constructing a `K`-fat `K_4`-minor across Case 1 (Type-1 hubs in
     both windows + far `p_end` bridge) and Case 2 (all-Type-2 induced component `H'`,
     `N₁`/`N₃` min-hop middle path `K₂`, `U₂`-routing `P₁₃`, and `[a, b]` expansion yielding
     either Subcase 2A or Subcase 2B),
   - `kFatK4MinorFree_sparseCover` and `k4SubdivInducedMinorFree_sparseCover`
     (explicit `(60000000, 4)`-sparse cover matching `PaddedTaRounding.HasSparseCover` verbatim).
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: `K`-Fat `K_h`-Minors, Walk Attainment, Trimming, and Heavy-Vertex Peeling -/

/-- A `K`-fat `K_h`-minor model in `(Γ, ℓ)`:
`h` nonempty connected branch sets `B : Fin h → Finset (Fin n)` and `h(h-1)/2` nonempty connected
path-interior branch sets `E : Subdiv1Pair h → Finset (Fin n)` such that:
1. each `E (a, b)` is disjoint from `B a` and `B b` and has a `Γ`-edge to `B a` and to `B b`;
2. every non-incident pair (`B a` vs `B b` for `a ≠ b`, `B c` vs `E (a, b)` for `c ∉ {a, b}`,
   and `E p` vs `E q` for `p ≠ q`) is separated by `vertexDist Γ ℓ u v > K` (whenever reachable)
   and disjoint. -/
def HasKFatCliqueMinor {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (h : ℕ) (K : ℝ) : Prop :=
  ∃ (B : Fin h → Finset (Fin n)) (E : Subdiv1Pair h → Finset (Fin n)),
    (∀ a, (B a).Nonempty) ∧
    (∀ a, (Γ.induce {v : Fin n | v ∈ B a}).Connected) ∧
    (∀ p, (E p).Nonempty) ∧
    (∀ p, (Γ.induce {v : Fin n | v ∈ E p}).Connected) ∧
    (∀ p, Disjoint (B p.1.1) (E p) ∧ Disjoint (B p.1.2) (E p)) ∧
    (∀ p, (∃ u ∈ B p.1.1, ∃ x ∈ E p, Γ.Adj u x) ∧ (∃ v ∈ B p.1.2, ∃ y ∈ E p, Γ.Adj v y)) ∧
    (∀ a b, a ≠ b → Disjoint (B a) (B b) ∧
      ∀ u ∈ B a, ∀ v ∈ B b, Γ.Reachable u v → K < vertexDist Γ ℓ u v) ∧
    (∀ p c, c ≠ p.1.1 → c ≠ p.1.2 → Disjoint (B c) (E p) ∧
      ∀ u ∈ B c, ∀ x ∈ E p, Γ.Reachable u x → K < vertexDist Γ ℓ u x) ∧
    (∀ p q, p ≠ q → Disjoint (E p) (E q) ∧
      ∀ x ∈ E p, ∀ y ∈ E q, Γ.Reachable x y → K < vertexDist Γ ℓ x y)

/-- `Γ` is `K`-fat-`K_h`-minor-free with respect to vertex lengths `ℓ`. -/
def IsKFatCliqueMinorFree {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (h : ℕ) (K : ℝ) : Prop :=
  ¬ HasKFatCliqueMinor Γ ℓ h K

/-- **Fat-Minor-to-Induced-Minor Bridge**: if every edge `{u, v}` of `Γ` has weight
`(ℓ u + ℓ v) / 2 ≤ M < K`, then any `K`-fat `K_h`-minor yields an exact `K_h^{(1)}`
induced minor of `Γ`. -/
theorem kFatCliqueMinor_to_subdiv1InducedMinor {n h : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {K : ℝ}
    (hedge : ∀ u v : Fin n, Γ.Adj u v → (ℓ u + ℓ v) / 2 ≤ K)
    (hfat : HasKFatCliqueMinor Γ ℓ h K) :
    IsInducedMinorOf (subdiv1Clique h) Γ := by
  obtain ⟨B, E, hBne, hBconn, hEne, hEconn, hBEdisj, hBEadj, hBB, hBE, hEE⟩ := hfat
  have hno_edge : ∀ {u v : Fin n}, (Γ.Reachable u v → K < vertexDist Γ ℓ u v) → ¬ Γ.Adj u v := by
    intro u v hsep hadj
    have hlt := hsep hadj.reachable
    have hle := (vertexDist_le_adj Γ hℓ hadj).trans (hedge u v hadj)
    linarith
  let Mraw : Subdiv1Vert h → Finset (Fin n)
    | Sum.inl a => B a
    | Sum.inr p => E p
  refine ⟨fun x => Mraw ((subdiv1Equiv h).symm x), ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    cases h : (subdiv1Equiv h).symm x with
    | inl a => exact hBne a
    | inr p => exact hEne p
  · intro x y hxy
    dsimp only
    have hne : (subdiv1Equiv h).symm x ≠ (subdiv1Equiv h).symm y :=
      fun heq => hxy ((subdiv1Equiv h).symm.injective heq)
    cases hx : (subdiv1Equiv h).symm x with
    | inl a =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl b =>
        have hab : a ≠ b := fun h => hne (by rw [hx, hy, h])
        exact (hBB a b hab).1
      | inr p =>
        by_cases h1 : a = p.1.1
        · subst h1; exact (hBEdisj p).1
        · by_cases h2 : a = p.1.2
          · subst h2; exact (hBEdisj p).2
          · exact (hBE p a h1 h2).1
    | inr p =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl a =>
        by_cases h1 : a = p.1.1
        · subst h1; exact (hBEdisj p).1.symm
        · by_cases h2 : a = p.1.2
          · subst h2; exact (hBEdisj p).2.symm
          · exact (hBE p a h1 h2).1.symm
      | inr q =>
        have hpq : p ≠ q := fun h => hne (by rw [hx, hy, h])
        exact (hEE p q hpq).1
  · intro x
    dsimp only
    cases h : (subdiv1Equiv h).symm x with
    | inl a => exact hBconn a
    | inr p => exact hEconn p
  · intro x y hxy
    have hne : (subdiv1Equiv h).symm x ≠ (subdiv1Equiv h).symm y :=
      fun heq => hxy ((subdiv1Equiv h).symm.injective heq)
    unfold subdiv1Clique
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm x) ((subdiv1Equiv h).symm y) ↔ _
    dsimp only
    cases hx : (subdiv1Equiv h).symm x with
    | inl a =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl b =>
        have hab : a ≠ b := fun h => hne (by rw [hx, hy, h])
        simp only [subdiv1CliqueRaw, false_iff, not_exists, not_and]
        intro u hu v hv
        exact hno_edge ((hBB a b hab).2 u hu v hv)
      | inr p =>
        simp only [subdiv1CliqueRaw]
        constructor
        · rintro (rfl | rfl)
          · exact (hBEadj p).1
          · exact (hBEadj p).2
        · rintro ⟨u, hu, v, hv, huv⟩
          by_contra hnot
          push Not at hnot
          exact hno_edge ((hBE p a hnot.1 hnot.2).2 u hu v hv) huv
    | inr p =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl a =>
        simp only [subdiv1CliqueRaw]
        constructor
        · rintro (rfl | rfl)
          · obtain ⟨u, hu, v, hv, huv⟩ := (hBEadj p).1
            exact ⟨v, hv, u, hu, huv.symm⟩
          · obtain ⟨u, hu, v, hv, huv⟩ := (hBEadj p).2
            exact ⟨v, hv, u, hu, huv.symm⟩
        · rintro ⟨v, hv, u, hu, hvu⟩
          by_contra hnot
          push Not at hnot
          exact hno_edge ((hBE p a hnot.1 hnot.2).2 u hu v hv) hvu.symm
      | inr q =>
        have hpq : p ≠ q := fun h => hne (by rw [hx, hy, h])
        simp only [subdiv1CliqueRaw, false_iff, not_exists, not_and]
        intro u hu v hv
        exact hno_edge ((hEE p q hpq).2 u hu v hv)

/-- Lifting a `K`-fat `K_h`-minor from an induced subgraph `Γ.comap ι` to `Γ` whenever distances
only contract? Wait: `vertexDist (Γ.comap ι) (ℓ ∘ ι)` can be LARGER than `vertexDist Γ ℓ`!
So for the `IsKSubdivInducedMinorFree` corollary, we apply `kFatCliqueMinor_to_subdiv1InducedMinor`
DIRECTLY on the induced subgraph `Γ.comap ι` using `IsKSubdivInducedMinorFree.comap`! -/
theorem isKSubdivInducedMinorFree_to_kFatFree {n m h : ℕ} {Γ : SimpleGraph (Fin n)}
    (hfree : IsKSubdivInducedMinorFree h Γ) (ι : Fin m ↪ Fin n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {K : ℝ}
    (hedge : ∀ u v : Fin m, (Γ.comap ι).Adj u v → (ℓ (ι u) + ℓ (ι v)) / 2 ≤ K) :
    IsKFatCliqueMinorFree (Γ.comap ι) (ℓ ∘ ι) h K := fun hfat =>
  hfree.comap ι (kFatCliqueMinor_to_subdiv1InducedMinor (fun v => hℓ (ι v)) hedge hfat)

/-! ### 1.1 Exact Shortest-Walk Attainment, Walk Subpaths, and Trimming -/

/-- Replacing any walk `p : Γ.Walk u v` by its cycle-erased simple path `p.toPath` does not
increase `vertexPathLen ℓ` (when `ℓ ≥ 0`). -/
theorem vertexPathLen_bypass_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), vertexPathLen ℓ p.bypass ≤ vertexPathLen ℓ p
  | _, _, .nil => le_rfl
  | _, _, .cons (u := a) (v := b) h p => by
    classical
    unfold SimpleGraph.Walk.bypass
    dsimp only
    split_ifs with hmem
    · -- `a ∈ p.bypass.support`: `p.bypass.dropUntil a hmem` is a suffix of `p.bypass`!
      have hdrop : ∀ {x y z : Fin n} (q : Γ.Walk x y) (hz : z ∈ q.support),
          vertexPathLen ℓ (q.dropUntil z hz) ≤ vertexPathLen ℓ q := by
        intro x y z q
        induction q with
        | @nil u =>
          intro hz
          have hzx : z = u := by simpa using hz
          subst hzx
          simp [SimpleGraph.Walk.dropUntil]
        | @cons x₁ x₂ y₁ h₁ q₁ ih =>
          intro hz
          unfold SimpleGraph.Walk.dropUntil
          split_ifs with hxz
          · subst hxz; exact le_rfl
          · have hz' : z ∈ q₁.support := by
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              exact hz.resolve_left (Ne.symm hxz)
            have h1 := ih hz'
            change vertexPathLen ℓ (q₁.dropUntil z hz') ≤ (ℓ x₁ + ℓ x₂) / 2 + vertexPathLen ℓ q₁
            linarith [hℓ x₁, hℓ x₂]
      have h1 := hdrop p.bypass hmem
      have h2 := vertexPathLen_bypass_le hℓ p
      change vertexPathLen ℓ (p.bypass.dropUntil a hmem) ≤ (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p
      linarith [hℓ a, hℓ b]
    · unfold vertexPathLen
      linarith [vertexPathLen_bypass_le hℓ p]

/-- On a finite graph `Γ : SimpleGraph (Fin n)` with `ℓ ≥ 0`, every reachable pair `(u, v)`
is joined by a simple path achieving `vertexDist Γ ℓ u v` **exactly** (zero `ε` approximation!). -/
theorem exists_shortest_walk {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {u v : Fin n} (hreach : Γ.Reachable u v) :
    ∃ p : Γ.Walk u v, p.IsPath ∧ vertexPathLen ℓ p = vertexDist Γ ℓ u v := by
  classical
  let S : Finset (Γ.Path u v) := Finset.univ
  obtain ⟨p₀⟩ := hreach
  have hne : S.Nonempty := ⟨p₀.toPath, Finset.mem_univ _⟩
  obtain ⟨q, _, hq_min⟩ := S.exists_min_image (fun p : Γ.Path u v => vertexPathLen ℓ p.1) hne
  refine ⟨q.1, q.2, le_antisymm ?_ (vertexDist_le_walkLen Γ hℓ q.1)⟩
  unfold vertexDist
  refine le_csInf ⟨vertexPathLen ℓ q.1, q.1, rfl⟩ ?_
  rintro r ⟨p, rfl⟩
  exact (hq_min p.toPath (Finset.mem_univ _)).trans (vertexPathLen_bypass_le hℓ p)

/-- Splitting a walk `p : Γ.Walk u v` at any `w ∈ p.support` preserves `vertexPathLen ℓ`. -/
theorem vertexPathLen_takeUntil_add_dropUntil {n : ℕ} {Γ : SimpleGraph (Fin n)} (ℓ : Fin n → ℝ)
    {u v w : Fin n} (p : Γ.Walk u v) (hw : w ∈ p.support) :
    vertexPathLen ℓ (p.takeUntil w hw) + vertexPathLen ℓ (p.dropUntil w hw) =
      vertexPathLen ℓ p := by
  rw [← vertexPathLen_append, SimpleGraph.Walk.take_spec]

/-- Along any shortest walk `p` from `s` to `x`, every intermediate vertex `w ∈ p.support`
satisfies exact Bellman optimality `d(s, w) + d(w, x) = d(s, x)`, and both prefix and suffix
are themselves shortest walks. -/
theorem shortest_walk_split {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {s x w : Fin n} (p : Γ.Walk s x)
    (hshort : vertexPathLen ℓ p = vertexDist Γ ℓ s x) (hw : w ∈ p.support) :
    vertexPathLen ℓ (p.takeUntil w hw) = vertexDist Γ ℓ s w ∧
    vertexPathLen ℓ (p.dropUntil w hw) = vertexDist Γ ℓ w x ∧
    vertexDist Γ ℓ s w + vertexDist Γ ℓ w x = vertexDist Γ ℓ s x := by
  have h1 := vertexDist_le_walkLen Γ hℓ (p.takeUntil w hw)
  have h2 := vertexDist_le_walkLen Γ hℓ (p.dropUntil w hw)
  have htri := vertexDist_triangle Γ hℓ (p.takeUntil w hw).reachable (p.dropUntil w hw).reachable
  have hadd := vertexPathLen_takeUntil_add_dropUntil ℓ p hw
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Any walk `p : Γ.Walk u v` whose support is contained in `S : Finset (Fin n)` lifts to a
walk in `Γ.induce {w | w ∈ S}` with the exact same `vertexPathLen`. -/
theorem walk_induce_of_subset {n : ℕ} {Γ : SimpleGraph (Fin n)} {S : Finset (Fin n)} :
    ∀ {u v : Fin n} (p : Γ.Walk u v) (_hu : u ∈ S) (_hv : v ∈ S)
      (_hsub : ∀ w ∈ p.support, w ∈ S),
      (Γ.induce {w : Fin n | w ∈ S}).Reachable ⟨u, _hu⟩ ⟨v, _hv⟩
  | _, _, .nil, hu, hv, _ => by
    have : (⟨_, hu⟩ : {w : Fin n // w ∈ S}) = ⟨_, hv⟩ := rfl
    exact SimpleGraph.Reachable.refl _
  | _, _, .cons (u := a) (v := b) h p, ha, hv, hsub => by
    have hb : b ∈ S := hsub b (by simp)
    have hadj : (Γ.induce {w : Fin n | w ∈ S}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := h
    have hrest := walk_induce_of_subset p hb hv fun w hw => hsub w (by simp [hw])
    exact hadj.reachable.trans hrest

/-- The support of any walk `p : Γ.Walk u v` (as a `Finset`) is connected in `Γ`. -/
theorem walk_support_connected {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {u v : Fin n} (p : Γ.Walk u v) :
    (Γ.induce {w : Fin n | w ∈ p.support.toFinset}).Connected := by
  classical
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨u, by simp⟩⟩
  have ha : a.1 ∈ p.support := List.mem_toFinset.mp a.2
  have hb : b.1 ∈ p.support := List.mem_toFinset.mp b.2
  have hto_u : ∀ (x : {w : Fin n // w ∈ p.support.toFinset}),
      (Γ.induce {w : Fin n | w ∈ p.support.toFinset}).Reachable ⟨u, by simp⟩ x := by
    intro x
    have hx : x.1 ∈ p.support := List.mem_toFinset.mp x.2
    exact walk_induce_of_subset (p.takeUntil x.1 hx) (by simp) x.2 fun w hw =>
      List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset p hx hw)
  exact (hto_u a).symm.trans (hto_u b)

/-- Union of two connected sets that share a vertex (or have an edge between them) is connected. -/
theorem connected_union_of_inter {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {A B : Finset (Fin n)}
    (hA : (Γ.induce {w : Fin n | w ∈ A}).Connected)
    (hB : (Γ.induce {w : Fin n | w ∈ B}).Connected)
    (hmeet : (∃ w, w ∈ A ∧ w ∈ B) ∨ (∃ a ∈ A, ∃ b ∈ B, Γ.Adj a b)) :
    (Γ.induce {w : Fin n | w ∈ A ∪ B}).Connected := by
  classical
  have hliftA : ∀ {x y : {w : Fin n // w ∈ A}},
      (Γ.induce {w : Fin n | w ∈ A}).Reachable x y →
      (Γ.induce {w : Fin n | w ∈ A ∪ B}).Reachable
        ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_left B y.2⟩ := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x₁ x₂ _ hstep _ ih =>
      exact (show (Γ.induce {w : Fin n | w ∈ A ∪ B}).Adj
        ⟨x₁.1, Finset.mem_union_left B x₁.2⟩ ⟨x₂.1, Finset.mem_union_left B x₂.2⟩ from hstep).reachable.trans ih
  have hliftB : ∀ {x y : {w : Fin n // w ∈ B}},
      (Γ.induce {w : Fin n | w ∈ B}).Reachable x y →
      (Γ.induce {w : Fin n | w ∈ A ∪ B}).Reachable
        ⟨x.1, Finset.mem_union_right A x.2⟩ ⟨y.1, Finset.mem_union_right A y.2⟩ := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x₁ x₂ _ hstep _ ih =>
      exact (show (Γ.induce {w : Fin n | w ∈ A ∪ B}).Adj
        ⟨x₁.1, Finset.mem_union_right A x₁.2⟩ ⟨x₂.1, Finset.mem_union_right A x₂.2⟩ from hstep).reachable.trans ih
  have hbridge : ∃ (a : Fin n) (ha : a ∈ A) (b : Fin n) (hb : b ∈ B),
      (Γ.induce {w : Fin n | w ∈ A ∪ B}).Reachable
        ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ := by
    rcases hmeet with ⟨w, hwA, hwB⟩ | ⟨a, ha, b, hb, hab⟩
    · exact ⟨w, hwA, w, hwB, SimpleGraph.Reachable.refl _⟩
    · exact ⟨a, ha, b, hb, (show (Γ.induce {w : Fin n | w ∈ A ∪ B}).Adj
        ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ from hab).reachable⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, hbr⟩ := hbridge
  refine @SimpleGraph.Connected.mk _ _ (fun x y => ?_) ⟨⟨a₀, Finset.mem_union_left B ha₀⟩⟩
  have hto_a₀ : ∀ z : {w : Fin n // w ∈ A ∪ B},
      (Γ.induce {w : Fin n | w ∈ A ∪ B}).Reachable ⟨a₀, Finset.mem_union_left B ha₀⟩ z := by
    intro z
    rcases Finset.mem_union.mp z.2 with hzA | hzB
    · exact hliftA (hA ⟨a₀, ha₀⟩ ⟨z.1, hzA⟩)
    · exact hbr.trans (hliftB (hB ⟨b₀, hb₀⟩ ⟨z.1, hzB⟩))
  exact (hto_a₀ x).symm.trans (hto_a₀ y)

/-- **Walk Trimming Lemma (`walk_trim_between`)**:
given any walk `p : Γ.Walk u v` with `u ∈ A`, `v ∈ B`, where `A` and `B` are disjoint and
have NO `Γ`-edge between them, there exists a nonempty connected subset `E ⊆ p.support.toFinset`
that is disjoint from both `A` and `B`, has an edge to `A`, and has an edge to `B`. -/
theorem walk_trim_between {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {A B : Finset (Fin n)}
    (hdisj : Disjoint A B)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ Γ.Adj a b)
    {u v : Fin n} (p : Γ.Walk u v) (hu : u ∈ A) (hv : v ∈ B) :
    ∃ E : Finset (Fin n),
      E.Nonempty ∧
      (Γ.induce {w : Fin n | w ∈ E}).Connected ∧
      E ⊆ p.support.toFinset ∧
      Disjoint A E ∧
      Disjoint B E ∧
      (∃ a ∈ A, ∃ x ∈ E, Γ.Adj a x) ∧
      (∃ b ∈ B, ∃ y ∈ E, Γ.Adj b y) := by
  classical
  -- Induct on `p.length` using strong induction to find a minimal subwalk from `A` to `B`.
  have aux : ∀ (k : ℕ) {x y : Fin n} (q : Γ.Walk x y),
      q.length ≤ k → x ∈ A → y ∈ B →
      ∃ E : Finset (Fin n),
        E.Nonempty ∧ (Γ.induce {w : Fin n | w ∈ E}).Connected ∧
        E ⊆ q.support.toFinset ∧ Disjoint A E ∧ Disjoint B E ∧
        (∃ a ∈ A, ∃ x' ∈ E, Γ.Adj a x') ∧ (∃ b ∈ B, ∃ y' ∈ E, Γ.Adj b y') := by
    intro k
    induction k with
    | zero =>
      intro x y q hlen hx hy
      cases q with
      | nil => exact False.elim (Finset.disjoint_left.mp hdisj hx hy)
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro x y q hlen hx hy
      cases q with
      | nil => exact False.elim (Finset.disjoint_left.mp hdisj hx hy)
      | @cons x z y hxz q' =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        by_cases hzA : z ∈ A
        · obtain ⟨E, hne, hconn, hsub, hAE, hBE, hAadj, hBadj⟩ := ih q' (by omega) hzA hy
          refine ⟨E, hne, hconn, hsub.trans ?_, hAE, hBE, hAadj, hBadj⟩
          intro w hw; simp [List.mem_toFinset.mp hw]
        · by_cases hzB : z ∈ B
          · exact False.elim (hno_edge x hx z hzB hxz)
          · -- `z ∉ A` and `z ∉ B`. Check whether `q'` ever returns to `A` or hits `B` early.
            by_cases hretA : ∃ w ∈ q'.support, w ∈ A
            · obtain ⟨w, hw_sup, hwA⟩ := hretA
              have hlen_drop_le : ∀ {s t : Fin n} (r : Γ.Walk s t) (hw : w ∈ r.support),
                  (r.dropUntil w hw).length ≤ r.length := by
                intro s t r
                induction r with
                | @nil u =>
                  intro hw
                  have hwx : w = u := by simpa using hw
                  subst hwx
                  simp [SimpleGraph.Walk.dropUntil]
                | cons h12 r₁ ih1 =>
                  intro hw
                  unfold SimpleGraph.Walk.dropUntil
                  split_ifs with heq
                  · subst heq; exact le_rfl
                  · have hw' : w ∈ r₁.support := by
                      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                      exact hw.resolve_left (Ne.symm heq)
                    exact (ih1 hw').trans (Nat.le_succ _)
              have hlen_drop : (q'.dropUntil w hw_sup).length ≤ k := by
                have := hlen_drop_le q' hw_sup
                omega
              obtain ⟨E, hne, hconn, hsub, hAE, hBE, hAadj, hBadj⟩ :=
                ih (q'.dropUntil w hw_sup) hlen_drop hwA hy
              refine ⟨E, hne, hconn, hsub.trans ?_, hAE, hBE, hAadj, hBadj⟩
              intro t ht
              have ht' := SimpleGraph.Walk.support_dropUntil_subset q' hw_sup (List.mem_toFinset.mp ht)
              simp [ht']
            · -- `q'` NEVER hits `A`! Take the prefix of `q'` strictly before its FIRST hit of `B`!
              push Not at hretA
              have hfirstB : ∀ {s t : Fin n} (r : Γ.Walk s t),
                  s ∉ B → t ∈ B → (∀ w ∈ r.support, w ∉ A) →
                  ∃ (s' t' : Fin n) (r' : Γ.Walk s s'),
                    r'.support ⊆ r.support ∧
                    (∀ w ∈ r'.support, w ∉ A ∧ w ∉ B) ∧
                    t' ∈ B ∧ Γ.Adj s' t' := by
                intro s t r
                induction r with
                | nil => intro hs ht _; exact False.elim (hs ht)
                | cons h12 r₁ ih1 =>
                  rename_i s₁ s₂ t₁
                  intro hs1 ht1 hnoA
                  by_cases hs2B : s₂ ∈ B
                  · exact ⟨s₁, s₂, SimpleGraph.Walk.nil,
                      fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw; simp,
                      fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw; exact ⟨hnoA w (by simp), hs1⟩,
                      hs2B, h12⟩
                  · obtain ⟨s', t', r', hsub', hclean, ht'B, hadj'⟩ :=
                      ih1 hs2B ht1 (fun w hw => hnoA w (by simp [hw]))
                    refine ⟨s', t', SimpleGraph.Walk.cons h12 r', ?_, ?_, ht'B, hadj'⟩
                    · intro w hw
                      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
                      rcases hw with rfl | hw'
                      · exact Or.inl rfl
                      · exact Or.inr (hsub' hw')
                    · intro w hw
                      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                      rcases hw with rfl | hw'
                      · exact ⟨hnoA w (by simp), hs1⟩
                      · exact hclean w hw'
              obtain ⟨s', t', r', hsub', hclean, ht'B, hadj'⟩ := hfirstB q' hzB hy hretA
              refine ⟨r'.support.toFinset, ⟨z, by simp⟩, walk_support_connected r', ?_, ?_, ?_,
                ⟨x, hx, z, by simp, hxz⟩, ⟨t', ht'B, s', by simp, hadj'.symm⟩⟩
              · intro w hw
                have := hsub' (List.mem_toFinset.mp hw)
                simp [this]
              · rw [Finset.disjoint_right]
                intro w hw; exact (hclean w (List.mem_toFinset.mp hw)).1
              · rw [Finset.disjoint_right]
                intro w hw; exact (hclean w (List.mem_toFinset.mp hw)).2
  exact aux p.length p le_rfl hu hv

/-- Discrete Intermediate Value Theorem along a walk: if `f` changes by at most `step ≥ 0`
along every edge of `p : Γ.Walk u v`, and `f u ≤ t ≤ f v`, then there exists `w ∈ p.support`
with `t ≤ f w ≤ t + step` (and symmetrically `t - step ≤ f w ≤ t`). -/
theorem walk_discrete_ivt {n : ℕ} {Γ : SimpleGraph (Fin n)} {f : Fin n → ℝ} {step : ℝ}
    (hstep : 0 ≤ step)
    (hlip : ∀ a b : Fin n, Γ.Adj a b → |f a - f b| ≤ step) :
    ∀ {u v : Fin n} (p : Γ.Walk u v) (t : ℝ),
      f u ≤ t → t ≤ f v → ∃ w ∈ p.support, t ≤ f w ∧ f w ≤ t + step
  | _, _, .nil, t, h1, h2 => ⟨_, by simp, h2, by linarith⟩
  | _, _, .cons (u := a) (v := b) hab p, t, h1, h2 => by
    by_cases hbt : t ≤ f b
    · have hd := hlip a b hab
      have hba : f b - f a ≤ step := (le_abs_self _).trans (by rwa [abs_sub_comm])
      exact ⟨b, by simp, hbt, by linarith⟩
    · obtain ⟨w, hw, hwt1, hwt2⟩ := walk_discrete_ivt hstep hlip p t (le_of_not_ge hbt) h2
      exact ⟨w, by simp [hw], hwt1, hwt2⟩

/-- Closed metric balls `{w | Γ.Reachable s w ∧ vertexDist Γ ℓ s w ≤ R}` are connected. -/
theorem closedBall_connected {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (s : Fin n) {R : ℝ} (hR : 0 ≤ R) (B : Finset (Fin n))
    (hB : ∀ w : Fin n, w ∈ B ↔ Γ.Reachable s w ∧ vertexDist Γ ℓ s w ≤ R) :
    (Γ.induce {w : Fin n | w ∈ B}).Connected := by
  classical
  have hsB : s ∈ B := (hB s).mpr ⟨SimpleGraph.Reachable.refl s, by rw [vertexDist_self Γ hℓ s]; exact hR⟩
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨s, hsB⟩⟩
  have hto_s : ∀ x : {w : Fin n // w ∈ B},
      (Γ.induce {w : Fin n | w ∈ B}).Reachable ⟨s, hsB⟩ x := by
    intro x
    have hx := (hB x.1).mp x.2
    obtain ⟨p, _, hp_len⟩ := exists_shortest_walk Γ hℓ hx.1
    refine walk_induce_of_subset p hsB x.2 fun w hw => ?_
    have hsp := shortest_walk_split Γ hℓ p hp_len hw
    refine (hB w).mpr ⟨(p.takeUntil w hw).reachable, ?_⟩
    have hnn := vertexDist_nonneg Γ hℓ w x.1
    linarith [hsp.2.2, hx.2]
  exact (hto_s a).symm.trans (hto_s b)

/-- Connected component of `x ∈ S` inside `Γ.induce {w | w ∈ S}`, as a `Finset (Fin n)`. -/
noncomputable def subsetComp {n : ℕ} (Γ : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : Finset (Fin n) := by
  classical
  exact if hx : x ∈ S then
    Finset.univ.filter fun w => ∃ hw : w ∈ S,
      (Γ.induce {y : Fin n | y ∈ S}).Reachable ⟨x, hx⟩ ⟨w, hw⟩
  else ∅

theorem mem_subsetComp_self {n : ℕ} (Γ : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ S) : x ∈ subsetComp Γ S x := by
  classical
  simp only [subsetComp, dif_pos hx, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx, SimpleGraph.Reachable.refl _⟩

theorem subsetComp_subset {n : ℕ} (Γ : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    subsetComp Γ S x ⊆ S := by
  classical
  intro w hw
  unfold subsetComp at hw
  split_ifs at hw with hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw.1
  · exact False.elim (Finset.notMem_empty w hw)

theorem subsetComp_eq_of_mem {n : ℕ} (Γ : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {x y : Fin n} (hy : y ∈ subsetComp Γ S x) :
    subsetComp Γ S y = subsetComp Γ S x := by
  classical
  unfold subsetComp at hy ⊢
  split_ifs at hy with hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hyS, hxy⟩ := hy
    rw [dif_pos hyS, dif_pos hx]
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hwS, hyw⟩ => ⟨hwS, hxy.trans hyw⟩, fun ⟨hwS, hxw⟩ => ⟨hwS, hxy.symm.trans hxw⟩⟩
  · exact False.elim (Finset.notMem_empty y hy)

theorem subsetComp_connected {n : ℕ} (Γ : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ S) :
    (Γ.induce {w : Fin n | w ∈ subsetComp Γ S x}).Connected := by
  classical
  have hxC : x ∈ subsetComp Γ S x := mem_subsetComp_self Γ hx
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨x, hxC⟩⟩
  have hto_x : ∀ z : {w : Fin n // w ∈ subsetComp Γ S x},
      (Γ.induce {w : Fin n | w ∈ subsetComp Γ S x}).Reachable ⟨x, hxC⟩ z := by
    intro z
    have hz := z.2
    simp only [subsetComp, dif_pos hx, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hzS, ⟨p⟩⟩ := hz
    have hlift : ∀ {u v : {w : Fin n // w ∈ S}}
        (q : (Γ.induce {w : Fin n | w ∈ S}).Walk u v)
        (hu : u.1 ∈ subsetComp Γ S x),
        ∃ hv : v.1 ∈ subsetComp Γ S x,
          (Γ.induce {w : Fin n | w ∈ subsetComp Γ S x}).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      intro u v q
      induction q with
      | nil => intro hu; exact ⟨hu, SimpleGraph.Reachable.refl _⟩
      | @cons u₁ u₂ _ hstep _ ih =>
        intro hu1
        have hu1' := hu1
        simp only [subsetComp, dif_pos hx, Finset.mem_filter, Finset.mem_univ, true_and] at hu1'
        have hu2 : u₂.1 ∈ subsetComp Γ S x := by
          simp only [subsetComp, dif_pos hx, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨u₂.2, hu1'.2.trans (SimpleGraph.Adj.reachable hstep)⟩
        obtain ⟨hv, hrest⟩ := ih hu2
        exact ⟨hv, (show (Γ.induce {w : Fin n | w ∈ subsetComp Γ S x}).Adj
          ⟨u₁.1, hu1⟩ ⟨u₂.1, hu2⟩ from hstep).reachable.trans hrest⟩
    obtain ⟨_, hreach⟩ := hlift p hxC
    exact hreach
  exact (hto_x a).symm.trans (hto_x b)

/-- Closed boundary property of `subsetComp`: any `S`-vertex adjacent to `subsetComp Γ S x`
belongs to `subsetComp Γ S x`. -/
theorem subsetComp_closed_adj {n : ℕ} (Γ : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {x u v : Fin n} (hu : u ∈ subsetComp Γ S x) (hv : v ∈ S) (hadj : Γ.Adj u v) :
    v ∈ subsetComp Γ S x := by
  classical
  unfold subsetComp at hu ⊢
  split_ifs at hu with hx
  · rw [dif_pos hx]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hv, hu.2.trans (show (Γ.induce {w : Fin n | w ∈ S}).Adj ⟨u, hu.1⟩ ⟨v, hv⟩ from hadj).reachable⟩
  · exact False.elim (Finset.notMem_empty u hu)

/-! ### 1.2 Heavy-Vertex Peeling & Reduction to Connected Light Subgraphs (`V_≤`) -/

/-- **Heavy-Vertex Peeling Lemma**: if `ℓ v > 2 r`, then every neighbor `u` of `v` has edge
length `(ℓ v + ℓ u) / 2 > r`, so the closed `r`-ball around `v` is the singleton `{v}`. -/
theorem heavyVertex_ball_singleton {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ w, 0 ≤ ℓ w) {r : ℝ} {v u : Fin n} (hv : 2 * r < ℓ v)
    (hreach : Γ.Reachable v u) (hd : vertexDist Γ ℓ v u ≤ r) : u = v := by
  obtain ⟨p, _, hp_eq⟩ := exists_shortest_walk Γ hℓ hreach
  cases p with
  | nil => rfl
  | @cons _ b _ hvb p' =>
    unfold vertexPathLen at hp_eq
    have h1 := vertexPathLen_nonneg hℓ p'
    have h2 := hℓ b
    linarith

/-- Any walk in `Γ` starting at `v` of length `≤ r` stays inside `V_≤ := {w | ℓ w ≤ 2 * r}`
whenever `v ∈ V_≤` (since entering any heavy vertex `ℓ w > 2 * r` already costs `> r`!). -/
theorem walk_stays_light {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ w, 0 ≤ ℓ w) {r : ℝ} :
    ∀ {u v : Fin n} (p : Γ.Walk u v),
      ℓ u ≤ 2 * r → vertexPathLen ℓ p ≤ r → ∀ w ∈ p.support, ℓ w ≤ 2 * r
  | _, _, .nil, hu, _, w, hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | _, _, .cons (u := a) (v := b) hab p, ha, hlen, w, hw => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    unfold vertexPathLen at hlen
    have hp_nn := vertexPathLen_nonneg hℓ p
    have hb : ℓ b ≤ 2 * r := by linarith [hℓ a]
    rcases hw with rfl | hw'
    · exact ha
    · exact walk_stays_light hℓ p hb (by linarith [hℓ a, hℓ b]) w hw'

/-- **General Reduction to Connected Light Components**:
given `r > 0`, `Δ ≥ 0`, `τ ≥ 1`, if EVERY connected component `C` of `Γ[V_≤]` (`V_≤ = {v | ℓ v ≤ 2 r}`)
admits a sparse cover of weak diameter `≤ Δ` (in `C`!) covering every `r`-ball of `C` with
overlap `≤ τ`, then `(Γ, ℓ)` admits a sparse cover of weak diameter `≤ Δ` covering every `r`-ball
of `(Γ, ℓ)` with overlap `≤ τ` (by taking the union over all connected components of `Γ[V_≤]`
plus singleton clusters `{v}` for heavy vertices `v ∉ V_≤`). -/
theorem sparseCover_of_light_components {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ w, 0 ≤ ℓ w) {Δ σ : ℝ} (hΔ : 0 ≤ Δ) (hσ : 0 < σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcomp :
      let r := Δ / σ
      let Vlight : Finset (Fin n) := Finset.univ.filter fun w => ℓ w ≤ 2 * r
      ∀ (C : Finset (Fin n)) (x₀ : Fin n) (hx₀ : x₀ ∈ Vlight),
        C = subsetComp Γ Vlight x₀ →
        ∀ (k : ℕ) (ι : Fin k ↪ Fin n),
          (∀ i : Fin k, ι i ∈ C) → (∀ w ∈ C, ∃ i : Fin k, ι i = w) →
          ∃ (m : ℕ) (F : Fin m → Finset (Fin k)),
            (∀ i : Fin m, ∀ u ∈ F i, ∀ v ∈ F i,
              (Γ.comap ι).Reachable u v ∧ vertexDist (Γ.comap ι) (ℓ ∘ ι) u v ≤ Δ) ∧
            (∀ v : Fin k, ∃ i : Fin m, ∀ u : Fin k,
              (Γ.comap ι).Reachable v u → vertexDist (Γ.comap ι) (ℓ ∘ ι) v u ≤ r → u ∈ F i) ∧
            (∀ v : Fin k, (Finset.univ.filter fun i : Fin m => v ∈ F i).card ≤ τ)) :
    ∃ (m : ℕ) (C : Fin m → Finset (Fin n)),
      (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
      (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
        Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / σ → u ∈ C i) ∧
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin m => v ∈ C i).card ≤ τ) := by
  classical
  set r := Δ / σ
  set Vlight : Finset (Fin n) := Finset.univ.filter fun w => ℓ w ≤ 2 * r
  set Vheavy : Finset (Fin n) := Finset.univ.filter fun w => ¬ ℓ w ≤ 2 * r
  -- Collect distinct connected components of `Vlight`.
  let Comps : Finset (Finset (Fin n)) := Vlight.image (subsetComp Γ Vlight)
  -- For each component `C ∈ Comps`, pull back a cover of `C` into `Finset (Fin n)`.
  have hC_cover : ∀ C ∈ Comps,
      ∃ (mC : ℕ) (FC : Fin mC → Finset (Fin n)),
        (∀ i : Fin mC, FC i ⊆ C) ∧
        (∀ i : Fin mC, ∀ u ∈ FC i, ∀ v ∈ FC i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
        (∀ v ∈ C, ∃ i : Fin mC, ∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ r → u ∈ FC i) ∧
        (∀ v : Fin n, (Finset.univ.filter fun i : Fin mC => v ∈ FC i).card ≤ τ) := by
    intro C hC
    obtain ⟨x₀, hx₀, hC_eq⟩ := Finset.mem_image.mp hC
    let eC : {w : Fin n // w ∈ C} ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
    let ι : Fin C.card ↪ Fin n := ⟨fun i => (eC.symm i).1, fun i j h => eC.symm.injective (Subtype.ext h)⟩
    have hι_mem : ∀ i : Fin C.card, ι i ∈ C := fun i => (eC.symm i).2
    have hι_surj : ∀ w ∈ C, ∃ i : Fin C.card, ι i = w := fun w hw =>
      ⟨eC ⟨w, hw⟩, congrArg Subtype.val (eC.symm_apply_apply ⟨w, hw⟩)⟩
    obtain ⟨mC, F, hdiam, hcov, hov⟩ := hcomp C x₀ hx₀ hC_eq.symm C.card ι hι_mem hι_surj
    refine ⟨mC, fun i => (F i).image ι, ?_, ?_, ?_, ?_⟩
    · intro i w hw
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
      exact hι_mem a
    · intro i u hu v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hreach_sub, hdist_sub⟩ := hdiam i a ha b hb
      obtain ⟨p, _, hp_len⟩ := exists_shortest_walk (Γ.comap ι) (fun z => hℓ (ι z)) hreach_sub
      -- Map walk `p` in `Γ.comap ι` to a walk in `Γ` of identical `vertexPathLen`.
      have hmap : ∀ {x y : Fin C.card} (q : (Γ.comap ι).Walk x y),
          ∃ q' : Γ.Walk (ι x) (ι y), vertexPathLen ℓ q' = vertexPathLen (ℓ ∘ ι) q := by
        intro x y q
        induction q with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons x₁ x₂ _ hstep _ ih =>
          obtain ⟨q', hq'⟩ := ih
          exact ⟨SimpleGraph.Walk.cons hstep q', by simp [vertexPathLen, hq']⟩
      obtain ⟨p', hp'⟩ := hmap p
      change vertexPathLen (ℓ ∘ ι) p = vertexDist (Γ.comap ι) (ℓ ∘ ι) a b at hp_len
      exact ⟨p'.reachable, (vertexDist_le_walkLen Γ hℓ p').trans (by linarith)⟩
    · intro v hvC
      obtain ⟨a, rfl⟩ := hι_surj v hvC
      obtain ⟨i, hi⟩ := hcov a
      refine ⟨i, fun u hreach hd => ?_⟩
      obtain ⟨p, _, hp_len⟩ := exists_shortest_walk Γ hℓ hreach
      have hv_light : ℓ (ι a) ≤ 2 * r :=
        (Finset.mem_filter.mp (subsetComp_subset Γ Vlight x₀ (hC_eq ▸ hvC))).2
      have hp_light : ∀ w ∈ p.support, w ∈ Vlight := fun w hw => by
        simp only [Vlight, Finset.mem_filter, Finset.mem_univ, true_and]
        exact walk_stays_light hℓ p hv_light (hp_len ▸ hd) w hw
      -- Since `p` stays in `Vlight` and starts in `C = subsetComp Γ Vlight x₀`, every vertex of `p` stays in `C`!
      have hp_inC : ∀ w ∈ p.support, w ∈ C := by
        have hstep : ∀ {s t : Fin n} (q : Γ.Walk s t),
            s ∈ C → (∀ w ∈ q.support, w ∈ Vlight) → ∀ w ∈ q.support, w ∈ C := by
          intro s t q
          induction q with
          | nil => intro hs _ w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; rwa [hw]
          | @cons s₁ s₂ _ h12 q₁ ih =>
            intro hs1 hsub w hw
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
            have hs2C : s₂ ∈ C := by
              rw [← hC_eq] at hs1 ⊢
              exact subsetComp_closed_adj Γ hs1 (hsub s₂ (by simp)) h12
            rcases hw with rfl | hw'
            · exact hs1
            · exact ih hs2C (fun z hz => hsub z (by simp [hz])) w hw'
        exact hstep p hvC hp_light
      -- Pull `p` back into `Γ.comap ι`!
      have hpull : ∀ {s t : Fin n} (q : Γ.Walk s t) (hs : s ∈ C) (ht : t ∈ C),
          (∀ w ∈ q.support, w ∈ C) →
          ∃ q' : (Γ.comap ι).Walk (eC ⟨s, hs⟩) (eC ⟨t, ht⟩),
            vertexPathLen (ℓ ∘ ι) q' = vertexPathLen ℓ q := by
        intro s t q
        induction q with
        | nil =>
          intro hs ht _
          exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons s₁ s₂ t₁ h12 q₁ ih =>
          intro hs1 ht1 hsub
          have hs2 : s₂ ∈ C := hsub s₂ (by simp)
          obtain ⟨q', hq'⟩ := ih hs2 ht1 (fun w hw => hsub w (by simp [hw]))
          have hadj : (Γ.comap ι).Adj (eC ⟨s₁, hs1⟩) (eC ⟨s₂, hs2⟩) := by
            change Γ.Adj (ι (eC ⟨s₁, hs1⟩)) (ι (eC ⟨s₂, hs2⟩))
            simp only [ι, Function.Embedding.coeFn_mk, eC.symm_apply_apply]
            exact h12
          refine ⟨SimpleGraph.Walk.cons hadj q', ?_⟩
          simp only [vertexPathLen, Function.comp_apply, hq']
          have h1 : ι (eC ⟨s₁, hs1⟩) = s₁ := congrArg Subtype.val (eC.symm_apply_apply ⟨s₁, hs1⟩)
          have h2 : ι (eC ⟨s₂, hs2⟩) = s₂ := congrArg Subtype.val (eC.symm_apply_apply ⟨s₂, hs2⟩)
          rw [h1, h2]
      have huC : u ∈ C := hp_inC u (by simp)
      obtain ⟨p', hp'⟩ := hpull p hvC huC hp_inC
      have ha_eq : eC ⟨ι a, hvC⟩ = a := by
        apply eC.symm.injective
        apply Subtype.ext
        exact congrArg Subtype.val (eC.symm_apply_apply ⟨ι a, hvC⟩)
      have hdist_p' : vertexDist (Γ.comap ι) (ℓ ∘ ι) (eC ⟨ι a, hvC⟩) (eC ⟨u, huC⟩) ≤ r := by
        have h1 : vertexDist (Γ.comap ι) (ℓ ∘ ι) (eC ⟨ι a, hvC⟩) (eC ⟨u, huC⟩) ≤
            vertexPathLen (ℓ ∘ ι) p' := vertexDist_le_walkLen (Γ.comap ι) (fun z => hℓ (ι z)) p'
        linarith
      have hreach_p' : (Γ.comap ι).Reachable a (eC ⟨u, huC⟩) := ha_eq ▸ p'.reachable
      rw [ha_eq] at hdist_p'
      have hmem := hi (eC ⟨u, huC⟩) hreach_p' hdist_p'
      have hu_eq : ι (eC ⟨u, huC⟩) = u := congrArg Subtype.val (eC.symm_apply_apply ⟨u, huC⟩)
      exact hu_eq ▸ Finset.mem_image_of_mem ι hmem
    · intro v
      by_cases hvC : v ∈ C
      · obtain ⟨a, rfl⟩ := hι_surj v hvC
        have hfilt : (Finset.univ.filter fun i : Fin mC => ι a ∈ (F i).image ι) =
            Finset.univ.filter fun i : Fin mC => a ∈ F i := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨b, hb, hba⟩ => by rwa [← ι.injective hba], fun ha => ⟨a, ha, rfl⟩⟩
        rw [hfilt]; exact hov a
      · have hfilt : (Finset.univ.filter fun i : Fin mC => v ∈ (F i).image ι) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Finset.mem_image, not_exists, not_and]
          intro a _ hva; exact hvC (hva ▸ hι_mem a)
        rw [hfilt, Finset.card_empty]; exact Nat.zero_le _
  -- Assemble all clusters across `Comps` plus singletons for `Vheavy`.
  let mOf (C : {C : Finset (Fin n) // C ∈ Comps}) : ℕ := Classical.choose (hC_cover C.1 C.2)
  let FOf (C : {C : Finset (Fin n) // C ∈ Comps}) : Fin (mOf C) → Finset (Fin n) :=
    Classical.choose (Classical.choose_spec (hC_cover C.1 C.2))
  have hFOf : ∀ C : {C : Finset (Fin n) // C ∈ Comps},
      (∀ i, FOf C i ⊆ C.1) ∧
      (∀ i, ∀ u ∈ FOf C i, ∀ v ∈ FOf C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
      (∀ v ∈ C.1, ∃ i, ∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ r → u ∈ FOf C i) ∧
      (∀ v : Fin n, (Finset.univ.filter fun i => v ∈ FOf C i).card ≤ τ) :=
    fun C => Classical.choose_spec (Classical.choose_spec (hC_cover C.1 C.2))
  let Idx := (Σ C : {C : Finset (Fin n) // C ∈ Comps}, Fin (mOf C)) ⊕ {v : Fin n // v ∈ Vheavy}
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let Clust : Idx → Finset (Fin n)
    | Sum.inl ⟨C, i⟩ => FOf C i
    | Sum.inr ⟨v, _⟩ => {v}
  refine ⟨Fintype.card Idx, fun idx => Clust (eIdx.symm idx), ?_, ?_, ?_⟩
  · intro idx u hu v hv
    dsimp only at hu hv
    cases h : eIdx.symm idx with
    | inl ci =>
      rw [h] at hu hv
      exact (hFOf ci.1).2.1 ci.2 u hu v hv
    | inr w =>
      rw [h] at hu hv
      simp only [Clust, Finset.mem_singleton] at hu hv
      subst hu hv
      exact ⟨SimpleGraph.Reachable.refl _, by rw [vertexDist_self Γ hℓ]; exact hΔ⟩
  · intro v
    by_cases hvL : v ∈ Vlight
    · let C : {C : Finset (Fin n) // C ∈ Comps} :=
        ⟨subsetComp Γ Vlight v, Finset.mem_image_of_mem _ hvL⟩
      obtain ⟨i, hi⟩ := (hFOf C).2.2.1 v (mem_subsetComp_self Γ hvL)
      refine ⟨eIdx (Sum.inl ⟨C, i⟩), fun u hreach hd => ?_⟩
      simpa [eIdx.symm_apply_apply, Clust] using hi u hreach hd
    · have hvH : v ∈ Vheavy := by
        simp only [Vheavy, Vlight, Finset.mem_filter, Finset.mem_univ, true_and] at hvL ⊢
        exact hvL
      refine ⟨eIdx (Sum.inr ⟨v, hvH⟩), fun u hreach hd => ?_⟩
      simp only [eIdx.symm_apply_apply, Clust, Finset.mem_singleton]
      have hgt : 2 * r < ℓ v := by
        simp only [Vlight, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvL
        exact hvL
      exact heavyVertex_ball_singleton Γ hℓ hgt hreach hd
  · intro v
    -- Rewrite card over `Fin (Fintype.card Idx)` to card over `Idx`.
    have hbij : (Finset.univ.filter fun idx : Fin (Fintype.card Idx) => v ∈ Clust (eIdx.symm idx)).card =
        (Finset.univ.filter fun x : Idx => v ∈ Clust x).card := by
      refine Finset.card_bij (fun idx _ => eIdx.symm idx) ?_ ?_ ?_
      · intro idx hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact eIdx.symm.injective h
      · intro x hx
        refine ⟨eIdx x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eIdx.symm_apply_apply x⟩
        rw [eIdx.symm_apply_apply]
        exact (Finset.mem_filter.mp hx).2
    rw [hbij]
    by_cases hvL : v ∈ Vlight
    · -- `v ∈ Vlight`: belongs ONLY to clusters from the unique component `C_v = subsetComp Γ Vlight v`!
      let Cv : {C : Finset (Fin n) // C ∈ Comps} :=
        ⟨subsetComp Γ Vlight v, Finset.mem_image_of_mem _ hvL⟩
      have hcard_le : (Finset.univ.filter fun x : Idx => v ∈ Clust x).card ≤
          (Finset.univ.filter fun i : Fin (mOf Cv) => v ∈ FOf Cv i).card := by
        refine Finset.card_le_card_of_injOn (fun x =>
          match x with
          | Sum.inl ⟨C, i⟩ => if h : C = Cv then h ▸ i else
              -- unreachable since `v ∈ FOf C i ⊆ C.1` forces `C = Cv`
              (by
                have := (hFOf Cv).2.2.1 v (mem_subsetComp_self Γ hvL)
                exact Classical.choose this)
          | Sum.inr _ => Classical.choose ((hFOf Cv).2.2.1 v (mem_subsetComp_self Γ hvL))) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          cases x with
          | inl ci =>
            rcases ci with ⟨C, i⟩
            have hvC : v ∈ C.1 := (hFOf C).1 i hx
            obtain ⟨y, hy, hCeq⟩ := Finset.mem_image.mp C.2
            have hCv_eq : C = Cv := Subtype.ext (by
              rw [← hCeq] at hvC ⊢
              exact (subsetComp_eq_of_mem Γ hvC).symm)
            subst hCv_eq
            simpa using hx
          | inr w =>
            simp only [Clust, Finset.mem_singleton] at hx
            have hwH := w.2
            simp only [Vheavy, Vlight, Finset.mem_filter, Finset.mem_univ, true_and] at hvL hwH
            exact False.elim (hwH (hx ▸ hvL))
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          cases x₁ with
          | inr w =>
            simp only [Clust, Finset.mem_singleton] at hx₁
            have hwH := w.2
            simp only [Vheavy, Vlight, Finset.mem_filter, Finset.mem_univ, true_and] at hvL hwH
            exact False.elim (hwH (hx₁ ▸ hvL))
          | inl ci₁ =>
            cases x₂ with
            | inr w =>
              simp only [Clust, Finset.mem_singleton] at hx₂
              have hwH := w.2
              simp only [Vheavy, Vlight, Finset.mem_filter, Finset.mem_univ, true_and] at hvL hwH
              exact False.elim (hwH (hx₂ ▸ hvL))
            | inl ci₂ =>
              have h1 : ci₁.1 = Cv := Subtype.ext (by
                have hvC := (hFOf ci₁.1).1 ci₁.2 hx₁
                obtain ⟨y, _, hCeq⟩ := Finset.mem_image.mp ci₁.1.2
                rw [← hCeq] at hvC ⊢; exact (subsetComp_eq_of_mem Γ hvC).symm)
              have h2 : ci₂.1 = Cv := Subtype.ext (by
                have hvC := (hFOf ci₂.1).1 ci₂.2 hx₂
                obtain ⟨y, _, hCeq⟩ := Finset.mem_image.mp ci₂.1.2
                rw [← hCeq] at hvC ⊢; exact (subsetComp_eq_of_mem Γ hvC).symm)
              rcases ci₁ with ⟨C₁, i₁⟩; rcases ci₂ with ⟨C₂, i₂⟩
              dsimp only at h1 h2 heq
              subst h1 h2
              simp only [↓reduceDIte] at heq
              rw [heq]
      exact hcard_le.trans ((hFOf Cv).2.2.2 v)
    · -- `v ∈ Vheavy`: belongs ONLY to its single singleton cluster `{v}`, so card `= 1 ≤ τ`!
      have hvH : v ∈ Vheavy := by
        simp only [Vheavy, Vlight, Finset.mem_filter, Finset.mem_univ, true_and] at hvL ⊢
        exact hvL
      have hsub : (Finset.univ.filter fun x : Idx => v ∈ Clust x) ⊆ {Sum.inr ⟨v, hvH⟩} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_singleton]
        cases x with
        | inl ci =>
          have hvC := (hFOf ci.1).1 ci.2 hx
          obtain ⟨y, _, hCeq⟩ := Finset.mem_image.mp ci.1.2
          have hvL' : v ∈ Vlight := subsetComp_subset Γ Vlight y (hCeq ▸ hvC)
          exact False.elim (hvL hvL')
        | inr w =>
          simp only [Clust, Finset.mem_singleton] at hx
          exact congrArg Sum.inr (Subtype.ext hx.symm)
      exact (Finset.card_le_card hsub).trans (by simp [hτ])

/-! ## Section 2: Reusable Strip Machinery, Fat-Minor Constructors, and `K_3` Theorem -/

/-- Monotone threshold splitting on a shortest simple path `p : Γ.Walk s₀ x`:
given `0 ≤ t ≤ vertexDist Γ ℓ s₀ x` and edge bound `eMax ≥ 0`, there exists a vertex
`v ∈ p.support` (the first vertex along `p` at distance `≥ t` from `s₀`) such that:
1. `t ≤ vertexDist Γ ℓ s₀ v ≤ t + eMax`;
2. every vertex `w ∈ (p.takeUntil v hv).support` with `w ≠ v` has `vertexDist Γ ℓ s₀ w < t`;
3. every vertex `w ∈ (p.dropUntil v hv).support` has `t ≤ vertexDist Γ ℓ s₀ w`. -/
theorem shortest_walk_first_ge {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {eMax : ℝ} (heMax : 0 ≤ eMax)
    (hedge : ∀ a b : Fin n, Γ.Adj a b → (ℓ a + ℓ b) / 2 ≤ eMax)
    {s₀ x : Fin n} (p : Γ.Walk s₀ x) (hp_path : p.IsPath)
    (hp : vertexPathLen ℓ p = vertexDist Γ ℓ s₀ x)
    {t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ vertexDist Γ ℓ s₀ x) :
    ∃ (v : Fin n) (hv : v ∈ p.support),
      t ≤ vertexDist Γ ℓ s₀ v ∧
      vertexDist Γ ℓ s₀ v ≤ t + eMax ∧
      (∀ w ∈ (p.takeUntil v hv).support, w ≠ v → vertexDist Γ ℓ s₀ w < t) ∧
      (∀ w ∈ (p.dropUntil v hv).support, t ≤ vertexDist Γ ℓ s₀ w) := by
  classical
  have aux : ∀ {u x' : Fin n} (q : Γ.Walk u x'),
      q.IsPath →
      (∀ w (hw : w ∈ q.support),
        vertexDist Γ ℓ s₀ w = vertexDist Γ ℓ s₀ u + vertexPathLen ℓ (q.takeUntil w hw)) →
      vertexDist Γ ℓ s₀ u ≤ t + eMax →
      t ≤ vertexDist Γ ℓ s₀ x' →
      ∃ (v : Fin n) (hv : v ∈ q.support),
        t ≤ vertexDist Γ ℓ s₀ v ∧
        vertexDist Γ ℓ s₀ v ≤ t + eMax ∧
        (∀ w ∈ (q.takeUntil v hv).support, w ≠ v → vertexDist Γ ℓ s₀ w < t) ∧
        (∀ w ∈ (q.dropUntil v hv).support, t ≤ vertexDist Γ ℓ s₀ w) := by
    intro u x' q
    induction q with
    | @nil z =>
      intro _ _ hle htx'
      refine ⟨z, by simp, htx', hle, ?_, ?_⟩
      · intro w hw hne
        have hw' := SimpleGraph.Walk.support_takeUntil_subset SimpleGraph.Walk.nil (by simp) hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
        exact False.elim (hne hw')
      · intro w hw
        have hw' := SimpleGraph.Walk.support_dropUntil_subset SimpleGraph.Walk.nil (by simp) hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
        exact hw' ▸ htx'
    | @cons a b y hab q' ih =>
      intro hpath hadd hle htx'
      have ha_not_q' : a ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff hab q').mp hpath |>.2
      have hq'_path : q'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hab q').mp hpath |>.1
      by_cases hat : t ≤ vertexDist Γ ℓ s₀ a
      · refine ⟨a, by simp, hat, hle, ?_, ?_⟩
        · intro w hw hne
          simp [SimpleGraph.Walk.takeUntil] at hw
          exact False.elim (hne hw)
        · intro w hw
          have hw_sup : w ∈ (SimpleGraph.Walk.cons hab q').support :=
            SimpleGraph.Walk.support_dropUntil_subset _ _ hw
          have h1 := hadd w hw_sup
          have hnn := vertexPathLen_nonneg hℓ ((SimpleGraph.Walk.cons hab q').takeUntil w hw_sup)
          linarith
      · push Not at hat
        have hb_mem : b ∈ (SimpleGraph.Walk.cons hab q').support := by simp
        have hb_eq : vertexDist Γ ℓ s₀ b = vertexDist Γ ℓ s₀ a + (ℓ a + ℓ b) / 2 := by
          have h1 := hadd b hb_mem
          have h2 : vertexPathLen ℓ ((SimpleGraph.Walk.cons hab q').takeUntil b hb_mem) =
              (ℓ a + ℓ b) / 2 := by
            conv_lhs => unfold SimpleGraph.Walk.takeUntil; rw [dif_neg hab.ne]
            have hnil : q'.takeUntil b (SimpleGraph.Walk.start_mem_support q') = SimpleGraph.Walk.nil := by
              cases q' <;> simp [SimpleGraph.Walk.takeUntil]
            simp only [vertexPathLen, hnil, add_zero]
          linarith
        have hble : vertexDist Γ ℓ s₀ b ≤ t + eMax := by
          linarith [hedge a b hab]
        have hadd' : ∀ w (hw : w ∈ q'.support),
            vertexDist Γ ℓ s₀ w = vertexDist Γ ℓ s₀ b + vertexPathLen ℓ (q'.takeUntil w hw) := by
          intro w hw
          have hwa : a ≠ w := fun h => ha_not_q' (h ▸ hw)
          have hw' : w ∈ (SimpleGraph.Walk.cons hab q').support := by simp [hw]
          have h1 := hadd w hw'
          have h2 : vertexPathLen ℓ ((SimpleGraph.Walk.cons hab q').takeUntil w hw') =
              (ℓ a + ℓ b) / 2 + vertexPathLen ℓ (q'.takeUntil w hw) := by
            conv_lhs => unfold SimpleGraph.Walk.takeUntil; rw [dif_neg hwa]
            rfl
          linarith
        obtain ⟨v, hv, hvt1, hvt2, hpre, hpost⟩ := ih hq'_path hadd' hble htx'
        have hva : a ≠ v := fun h => ha_not_q' (h ▸ hv)
        have hv' : v ∈ (SimpleGraph.Walk.cons hab q').support := by simp [hv]
        refine ⟨v, hv', hvt1, hvt2, ?_, ?_⟩
        · intro w hw hne
          unfold SimpleGraph.Walk.takeUntil at hw
          rw [dif_neg hva] at hw
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact hat
          · exact hpre w hw' hne
        · intro w hw
          unfold SimpleGraph.Walk.dropUntil at hw
          rw [dif_neg hva] at hw
          exact hpost w hw
  have hadd0 : ∀ w (hw : w ∈ p.support),
      vertexDist Γ ℓ s₀ w = vertexDist Γ ℓ s₀ s₀ + vertexPathLen ℓ (p.takeUntil w hw) := by
    intro w hw
    have hsp := shortest_walk_split Γ hℓ p hp hw
    rw [vertexDist_self Γ hℓ s₀, zero_add, hsp.1]
  have hs0_le : vertexDist Γ ℓ s₀ s₀ ≤ t + eMax := by
    rw [vertexDist_self Γ hℓ s₀]; linarith
  exact aux p hp_path hadd0 hs0_le htx

/-- Convenient constructor for a `K`-fat `K_3`-minor on a connected graph `Γ` (with `0 ≤ K`).
Since `0 ≤ K`, strict `> K` distance separation automatically implies disjointness! -/
theorem mkKFatK3Minor {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (hconn : Γ.Connected) {K : ℝ} (hK : 0 ≤ K)
    (B0 B1 B2 E01 E02 E12 : Finset (Fin n))
    (hB0 : B0.Nonempty ∧ (Γ.induce {v | v ∈ B0}).Connected)
    (hB1 : B1.Nonempty ∧ (Γ.induce {v | v ∈ B1}).Connected)
    (hB2 : B2.Nonempty ∧ (Γ.induce {v | v ∈ B2}).Connected)
    (hE01 : E01.Nonempty ∧ (Γ.induce {v | v ∈ E01}).Connected)
    (hE02 : E02.Nonempty ∧ (Γ.induce {v | v ∈ E02}).Connected)
    (hE12 : E12.Nonempty ∧ (Γ.induce {v | v ∈ E12}).Connected)
    (hdisj01 : Disjoint B0 E01 ∧ Disjoint B1 E01)
    (hdisj02 : Disjoint B0 E02 ∧ Disjoint B2 E02)
    (hdisj12 : Disjoint B1 E12 ∧ Disjoint B2 E12)
    (hadj01 : (∃ u ∈ B0, ∃ x ∈ E01, Γ.Adj u x) ∧ (∃ u ∈ B1, ∃ x ∈ E01, Γ.Adj u x))
    (hadj02 : (∃ u ∈ B0, ∃ x ∈ E02, Γ.Adj u x) ∧ (∃ u ∈ B2, ∃ x ∈ E02, Γ.Adj u x))
    (hadj12 : (∃ u ∈ B1, ∃ x ∈ E12, Γ.Adj u x) ∧ (∃ u ∈ B2, ∃ x ∈ E12, Γ.Adj u x))
    (hBB01 : ∀ u ∈ B0, ∀ v ∈ B1, K < vertexDist Γ ℓ u v)
    (hBB02 : ∀ u ∈ B0, ∀ v ∈ B2, K < vertexDist Γ ℓ u v)
    (hBB12 : ∀ u ∈ B1, ∀ v ∈ B2, K < vertexDist Γ ℓ u v)
    (hBE01_2 : ∀ u ∈ B2, ∀ v ∈ E01, K < vertexDist Γ ℓ u v)
    (hBE02_1 : ∀ u ∈ B1, ∀ v ∈ E02, K < vertexDist Γ ℓ u v)
    (hBE12_0 : ∀ u ∈ B0, ∀ v ∈ E12, K < vertexDist Γ ℓ u v)
    (hEE01_02 : ∀ u ∈ E01, ∀ v ∈ E02, K < vertexDist Γ ℓ u v)
    (hEE01_12 : ∀ u ∈ E01, ∀ v ∈ E12, K < vertexDist Γ ℓ u v)
    (hEE02_12 : ∀ u ∈ E02, ∀ v ∈ E12, K < vertexDist Γ ℓ u v) :
    HasKFatCliqueMinor Γ ℓ 3 K := by
  have disj_of_sep : ∀ {X Y : Finset (Fin n)},
      (∀ u ∈ X, ∀ v ∈ Y, K < vertexDist Γ ℓ u v) →
      Disjoint X Y ∧ ∀ u ∈ X, ∀ v ∈ Y, Γ.Reachable u v → K < vertexDist Γ ℓ u v := by
    intro X Y hsep
    refine ⟨Finset.disjoint_left.mpr fun u huX huY => ?_, fun u hu v hv _ => hsep u hu v hv⟩
    have := hsep u huX u huY
    rw [vertexDist_self Γ hℓ u] at this
    linarith
  have sep_symm : ∀ {X Y : Finset (Fin n)},
      (∀ u ∈ X, ∀ v ∈ Y, K < vertexDist Γ ℓ u v) →
      ∀ u ∈ Y, ∀ v ∈ X, K < vertexDist Γ ℓ u v := by
    intro X Y hsep u hu v hv
    rw [vertexDist_symm Γ ℓ u v]
    exact hsep v hv u hu
  let B : Fin 3 → Finset (Fin n)
    | ⟨0, _⟩ => B0
    | ⟨1, _⟩ => B1
    | ⟨2, _⟩ => B2
  let E : Subdiv1Pair 3 → Finset (Fin n) := fun p =>
    match p.1.1.val, p.1.2.val with
    | 0, 1 => E01
    | 0, 2 => E02
    | _, _ => E12
  have hE_eq : ∀ p : Subdiv1Pair 3,
      (p.1.1 = 0 ∧ p.1.2 = 1 ∧ E p = E01) ∨
      (p.1.1 = 0 ∧ p.1.2 = 2 ∧ E p = E02) ∨
      (p.1.1 = 1 ∧ p.1.2 = 2 ∧ E p = E12) := by
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
    change a < b at hab
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl, rfl⟩
  refine ⟨B, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> [exact hB0.1; exact hB1.1; exact hB2.1]
  · intro i; fin_cases i <;> [exact hB0.2; exact hB1.2; exact hB2.2]
  · intro p
    rcases hE_eq p with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he]
    · exact hE01.1
    · exact hE02.1
    · exact hE12.1
  · intro p
    rcases hE_eq p with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he]
    · exact hE01.2
    · exact hE02.2
    · exact hE12.2
  · intro p
    rcases hE_eq p with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ <;> rw [h1, h2, he]
    · exact hdisj01
    · exact hdisj02
    · exact hdisj12
  · intro p
    rcases hE_eq p with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ <;> rw [h1, h2, he]
    · exact hadj01
    · exact hadj02
    · exact hadj12
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact False.elim (hij rfl))
    · exact disj_of_sep hBB01
    · exact disj_of_sep hBB02
    · exact disj_of_sep (sep_symm hBB01)
    · exact disj_of_sep hBB12
    · exact disj_of_sep (sep_symm hBB02)
    · exact disj_of_sep (sep_symm hBB12)
  · intro p c hc1 hc2
    rcases hE_eq p with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      exact disj_of_sep hBE01_2
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      exact disj_of_sep hBE02_1
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      exact disj_of_sep hBE12_0
  · intro p q hpq
    have hpq_ne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    rcases hE_eq p with ⟨hp1, hp2, hpe⟩ | ⟨hp1, hp2, hpe⟩ | ⟨hp1, hp2, hpe⟩ <;>
    rcases hE_eq q with ⟨hq1, hq2, hqe⟩ | ⟨hq1, hq2, hqe⟩ | ⟨hq1, hq2, hqe⟩ <;>
    rw [hpe, hqe]
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))
    · exact disj_of_sep hEE01_02
    · exact disj_of_sep hEE01_12
    · exact disj_of_sep (sep_symm hEE01_02)
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))
    · exact disj_of_sep hEE02_12
    · exact disj_of_sep (sep_symm hEE01_12)
    · exact disj_of_sep (sep_symm hEE02_12)
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))

/-- Convenient constructor for a `K`-fat `K_4`-minor on a connected graph `Γ` (with `0 ≤ K`). -/
theorem mkKFatK4Minor {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (hconn : Γ.Connected) {K : ℝ} (hK : 0 ≤ K)
    (B0 B1 B2 B3 E01 E02 E03 E12 E13 E23 : Finset (Fin n))
    (hB0 : B0.Nonempty ∧ (Γ.induce {v | v ∈ B0}).Connected)
    (hB1 : B1.Nonempty ∧ (Γ.induce {v | v ∈ B1}).Connected)
    (hB2 : B2.Nonempty ∧ (Γ.induce {v | v ∈ B2}).Connected)
    (hB3 : B3.Nonempty ∧ (Γ.induce {v | v ∈ B3}).Connected)
    (hE01 : E01.Nonempty ∧ (Γ.induce {v | v ∈ E01}).Connected)
    (hE02 : E02.Nonempty ∧ (Γ.induce {v | v ∈ E02}).Connected)
    (hE03 : E03.Nonempty ∧ (Γ.induce {v | v ∈ E03}).Connected)
    (hE12 : E12.Nonempty ∧ (Γ.induce {v | v ∈ E12}).Connected)
    (hE13 : E13.Nonempty ∧ (Γ.induce {v | v ∈ E13}).Connected)
    (hE23 : E23.Nonempty ∧ (Γ.induce {v | v ∈ E23}).Connected)
    (hdisj01 : Disjoint B0 E01 ∧ Disjoint B1 E01)
    (hdisj02 : Disjoint B0 E02 ∧ Disjoint B2 E02)
    (hdisj03 : Disjoint B0 E03 ∧ Disjoint B3 E03)
    (hdisj12 : Disjoint B1 E12 ∧ Disjoint B2 E12)
    (hdisj13 : Disjoint B1 E13 ∧ Disjoint B3 E13)
    (hdisj23 : Disjoint B2 E23 ∧ Disjoint B3 E23)
    (hadj01 : (∃ u ∈ B0, ∃ x ∈ E01, Γ.Adj u x) ∧ (∃ u ∈ B1, ∃ x ∈ E01, Γ.Adj u x))
    (hadj02 : (∃ u ∈ B0, ∃ x ∈ E02, Γ.Adj u x) ∧ (∃ u ∈ B2, ∃ x ∈ E02, Γ.Adj u x))
    (hadj03 : (∃ u ∈ B0, ∃ x ∈ E03, Γ.Adj u x) ∧ (∃ u ∈ B3, ∃ x ∈ E03, Γ.Adj u x))
    (hadj12 : (∃ u ∈ B1, ∃ x ∈ E12, Γ.Adj u x) ∧ (∃ u ∈ B2, ∃ x ∈ E12, Γ.Adj u x))
    (hadj13 : (∃ u ∈ B1, ∃ x ∈ E13, Γ.Adj u x) ∧ (∃ u ∈ B3, ∃ x ∈ E13, Γ.Adj u x))
    (hadj23 : (∃ u ∈ B2, ∃ x ∈ E23, Γ.Adj u x) ∧ (∃ u ∈ B3, ∃ x ∈ E23, Γ.Adj u x))
    -- 6 branch-branch separations
    (hBB01 : ∀ u ∈ B0, ∀ v ∈ B1, K < vertexDist Γ ℓ u v)
    (hBB02 : ∀ u ∈ B0, ∀ v ∈ B2, K < vertexDist Γ ℓ u v)
    (hBB03 : ∀ u ∈ B0, ∀ v ∈ B3, K < vertexDist Γ ℓ u v)
    (hBB12 : ∀ u ∈ B1, ∀ v ∈ B2, K < vertexDist Γ ℓ u v)
    (hBB13 : ∀ u ∈ B1, ∀ v ∈ B3, K < vertexDist Γ ℓ u v)
    (hBB23 : ∀ u ∈ B2, ∀ v ∈ B3, K < vertexDist Γ ℓ u v)
    -- 12 branch-edge separations (non-incident)
    (hBE01_2 : ∀ u ∈ B2, ∀ v ∈ E01, K < vertexDist Γ ℓ u v)
    (hBE01_3 : ∀ u ∈ B3, ∀ v ∈ E01, K < vertexDist Γ ℓ u v)
    (hBE02_1 : ∀ u ∈ B1, ∀ v ∈ E02, K < vertexDist Γ ℓ u v)
    (hBE02_3 : ∀ u ∈ B3, ∀ v ∈ E02, K < vertexDist Γ ℓ u v)
    (hBE03_1 : ∀ u ∈ B1, ∀ v ∈ E03, K < vertexDist Γ ℓ u v)
    (hBE03_2 : ∀ u ∈ B2, ∀ v ∈ E03, K < vertexDist Γ ℓ u v)
    (hBE12_0 : ∀ u ∈ B0, ∀ v ∈ E12, K < vertexDist Γ ℓ u v)
    (hBE12_3 : ∀ u ∈ B3, ∀ v ∈ E12, K < vertexDist Γ ℓ u v)
    (hBE13_0 : ∀ u ∈ B0, ∀ v ∈ E13, K < vertexDist Γ ℓ u v)
    (hBE13_2 : ∀ u ∈ B2, ∀ v ∈ E13, K < vertexDist Γ ℓ u v)
    (hBE23_0 : ∀ u ∈ B0, ∀ v ∈ E23, K < vertexDist Γ ℓ u v)
    (hBE23_1 : ∀ u ∈ B1, ∀ v ∈ E23, K < vertexDist Γ ℓ u v)
    -- 15 edge-edge separations
    (hEE01_02 : ∀ u ∈ E01, ∀ v ∈ E02, K < vertexDist Γ ℓ u v)
    (hEE01_03 : ∀ u ∈ E01, ∀ v ∈ E03, K < vertexDist Γ ℓ u v)
    (hEE01_12 : ∀ u ∈ E01, ∀ v ∈ E12, K < vertexDist Γ ℓ u v)
    (hEE01_13 : ∀ u ∈ E01, ∀ v ∈ E13, K < vertexDist Γ ℓ u v)
    (hEE01_23 : ∀ u ∈ E01, ∀ v ∈ E23, K < vertexDist Γ ℓ u v)
    (hEE02_03 : ∀ u ∈ E02, ∀ v ∈ E03, K < vertexDist Γ ℓ u v)
    (hEE02_12 : ∀ u ∈ E02, ∀ v ∈ E12, K < vertexDist Γ ℓ u v)
    (hEE02_13 : ∀ u ∈ E02, ∀ v ∈ E13, K < vertexDist Γ ℓ u v)
    (hEE02_23 : ∀ u ∈ E02, ∀ v ∈ E23, K < vertexDist Γ ℓ u v)
    (hEE03_12 : ∀ u ∈ E03, ∀ v ∈ E12, K < vertexDist Γ ℓ u v)
    (hEE03_13 : ∀ u ∈ E03, ∀ v ∈ E13, K < vertexDist Γ ℓ u v)
    (hEE03_23 : ∀ u ∈ E03, ∀ v ∈ E23, K < vertexDist Γ ℓ u v)
    (hEE12_13 : ∀ u ∈ E12, ∀ v ∈ E13, K < vertexDist Γ ℓ u v)
    (hEE12_23 : ∀ u ∈ E12, ∀ v ∈ E23, K < vertexDist Γ ℓ u v)
    (hEE13_23 : ∀ u ∈ E13, ∀ v ∈ E23, K < vertexDist Γ ℓ u v) :
    HasKFatCliqueMinor Γ ℓ 4 K := by
  have disj_of_sep : ∀ {X Y : Finset (Fin n)},
      (∀ u ∈ X, ∀ v ∈ Y, K < vertexDist Γ ℓ u v) →
      Disjoint X Y ∧ ∀ u ∈ X, ∀ v ∈ Y, Γ.Reachable u v → K < vertexDist Γ ℓ u v := by
    intro X Y hsep
    refine ⟨Finset.disjoint_left.mpr fun u huX huY => ?_, fun u hu v hv _ => hsep u hu v hv⟩
    have := hsep u huX u huY
    rw [vertexDist_self Γ hℓ u] at this
    linarith
  have sep_symm : ∀ {X Y : Finset (Fin n)},
      (∀ u ∈ X, ∀ v ∈ Y, K < vertexDist Γ ℓ u v) →
      ∀ u ∈ Y, ∀ v ∈ X, K < vertexDist Γ ℓ u v := by
    intro X Y hsep u hu v hv
    rw [vertexDist_symm Γ ℓ u v]
    exact hsep v hv u hu
  let B : Fin 4 → Finset (Fin n)
    | ⟨0, _⟩ => B0
    | ⟨1, _⟩ => B1
    | ⟨2, _⟩ => B2
    | ⟨3, _⟩ => B3
  let E : Subdiv1Pair 4 → Finset (Fin n) := fun p =>
    match p.1.1.val, p.1.2.val with
    | 0, 1 => E01
    | 0, 2 => E02
    | 0, 3 => E03
    | 1, 2 => E12
    | 1, 3 => E13
    | _, _ => E23
  have hE_eq : ∀ p : Subdiv1Pair 4,
      (p.1.1 = 0 ∧ p.1.2 = 1 ∧ E p = E01) ∨
      (p.1.1 = 0 ∧ p.1.2 = 2 ∧ E p = E02) ∨
      (p.1.1 = 0 ∧ p.1.2 = 3 ∧ E p = E03) ∨
      (p.1.1 = 1 ∧ p.1.2 = 2 ∧ E p = E12) ∨
      (p.1.1 = 1 ∧ p.1.2 = 3 ∧ E p = E13) ∨
      (p.1.1 = 2 ∧ p.1.2 = 3 ∧ E p = E23) := by
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
    change a < b at hab
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
        (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
  refine ⟨B, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> [exact hB0.1; exact hB1.1; exact hB2.1; exact hB3.1]
  · intro i; fin_cases i <;> [exact hB0.2; exact hB1.2; exact hB2.2; exact hB3.2]
  · intro p
    rcases hE_eq p with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;>
      rw [he]
    · exact hE01.1
    · exact hE02.1
    · exact hE03.1
    · exact hE12.1
    · exact hE13.1
    · exact hE23.1
  · intro p
    rcases hE_eq p with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;>
      rw [he]
    · exact hE01.2
    · exact hE02.2
    · exact hE03.2
    · exact hE12.2
    · exact hE13.2
    · exact hE23.2
  · intro p
    rcases hE_eq p with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ <;>
      rw [h1, h2, he]
    · exact hdisj01
    · exact hdisj02
    · exact hdisj03
    · exact hdisj12
    · exact hdisj13
    · exact hdisj23
  · intro p
    rcases hE_eq p with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ <;>
      rw [h1, h2, he]
    · exact hadj01
    · exact hadj02
    · exact hadj03
    · exact hadj12
    · exact hadj13
    · exact hadj23
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact False.elim (hij rfl))
    · exact disj_of_sep hBB01
    · exact disj_of_sep hBB02
    · exact disj_of_sep hBB03
    · exact disj_of_sep (sep_symm hBB01)
    · exact disj_of_sep hBB12
    · exact disj_of_sep hBB13
    · exact disj_of_sep (sep_symm hBB02)
    · exact disj_of_sep (sep_symm hBB12)
    · exact disj_of_sep hBB23
    · exact disj_of_sep (sep_symm hBB03)
    · exact disj_of_sep (sep_symm hBB13)
    · exact disj_of_sep (sep_symm hBB23)
  · intro p c hc1 hc2
    rcases hE_eq p with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      · exact disj_of_sep hBE01_2
      · exact disj_of_sep hBE01_3
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      · exact disj_of_sep hBE02_1
      · exact disj_of_sep hBE02_3
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      · exact disj_of_sep hBE03_1
      · exact disj_of_sep hBE03_2
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      · exact disj_of_sep hBE12_0
      · exact disj_of_sep hBE12_3
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      · exact disj_of_sep hBE13_0
      · exact disj_of_sep hBE13_2
    · rw [he]; rw [h1] at hc1; rw [h2] at hc2
      fin_cases c <;> (try exact False.elim (hc1 rfl)) <;> (try exact False.elim (hc2 rfl))
      · exact disj_of_sep hBE23_0
      · exact disj_of_sep hBE23_1
  · intro p q hpq
    have hpq_ne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    rcases hE_eq p with ⟨hp1, hp2, hpe⟩ | ⟨hp1, hp2, hpe⟩ | ⟨hp1, hp2, hpe⟩ | ⟨hp1, hp2, hpe⟩ | ⟨hp1, hp2, hpe⟩ | ⟨hp1, hp2, hpe⟩ <;>
    rcases hE_eq q with ⟨hq1, hq2, hqe⟩ | ⟨hq1, hq2, hqe⟩ | ⟨hq1, hq2, hqe⟩ | ⟨hq1, hq2, hqe⟩ | ⟨hq1, hq2, hqe⟩ | ⟨hq1, hq2, hqe⟩ <;>
    rw [hpe, hqe]
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))
    · exact disj_of_sep hEE01_02
    · exact disj_of_sep hEE01_03
    · exact disj_of_sep hEE01_12
    · exact disj_of_sep hEE01_13
    · exact disj_of_sep hEE01_23
    · exact disj_of_sep (sep_symm hEE01_02)
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))
    · exact disj_of_sep hEE02_03
    · exact disj_of_sep hEE02_12
    · exact disj_of_sep hEE02_13
    · exact disj_of_sep hEE02_23
    · exact disj_of_sep (sep_symm hEE01_03)
    · exact disj_of_sep (sep_symm hEE02_03)
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))
    · exact disj_of_sep hEE03_12
    · exact disj_of_sep hEE03_13
    · exact disj_of_sep hEE03_23
    · exact disj_of_sep (sep_symm hEE01_12)
    · exact disj_of_sep (sep_symm hEE02_12)
    · exact disj_of_sep (sep_symm hEE03_12)
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))
    · exact disj_of_sep hEE12_13
    · exact disj_of_sep hEE12_23
    · exact disj_of_sep (sep_symm hEE01_13)
    · exact disj_of_sep (sep_symm hEE02_13)
    · exact disj_of_sep (sep_symm hEE03_13)
    · exact disj_of_sep (sep_symm hEE12_13)
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))
    · exact disj_of_sep hEE13_23
    · exact disj_of_sep (sep_symm hEE01_23)
    · exact disj_of_sep (sep_symm hEE02_23)
    · exact disj_of_sep (sep_symm hEE03_23)
    · exact disj_of_sep (sep_symm hEE12_23)
    · exact disj_of_sep (sep_symm hEE13_23)
    · exact False.elim (hpq_ne (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)))

/-! ### 2.1 Half-Open Overlapping BFS Strips (`[2 k r, (2 k + 4) r)`) -/

/-- Half-open BFS strip `[2 k r, (2 k + 4) r)` around root `s₀` in `(Γ, ℓ)`. -/
noncomputable def stripSet {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (s₀ : Fin n) (r : ℝ) (k : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w =>
    2 * (k : ℝ) * r ≤ vertexDist Γ ℓ s₀ w ∧ vertexDist Γ ℓ s₀ w < (2 * (k : ℝ) + 4) * r

theorem mem_stripSet {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {s₀ : Fin n} {r : ℝ} {k : ℕ} {w : Fin n} :
    w ∈ stripSet Γ ℓ s₀ r k ↔
      2 * (k : ℝ) * r ≤ vertexDist Γ ℓ s₀ w ∧ vertexDist Γ ℓ s₀ w < (2 * (k : ℝ) + 4) * r := by
  classical
  simp [stripSet]

/-- Covering & exact overlap `≤ 2` for half-open real intervals `[2 k r, (2 k + 4) r)`. -/
theorem halfOpenStrip_cover_exists {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    ∃ k : ℕ, ∀ d' : ℝ, 0 ≤ d' → |d' - d| ≤ r →
      2 * (k : ℝ) * r ≤ d' ∧ d' < (2 * (k : ℝ) + 4) * r := by
  by_cases hsmall : d < 2 * r
  · refine ⟨0, fun d' hd' hdiff => ?_⟩
    have h1 : d' - d ≤ r := (le_abs_self _).trans hdiff
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    exact ⟨hd', by linarith⟩
  · push Not at hsmall
    let k : ℕ := ⌊(d - r) / (2 * r)⌋₊
    have hpos : 0 ≤ (d - r) / (2 * r) := div_nonneg (by linarith) (by linarith)
    have hk1 : (k : ℝ) ≤ (d - r) / (2 * r) := Nat.floor_le hpos
    have hk2 : (d - r) / (2 * r) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2r : (0 : ℝ) < 2 * r := by linarith
    have hd1 : 2 * (k : ℝ) * r + r ≤ d := by
      have := (le_div_iff₀ h2r).mp hk1
      linarith
    have hd2 : d < 2 * (k : ℝ) * r + 3 * r := by
      have := (div_lt_iff₀ h2r).mp hk2
      linarith
    refine ⟨k, fun d' _ hdiff => ?_⟩
    have h1 : d' - d ≤ r := (le_abs_self _).trans hdiff
    have h2 : d - d' ≤ r := (le_abs_self _).trans (by rwa [abs_sub_comm])
    constructor <;> linarith

theorem halfOpenStrip_overlap_le_two {r d : ℝ} (hr : 0 < r) (Kmax : ℕ) :
    ((Finset.range Kmax).filter fun k : ℕ =>
      2 * (k : ℝ) * r ≤ d ∧ d < (2 * (k : ℝ) + 4) * r).card ≤ 2 := by
  set S := (Finset.range Kmax).filter fun k : ℕ =>
    2 * (k : ℝ) * r ≤ d ∧ d < (2 * (k : ℝ) + 4) * r
  by_cases hne : S.Nonempty
  · let k₀ := S.min' hne
    have hk₀ : k₀ ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ {k₀, k₀ + 1} := by
      intro k hk
      have hge : k₀ ≤ k := Finset.min'_le S k hk
      have hlt : k < k₀ + 2 := by
        by_contra hge2
        push Not at hge2
        have h1 : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge2
        have hk₀_prop := (Finset.mem_filter.mp hk₀).2
        have hk_prop := (Finset.mem_filter.mp hk).2
        have : (2 * (k₀ : ℝ) + 4) * r ≤ 2 * (k : ℝ) * r := by nlinarith
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Reusable 1-round half-open BFS strip family on a connected graph `(Γ, ℓ)`:
produces `(m, F)` where each `F i` is a connected component `subsetComp Γ (stripSet Γ ℓ s₀ r k) x`
for some `k` and `x ∈ stripSet Γ ℓ s₀ r k`, every `r`-ball is contained in some `F i`,
and every vertex belongs to at most `2` clusters. -/
theorem oneRoundStrips_cover_and_overlap {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (hconn : Γ.Connected) (s₀ : Fin n) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (F : Fin m → Finset (Fin n)),
      (∀ i : Fin m, ∃ (k : ℕ) (x : Fin n),
        x ∈ stripSet Γ ℓ s₀ r k ∧ F i = subsetComp Γ (stripSet Γ ℓ s₀ r k) x) ∧
      (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
        vertexDist Γ ℓ v u ≤ r → u ∈ F i) ∧
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin m => v ∈ F i).card ≤ 2) := by
  classical
  -- Choose `Kmax` large enough that every vertex's strip index is `< Kmax`.
  have hbound : ∃ Kmax : ℕ, ∀ v : Fin n, vertexDist Γ ℓ s₀ v < 2 * (Kmax : ℝ) * r := by
    let M : ℝ := (Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ fun v => vertexDist Γ ℓ s₀ v) + 2 * r
    have hM : 0 ≤ M := by
      have h0 : 0 ≤ vertexDist Γ ℓ s₀ s₀ := vertexDist_nonneg Γ hℓ s₀ s₀
      have hle : vertexDist Γ ℓ s₀ s₀ ≤
          Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun v => vertexDist Γ ℓ s₀ v) :=
        Finset.le_sup' (fun v => vertexDist Γ ℓ s₀ v) (Finset.mem_univ s₀)
      linarith
    refine ⟨⌊M / (2 * r)⌋₊ + 1, fun v => ?_⟩
    have hv : vertexDist Γ ℓ s₀ v ≤
        Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun v => vertexDist Γ ℓ s₀ v) :=
      Finset.le_sup' (fun v => vertexDist Γ ℓ s₀ v) (Finset.mem_univ v)
    have hfl : M / (2 * r) < ((⌊M / (2 * r)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2r : (0 : ℝ) < 2 * r := by linarith
    have hmul : M < 2 * ((⌊M / (2 * r)⌋₊ + 1 : ℕ) : ℝ) * r := by
      have := (div_lt_iff₀ h2r).mp hfl; linarith
    linarith
  obtain ⟨Kmax, hKmax⟩ := hbound
  let CompsOf (k : Fin Kmax) : Finset (Finset (Fin n)) :=
    (stripSet Γ ℓ s₀ r k.1).image (subsetComp Γ (stripSet Γ ℓ s₀ r k.1))
  let Idx := Σ k : Fin Kmax, {A : Finset (Fin n) // A ∈ CompsOf k}
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx, fun i => (eIdx.symm i).2.1, ?_, ?_, ?_⟩
  · intro i
    rcases Finset.mem_image.mp (eIdx.symm i).2.2 with ⟨x, hx, hA⟩
    exact ⟨(eIdx.symm i).1.1, x, hx, hA.symm⟩
  · intro v
    obtain ⟨k, hk⟩ := halfOpenStrip_cover_exists hr (vertexDist_nonneg Γ hℓ s₀ v)
    have hv_in : v ∈ stripSet Γ ℓ s₀ r k := by
      rw [mem_stripSet]
      exact hk (vertexDist Γ ℓ s₀ v) (vertexDist_nonneg Γ hℓ s₀ v) (by simp [hr.le])
    have hk_lt : k < Kmax := by
      have h1 := (mem_stripSet.mp hv_in).1
      have h2 := hKmax v
      by_contra hge
      push Not at hge
      have h3 : (Kmax : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      have : 2 * (Kmax : ℝ) * r ≤ 2 * (k : ℝ) * r := by nlinarith
      linarith
    let kFin : Fin Kmax := ⟨k, hk_lt⟩
    let A : Finset (Fin n) := subsetComp Γ (stripSet Γ ℓ s₀ r k) v
    have hA_mem : A ∈ CompsOf kFin := Finset.mem_image_of_mem _ hv_in
    refine ⟨eIdx ⟨kFin, ⟨A, hA_mem⟩⟩, fun u hdu => ?_⟩
    dsimp only
    rw [eIdx.symm_apply_apply]
    dsimp only [A]
    obtain ⟨p, _, hp_len⟩ := exists_shortest_walk Γ hℓ (hconn v u)
    have hp_in : ∀ w ∈ p.support, w ∈ stripSet Γ ℓ s₀ r k := by
      intro w hw
      have hsp := shortest_walk_split Γ hℓ p hp_len hw
      have hdvw : vertexDist Γ ℓ v w ≤ r := by
        have hnn := vertexDist_nonneg Γ hℓ w u
        linarith [hsp.2.2]
      have h1 : vertexDist Γ ℓ s₀ w ≤ vertexDist Γ ℓ s₀ v + vertexDist Γ ℓ v w :=
        vertexDist_triangle Γ hℓ (hconn s₀ v) (hconn v w)
      have h2 : vertexDist Γ ℓ s₀ v ≤ vertexDist Γ ℓ s₀ w + vertexDist Γ ℓ w v :=
        vertexDist_triangle Γ hℓ (hconn s₀ w) (hconn w v)
      have hsym : vertexDist Γ ℓ w v = vertexDist Γ ℓ v w :=
        vertexDist_symm Γ ℓ w v
      have habs : |vertexDist Γ ℓ s₀ w - vertexDist Γ ℓ s₀ v| ≤ r := by
        rw [abs_le]; constructor <;> linarith
      exact mem_stripSet.mpr (hk (vertexDist Γ ℓ s₀ w) (vertexDist_nonneg Γ hℓ s₀ w) habs)
    -- Walk `p` stays inside `stripSet Γ ℓ s₀ r k`, so `u ∈ subsetComp Γ (stripSet ...) v`!
    have hstep : ∀ {a b : Fin n} (q : Γ.Walk a b),
        a ∈ subsetComp Γ (stripSet Γ ℓ s₀ r k) v →
        (∀ w ∈ q.support, w ∈ stripSet Γ ℓ s₀ r k) →
        b ∈ subsetComp Γ (stripSet Γ ℓ s₀ r k) v := by
      intro a b q
      induction q with
      | nil => intro ha _; exact ha
      | @cons a₁ a₂ _ h12 q₁ ih =>
        intro ha1 hsub
        exact ih (subsetComp_closed_adj Γ ha1 (hsub a₂ (by simp)) h12)
          (fun w hw => hsub w (by simp [hw]))
    exact hstep p (mem_subsetComp_self Γ hv_in) hp_in
  · intro v
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card Idx) => v ∈ (eIdx.symm i).2.1).card =
        (Finset.univ.filter fun x : Idx => v ∈ x.2.1).card := by
      refine Finset.card_bij (fun i _ => eIdx.symm i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact eIdx.symm.injective h
      · intro x hx
        refine ⟨eIdx x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eIdx.symm_apply_apply x⟩
        rw [eIdx.symm_apply_apply]; exact (Finset.mem_filter.mp hx).2
    rw [hbij]
    -- Map `x = ⟨k, A⟩` with `v ∈ A` injectively to `k.1 ∈ (Finset.range Kmax).filter (...)`!
    have hcard_le : (Finset.univ.filter fun x : Idx => v ∈ x.2.1).card ≤
        ((Finset.range Kmax).filter fun k : ℕ =>
          2 * (k : ℝ) * r ≤ vertexDist Γ ℓ s₀ v ∧
          vertexDist Γ ℓ s₀ v < (2 * (k : ℝ) + 4) * r).card := by
      refine Finset.card_le_card_of_injOn (fun x => x.1.1) ?_ ?_
      · intro x hx
        have hvA : v ∈ x.2.1 := (Finset.mem_filter.mp hx).2
        obtain ⟨y, _, hA⟩ := Finset.mem_image.mp x.2.2
        have hvS : v ∈ stripSet Γ ℓ s₀ r x.1.1 :=
          subsetComp_subset Γ (stripSet Γ ℓ s₀ r x.1.1) y (hA ▸ hvA)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.1.2,
          mem_stripSet.mp hvS⟩)
      · intro x₁ hx₁ x₂ hx₂ heq
        have hv1 : v ∈ x₁.2.1 := (Finset.mem_filter.mp hx₁).2
        have hv2 : v ∈ x₂.2.1 := (Finset.mem_filter.mp hx₂).2
        rcases x₁ with ⟨k₁, ⟨A₁, hA₁⟩⟩
        rcases x₂ with ⟨k₂, ⟨A₂, hA₂⟩⟩
        have hk : k₁ = k₂ := Fin.ext heq
        subst hk
        obtain ⟨y₁, _, h1⟩ := Finset.mem_image.mp hA₁
        obtain ⟨y₂, _, h2⟩ := Finset.mem_image.mp hA₂
        have hAeq : A₁ = A₂ := by
          dsimp only at hv1 hv2
          rw [← h1] at hv1 ⊢; rw [← h2] at hv2 ⊢
          exact (subsetComp_eq_of_mem Γ hv1).symm.trans (subsetComp_eq_of_mem Γ hv2)
        subst hAeq
        rfl
    exact hcard_le.trans (halfOpenStrip_overlap_le_two hr Kmax)

/-! ### 2.2 Theorem 1: Weak Diameter `≤ 60 * r` for `(3 * r)`-Fat-`K_3`-Minor-Free Graphs -/

/-- If `Γ` is connected, every edge has length `≤ 2 * r`, and `Γ` has no `(3 * r)`-fat `K_3`-minor,
then every connected component of a half-open BFS strip `[2 k r, (2 k + 4) r)` has weak diameter
`≤ 60 * r` in `(Γ, ℓ)`. -/
theorem kFatK3MinorFree_strip_diam_le {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (hconn : Γ.Connected) {r : ℝ} (hr : 0 < r)
    (hedge : ∀ a b : Fin n, Γ.Adj a b → (ℓ a + ℓ b) / 2 ≤ 2 * r)
    (hfree : IsKFatCliqueMinorFree Γ ℓ 3 (3 * r))
    (s₀ : Fin n) (k : ℕ) {x₀ : Fin n} (hx₀ : x₀ ∈ stripSet Γ ℓ s₀ r k)
    {x₁ x₂ : Fin n}
    (hx₁ : x₁ ∈ subsetComp Γ (stripSet Γ ℓ s₀ r k) x₀)
    (hx₂ : x₂ ∈ subsetComp Γ (stripSet Γ ℓ s₀ r k) x₀) :
    vertexDist Γ ℓ x₁ x₂ ≤ 60 * r := by
  classical
  by_contra hgt
  push Not at hgt
  set A := subsetComp Γ (stripSet Γ ℓ s₀ r k) x₀
  set L : ℝ := 2 * (k : ℝ) * r
  have hx₁S := mem_stripSet.mp (subsetComp_subset Γ (stripSet Γ ℓ s₀ r k) x₀ hx₁)
  have hx₂S := mem_stripSet.mp (subsetComp_subset Γ (stripSet Γ ℓ s₀ r k) x₀ hx₂)
  have hL : 26 * r < L := by
    have htri : vertexDist Γ ℓ x₁ x₂ ≤ vertexDist Γ ℓ x₁ s₀ + vertexDist Γ ℓ s₀ x₂ :=
      vertexDist_triangle Γ hℓ (hconn x₁ s₀) (hconn s₀ x₂)
    rw [vertexDist_symm Γ ℓ x₁ s₀] at htri
    linarith [hx₁S.2, hx₂S.2]
  -- Branch 0: `B0 = {w | d(s₀, w) ≤ L - 14 * r}`
  let B0 : Finset (Fin n) := Finset.univ.filter fun w => vertexDist Γ ℓ s₀ w ≤ L - 14 * r
  have hB0_mem : ∀ w, w ∈ B0 ↔ Γ.Reachable s₀ w ∧ vertexDist Γ ℓ s₀ w ≤ L - 14 * r := by
    intro w; simp [B0, hconn s₀ w]
  have hB0_conn : (Γ.induce {v | v ∈ B0}).Connected :=
    closedBall_connected Γ hℓ s₀ (by linarith) B0 hB0_mem
  have hs₀_B0 : s₀ ∈ B0 := by
    simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, vertexDist_self Γ hℓ s₀]
    linarith
  -- Shortest simple paths `Q₁ : s₀ → x₁`, `Q₂ : s₀ → x₂`
  obtain ⟨Q1, hQ1_path, hQ1_len⟩ := exists_shortest_walk Γ hℓ (hconn s₀ x₁)
  obtain ⟨Q2, hQ2_path, hQ2_len⟩ := exists_shortest_walk Γ hℓ (hconn s₀ x₂)
  -- Split `Q₁` and `Q₂` at threshold `L - 6 * r`
  obtain ⟨v1, hv1, hv1_lo, hv1_hi, hQ1_pre, hQ1_post⟩ :=
    shortest_walk_first_ge Γ hℓ (by linarith : (0 : ℝ) ≤ 2 * r) hedge Q1 hQ1_path hQ1_len
      (t := L - 6 * r) (by linarith) (by linarith [hx₁S.1])
  obtain ⟨v2, hv2, hv2_lo, hv2_hi, hQ2_pre, hQ2_post⟩ :=
    shortest_walk_first_ge Γ hℓ (by linarith : (0 : ℝ) ≤ 2 * r) hedge Q2 hQ2_path hQ2_len
      (t := L - 6 * r) (by linarith) (by linarith [hx₂S.1])
  let B1 : Finset (Fin n) := (Q1.dropUntil v1 hv1).support.toFinset
  let B2 : Finset (Fin n) := (Q2.dropUntil v2 hv2).support.toFinset
  have hB1_conn : (Γ.induce {v | v ∈ B1}).Connected := walk_support_connected (Q1.dropUntil v1 hv1)
  have hB2_conn : (Γ.induce {v | v ∈ B2}).Connected := walk_support_connected (Q2.dropUntil v2 hv2)
  have hv1_B1 : v1 ∈ B1 := by simp [B1]
  have hx1_B1 : x₁ ∈ B1 := by simp [B1]
  have hv2_B2 : v2 ∈ B2 := by simp [B2]
  have hx2_B2 : x₂ ∈ B2 := by simp [B2]
  -- Depth & proximity bounds on `B1` and `B2`
  have hB1_props : ∀ w ∈ B1, L - 6 * r ≤ vertexDist Γ ℓ s₀ w ∧ vertexDist Γ ℓ w x₁ < 10 * r := by
    intro w hw
    have hw_drop : w ∈ (Q1.dropUntil v1 hv1).support := List.mem_toFinset.mp hw
    have hw_Q1 : w ∈ Q1.support := SimpleGraph.Walk.support_dropUntil_subset Q1 hv1 hw_drop
    have hlo := hQ1_post w hw_drop
    have hsp := shortest_walk_split Γ hℓ Q1 hQ1_len hw_Q1
    exact ⟨hlo, by linarith [hx₁S.2, hsp.2.2]⟩
  have hB2_props : ∀ w ∈ B2, L - 6 * r ≤ vertexDist Γ ℓ s₀ w ∧ vertexDist Γ ℓ w x₂ < 10 * r := by
    intro w hw
    have hw_drop : w ∈ (Q2.dropUntil v2 hv2).support := List.mem_toFinset.mp hw
    have hw_Q2 : w ∈ Q2.support := SimpleGraph.Walk.support_dropUntil_subset Q2 hv2 hw_drop
    have hlo := hQ2_post w hw_drop
    have hsp := shortest_walk_split Γ hℓ Q2 hQ2_len hw_Q2
    exact ⟨hlo, by linarith [hx₂S.2, hsp.2.2]⟩
  -- Helper: distance lower bound from `s₀`-depth difference
  have hdist_depth : ∀ a b : Fin n,
      vertexDist Γ ℓ s₀ b - vertexDist Γ ℓ s₀ a ≤ vertexDist Γ ℓ a b := by
    intro a b
    have := vertexDist_triangle Γ hℓ (hconn s₀ a) (hconn a b)
    linarith
  have hdist_depth' : ∀ a b : Fin n,
      vertexDist Γ ℓ s₀ a - vertexDist Γ ℓ s₀ b ≤ vertexDist Γ ℓ a b := by
    intro a b
    rw [vertexDist_symm Γ ℓ a b]
    exact hdist_depth b a
  -- Helper: `3 * r < vertexDist` implies disjointness and no edge
  have hno_edge_of_sep : ∀ {X Y : Finset (Fin n)},
      (∀ u ∈ X, ∀ v ∈ Y, 3 * r < vertexDist Γ ℓ u v) →
      Disjoint X Y ∧ ∀ u ∈ X, ∀ v ∈ Y, ¬ Γ.Adj u v := by
    intro X Y hsep
    refine ⟨Finset.disjoint_left.mpr fun u huX huY => ?_, fun u hu v hv hadj => ?_⟩
    · have := hsep u huX u huY; rw [vertexDist_self Γ hℓ u] at this; linarith
    · have h1 := hsep u hu v hv
      have h2 := (vertexDist_le_adj Γ hℓ hadj).trans (hedge u v hadj)
      linarith
  -- Branch-branch separations
  have hBB01 : ∀ u ∈ B0, ∀ v ∈ B1, 3 * r < vertexDist Γ ℓ u v := by
    intro u hu v hv
    have hu0 : vertexDist Γ ℓ s₀ u ≤ L - 14 * r := (Finset.mem_filter.mp hu).2
    have hv1' := (hB1_props v hv).1
    linarith [hdist_depth u v]
  have hBB02 : ∀ u ∈ B0, ∀ v ∈ B2, 3 * r < vertexDist Γ ℓ u v := by
    intro u hu v hv
    have hu0 : vertexDist Γ ℓ s₀ u ≤ L - 14 * r := (Finset.mem_filter.mp hu).2
    have hv2' := (hB2_props v hv).1
    linarith [hdist_depth u v]
  have hBB12 : ∀ u ∈ B1, ∀ v ∈ B2, 3 * r < vertexDist Γ ℓ u v := by
    intro u hu v hv
    have hu1 := (hB1_props u hu).2
    have hv2' := (hB2_props v hv).2
    have htri1 := vertexDist_triangle Γ hℓ (hconn x₁ u) (hconn u x₂)
    have htri2 := vertexDist_triangle Γ hℓ (hconn u v) (hconn v x₂)
    rw [vertexDist_symm Γ ℓ x₁ u] at htri1
    linarith
  -- Trim `E01` from `Q1.takeUntil v1 hv1` between `B0` and `B1`
  obtain ⟨E01, hE01_ne, hE01_conn, hE01_sub, hE01_d0, hE01_d1, hE01_a0, hE01_a1⟩ :=
    walk_trim_between (hno_edge_of_sep hBB01).1 (hno_edge_of_sep hBB01).2
      (Q1.takeUntil v1 hv1) hs₀_B0 hv1_B1
  -- Trim `E02` from `Q2.takeUntil v2 hv2` between `B0` and `B2`
  obtain ⟨E02, hE02_ne, hE02_conn, hE02_sub, hE02_d0, hE02_d2, hE02_a0, hE02_a2⟩ :=
    walk_trim_between (hno_edge_of_sep hBB02).1 (hno_edge_of_sep hBB02).2
      (Q2.takeUntil v2 hv2) hs₀_B0 hv2_B2
  -- Extract walk in `A` from `x₁` to `x₂` and trim `E12` between `B1` and `B2`
  obtain ⟨pA_ind⟩ := subsetComp_connected Γ hx₀ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  have hpA_lift : ∃ pA : Γ.Walk x₁ x₂, ∀ w ∈ pA.support, w ∈ A := by
    have aux : ∀ {a b : {w : Fin n // w ∈ A}} (q : (Γ.induce {w : Fin n | w ∈ A}).Walk a b),
        ∃ q' : Γ.Walk a.1 b.1, ∀ w ∈ q'.support, w ∈ A := by
      intro a b q
      induction q with
      | @nil a₀ => exact ⟨SimpleGraph.Walk.nil, fun w hw => by simp at hw; subst hw; exact a₀.2⟩
      | @cons a₁ a₂ _ hstep _ ih =>
        obtain ⟨q', hq'⟩ := ih
        exact ⟨SimpleGraph.Walk.cons hstep q', fun w hw => by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact a₁.2
          · exact hq' w hw'⟩
    exact aux pA_ind
  obtain ⟨pA, hpA_sub⟩ := hpA_lift
  obtain ⟨E12, hE12_ne, hE12_conn, hE12_sub, hE12_d1, hE12_d2, hE12_a1, hE12_a2⟩ :=
    walk_trim_between (hno_edge_of_sep hBB12).1 (hno_edge_of_sep hBB12).2
      pA hx1_B1 hx2_B2
  -- Properties of `E01`, `E02`, `E12`
  have hE01_props : ∀ w ∈ E01,
      L - 14 * r < vertexDist Γ ℓ s₀ w ∧ vertexDist Γ ℓ s₀ w < L - 6 * r ∧
      vertexDist Γ ℓ w x₁ < 18 * r := by
    intro w hw
    have hw_take : w ∈ (Q1.takeUntil v1 hv1).support := List.mem_toFinset.mp (hE01_sub hw)
    have hw_Q1 : w ∈ Q1.support := SimpleGraph.Walk.support_takeUntil_subset Q1 hv1 hw_take
    have hnot0 : w ∉ B0 := Finset.disjoint_right.mp hE01_d0 hw
    have hnot1 : w ∉ B1 := Finset.disjoint_right.mp hE01_d1 hw
    have hlo : L - 14 * r < vertexDist Γ ℓ s₀ w := by
      simpa [B0] using hnot0
    have hne : w ≠ v1 := fun h => hnot1 (h ▸ hv1_B1)
    have hhi : vertexDist Γ ℓ s₀ w < L - 6 * r := hQ1_pre w hw_take hne
    have hsp := shortest_walk_split Γ hℓ Q1 hQ1_len hw_Q1
    exact ⟨hlo, hhi, by linarith [hx₁S.2, hsp.2.2]⟩
  have hE02_props : ∀ w ∈ E02,
      L - 14 * r < vertexDist Γ ℓ s₀ w ∧ vertexDist Γ ℓ s₀ w < L - 6 * r ∧
      vertexDist Γ ℓ w x₂ < 18 * r := by
    intro w hw
    have hw_take : w ∈ (Q2.takeUntil v2 hv2).support := List.mem_toFinset.mp (hE02_sub hw)
    have hw_Q2 : w ∈ Q2.support := SimpleGraph.Walk.support_takeUntil_subset Q2 hv2 hw_take
    have hnot0 : w ∉ B0 := Finset.disjoint_right.mp hE02_d0 hw
    have hnot2 : w ∉ B2 := Finset.disjoint_right.mp hE02_d2 hw
    have hlo : L - 14 * r < vertexDist Γ ℓ s₀ w := by
      simpa [B0] using hnot0
    have hne : w ≠ v2 := fun h => hnot2 (h ▸ hv2_B2)
    have hhi : vertexDist Γ ℓ s₀ w < L - 6 * r := hQ2_pre w hw_take hne
    have hsp := shortest_walk_split Γ hℓ Q2 hQ2_len hw_Q2
    exact ⟨hlo, hhi, by linarith [hx₂S.2, hsp.2.2]⟩
  have hE12_depth : ∀ w ∈ E12, L ≤ vertexDist Γ ℓ s₀ w := by
    intro w hw
    have hwA : w ∈ A := hpA_sub w (List.mem_toFinset.mp (hE12_sub hw))
    exact (mem_stripSet.mp (subsetComp_subset Γ (stripSet Γ ℓ s₀ r k) x₀ hwA)).1
  -- Assemble the `(3 * r)`-fat `K_3`-minor and contradict `hfree`!
  apply hfree
  refine mkKFatK3Minor hℓ hconn (by linarith) B0 B1 B2 E01 E02 E12
    ⟨⟨s₀, hs₀_B0⟩, hB0_conn⟩ ⟨⟨v1, hv1_B1⟩, hB1_conn⟩ ⟨⟨v2, hv2_B2⟩, hB2_conn⟩
    ⟨hE01_ne, hE01_conn⟩ ⟨hE02_ne, hE02_conn⟩ ⟨hE12_ne, hE12_conn⟩
    ⟨hE01_d0, hE01_d1⟩ ⟨hE02_d0, hE02_d2⟩ ⟨hE12_d1, hE12_d2⟩
    ⟨hE01_a0, hE01_a1⟩ ⟨hE02_a0, hE02_a2⟩ ⟨hE12_a1, hE12_a2⟩
    hBB01 hBB02 hBB12 ?_ ?_ ?_ ?_ ?_ ?_
  · -- `B2` vs `E01`
    intro u hu v hv
    have hu2 := (hB2_props u hu).2
    have hv1' := (hE01_props v hv).2.2
    have htri1 := vertexDist_triangle Γ hℓ (hconn x₁ v) (hconn v x₂)
    have htri2 := vertexDist_triangle Γ hℓ (hconn v u) (hconn u x₂)
    rw [vertexDist_symm Γ ℓ x₁ v] at htri1
    rw [vertexDist_symm Γ ℓ v u] at htri2
    linarith
  · -- `B1` vs `E02`
    intro u hu v hv
    have hu1 := (hB1_props u hu).2
    have hv2' := (hE02_props v hv).2.2
    have htri1 := vertexDist_triangle Γ hℓ (hconn x₁ u) (hconn u x₂)
    have htri2 := vertexDist_triangle Γ hℓ (hconn u v) (hconn v x₂)
    rw [vertexDist_symm Γ ℓ x₁ u] at htri1
    linarith
  · -- `B0` vs `E12`
    intro u hu v hv
    have hu0 : vertexDist Γ ℓ s₀ u ≤ L - 14 * r := (Finset.mem_filter.mp hu).2
    have hvL := hE12_depth v hv
    linarith [hdist_depth u v]
  · -- `E01` vs `E02`
    intro u hu v hv
    have hu1 := (hE01_props u hu).2.2
    have hv2' := (hE02_props v hv).2.2
    have htri1 := vertexDist_triangle Γ hℓ (hconn x₁ u) (hconn u x₂)
    have htri2 := vertexDist_triangle Γ hℓ (hconn u v) (hconn v x₂)
    rw [vertexDist_symm Γ ℓ x₁ u] at htri1
    linarith
  · -- `E01` vs `E12`
    intro u hu v hv
    have hu_hi := (hE01_props u hu).2.1
    have hvL := hE12_depth v hv
    linarith [hdist_depth u v]
  · -- `E02` vs `E12`
    intro u hu v hv
    have hu_hi := (hE02_props u hu).2.1
    have hvL := hE12_depth v hv
    linarith [hdist_depth u v]

/-- **Theorem 1A (`kFatK3MinorFree_sparseCover`)**:
if every light connected induced component of `(Γ, ℓ)` (where `ℓ ≤ 2 * (Δ / 60)`) is
`(3 * (Δ / 60))`-fat-`K_3`-minor-free, then `(Γ, ℓ)` admits a weak-diameter `(60, 2)`-sparse cover
at scale `Δ > 0` (matching `PaddedTaRounding.HasSparseCover` verbatim). -/
theorem kFatK3MinorFree_sparseCover {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {Δ : ℝ} (hΔ : 0 < Δ)
    (hfat : ∀ (k : ℕ) (ι : Fin k ↪ Fin n),
      (∀ i : Fin k, ℓ (ι i) ≤ 2 * (Δ / 60)) →
      IsKFatCliqueMinorFree (Γ.comap ι) (ℓ ∘ ι) 3 (3 * (Δ / 60))) :
    ∃ (m : ℕ) (C : Fin m → Finset (Fin n)),
      (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
      (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
        Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / 60 → u ∈ C i) ∧
      (∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ C i)).card ≤ 2) := by
  refine sparseCover_of_light_components Γ hℓ hΔ.le (by norm_num : (0 : ℝ) < 60) (by omega : 1 ≤ 2) ?_
  dsimp only
  intro C x₀ hx₀ hC_eq k ι hι_mem hι_surj
  set r : ℝ := Δ / 60
  have hr : 0 < r := by positivity
  have hlight : ∀ i : Fin k, ℓ (ι i) ≤ 2 * r := fun i =>
    (Finset.mem_filter.mp (subsetComp_subset Γ _ x₀ (hC_eq ▸ hι_mem i))).2
  -- Show `Γ.comap ι` is connected (bijective with `C = subsetComp Γ Vlight x₀`).
  have hconnC : (Γ.comap ι).Connected := by
    have hcomp_conn : (Γ.induce {w : Fin n | w ∈ C}).Connected := hC_eq ▸ subsetComp_connected Γ hx₀
    obtain ⟨i₀, hi₀⟩ := hι_surj x₀ (hC_eq ▸ mem_subsetComp_self Γ hx₀)
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨i₀⟩
    obtain ⟨p⟩ := hcomp_conn ⟨ι a, hι_mem a⟩ ⟨ι b, hι_mem b⟩
    have hpull : ∀ {x y : {w : Fin n // w ∈ C}}
        (q : (Γ.induce {w : Fin n | w ∈ C}).Walk x y)
        (a' b' : Fin k), ι a' = x.1 → ι b' = y.1 → (Γ.comap ι).Reachable a' b' := by
      intro x y q
      induction q with
      | nil =>
        intro a' b' ha hb
        have : a' = b' := ι.injective (ha.trans hb.symm)
        subst this; exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ _ hstep _ ih =>
        intro a' b' ha hb
        obtain ⟨c', hc'⟩ := hι_surj x₂.1 x₂.2
        have hadj : (Γ.comap ι).Adj a' c' := by
          change Γ.Adj (ι a') (ι c')
          rw [ha, hc']; exact hstep
        exact hadj.reachable.trans (ih c' b' hc' hb)
    exact hpull p a b rfl rfl
  obtain ⟨i₀, _⟩ := hι_surj x₀ (hC_eq ▸ mem_subsetComp_self Γ hx₀)
  obtain ⟨m, F, hF_shape, hF_cov, hF_ov⟩ :=
    oneRoundStrips_cover_and_overlap (Γ.comap ι) (fun i => hℓ (ι i)) hconnC i₀ hr
  have hfreeC := hfat k ι hlight
  have hedgeC : ∀ a b : Fin k, (Γ.comap ι).Adj a b → (ℓ (ι a) + ℓ (ι b)) / 2 ≤ 2 * r := by
    intro a b _; linarith [hlight a, hlight b]
  refine ⟨m, F, ?_, ?_, hF_ov⟩
  · intro i u hu v hv
    obtain ⟨stripK, rootX, hrootX, hFi⟩ := hF_shape i
    rw [hFi] at hu hv
    have hd := kFatK3MinorFree_strip_diam_le (Γ.comap ι) (fun j => hℓ (ι j)) hconnC hr hedgeC
      hfreeC i₀ stripK hrootX hu hv
    refine ⟨hconnC u v, ?_⟩
    have h60 : 60 * r = Δ := by simp [r]; ring
    change vertexDist (Γ.comap ι) (ℓ ∘ ι) u v ≤ 60 * r at hd
    linarith
  · intro v
    obtain ⟨i, hi⟩ := hF_cov v
    exact ⟨i, fun u _ hd => hi u hd⟩

/-- **Theorem 1B (`k3SubdivInducedMinorFree_sparseCover`)**:
every `K_3^{(1)}`-induced-minor-free graph `Γ` admits a weak-diameter `(60, 2)`-sparse cover
for every vertex-length function `ℓ ≥ 0` and scale `Δ > 0`. -/
theorem k3SubdivInducedMinorFree_sparseCover {n : ℕ} (Γ : SimpleGraph (Fin n))
    (hfree : IsKSubdivInducedMinorFree 3 Γ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (m : ℕ) (C : Fin m → Finset (Fin n)),
      (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
      (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
        Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / 60 → u ∈ C i) ∧
      (∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ C i)).card ≤ 2) := by
  refine kFatK3MinorFree_sparseCover Γ hℓ hΔ fun k ι hlight => ?_
  refine isKSubdivInducedMinorFree_to_kFatFree hfree ι hℓ fun u v _ => ?_
  have hr : 0 < Δ / 60 := by positivity
  linarith [hlight u, hlight v]

/-! ## Section 3: Subgraph Distance `subDist` and 2-Round Thick-Buffer BFS Cover -/

/-- Reachability inside a vertex subset `S : Finset (Fin n)`. -/
def SubReach {n : ℕ} (Γ : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ p : Γ.Walk u v, ∀ w ∈ p.support, w ∈ S

/-- Shortest-walk distance between `u` and `v` using only walks whose vertices stay inside `S`. -/
noncomputable def subDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (S : Finset (Fin n)) (u v : Fin n) : ℝ :=
  sInf {d : ℝ | ∃ p : Γ.Walk u v, (∀ w ∈ p.support, w ∈ S) ∧ d = vertexPathLen ℓ p}

theorem subReach_of_subsetComp {n : ℕ} (Γ : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {x₀ u v : Fin n} (hx₀ : x₀ ∈ S)
    (hu : u ∈ subsetComp Γ S x₀) (hv : v ∈ subsetComp Γ S x₀) :
    SubReach Γ (subsetComp Γ S x₀) u v := by
  obtain ⟨p⟩ := subsetComp_connected Γ hx₀ ⟨u, hu⟩ ⟨v, hv⟩
  have aux : ∀ {a b : {w : Fin n // w ∈ subsetComp Γ S x₀}}
      (q : (Γ.induce {w : Fin n | w ∈ subsetComp Γ S x₀}).Walk a b),
      ∃ q' : Γ.Walk a.1 b.1, ∀ w ∈ q'.support, w ∈ subsetComp Γ S x₀ := by
    intro a b q
    induction q with
    | @nil a₀ => exact ⟨SimpleGraph.Walk.nil, fun w hw => by simp at hw; subst hw; exact a₀.2⟩
    | @cons a₁ a₂ _ hstep _ ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨SimpleGraph.Walk.cons hstep q', fun w hw => by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact a₁.2
        · exact hq' w hw'⟩
  exact aux p

theorem subDist_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (S : Finset (Fin n)) (u v : Fin n) :
    0 ≤ subDist Γ ℓ S u v := by
  apply Real.sInf_nonneg
  rintro d ⟨p, _, rfl⟩
  exact vertexPathLen_nonneg hℓ p

theorem subDist_le_walkLen {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {u v : Fin n}
    (p : Γ.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    subDist Γ ℓ S u v ≤ vertexPathLen ℓ p := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨q, _, rfl⟩
    exact vertexPathLen_nonneg hℓ q
  · exact ⟨p, hp, rfl⟩

theorem subDist_self {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {u : Fin n} (hu : u ∈ S) :
    subDist Γ ℓ S u u = 0 := by
  apply le_antisymm
  · have h1 := subDist_le_walkLen Γ hℓ (S := S) (SimpleGraph.Walk.nil : Γ.Walk u u)
      (fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; rwa [hw])
    simpa [vertexPathLen] using h1
  · exact subDist_nonneg Γ hℓ S u u

theorem subDist_symm {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (S : Finset (Fin n)) (u v : Fin n) :
    subDist Γ ℓ S u v = subDist Γ ℓ S v u := by
  unfold subDist
  congr 1
  ext d
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.reverse, fun w hw => hp w (by simpa [SimpleGraph.Walk.support_reverse] using hw),
      (vertexPathLen_reverse ℓ p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.reverse, fun w hw => hp w (by simpa [SimpleGraph.Walk.support_reverse] using hw),
      (vertexPathLen_reverse ℓ p).symm⟩

theorem vertexDist_le_subDist {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {u v : Fin n}
    (hreach : SubReach Γ S u v) :
    vertexDist Γ ℓ u v ≤ subDist Γ ℓ S u v := by
  obtain ⟨p₀, hp₀⟩ := hreach
  unfold subDist
  refine le_csInf ⟨vertexPathLen ℓ p₀, p₀, hp₀, rfl⟩ ?_
  rintro d ⟨p, _, rfl⟩
  exact vertexDist_le_walkLen Γ hℓ p

theorem subDist_triangle {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {u w v : Fin n}
    (huw : SubReach Γ S u w) (hwv : SubReach Γ S w v) :
    subDist Γ ℓ S u v ≤ subDist Γ ℓ S u w + subDist Γ ℓ S w v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p₀, hp₀⟩ := huw
  obtain ⟨q₀, hq₀⟩ := hwv
  have hne1 : {d : ℝ | ∃ p : Γ.Walk u w, (∀ z ∈ p.support, z ∈ S) ∧ d = vertexPathLen ℓ p}.Nonempty :=
    ⟨vertexPathLen ℓ p₀, p₀, hp₀, rfl⟩
  have hne2 : {d : ℝ | ∃ q : Γ.Walk w v, (∀ z ∈ q.support, z ∈ S) ∧ d = vertexPathLen ℓ q}.Nonempty :=
    ⟨vertexPathLen ℓ q₀, q₀, hq₀, rfl⟩
  obtain ⟨r₁, ⟨p, hp, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt hne1
    (show subDist Γ ℓ S u w < subDist Γ ℓ S u w + ε / 2 by linarith)
  obtain ⟨r₂, ⟨q, hq, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt hne2
    (show subDist Γ ℓ S w v < subDist Γ ℓ S w v + ε / 2 by linarith)
  have happ := subDist_le_walkLen Γ hℓ (S := S) (p.append q) (fun z hz => by
    rw [SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with hzp | hzq
    · exact hp z hzp
    · exact hq z (List.mem_of_mem_tail hzq))
  rw [vertexPathLen_append] at happ
  linarith

/-- Exact shortest simple path attainment inside `S` for `subDist Γ ℓ S u v`. -/
theorem exists_shortest_subWalk {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {u v : Fin n}
    (hreach : SubReach Γ S u v) :
    ∃ p : Γ.Walk u v, p.IsPath ∧ (∀ w ∈ p.support, w ∈ S) ∧
      vertexPathLen ℓ p = subDist Γ ℓ S u v := by
  classical
  obtain ⟨p₀, hp₀⟩ := hreach
  let Pset : Finset {p : Γ.Walk u v // p.IsPath} :=
    Finset.univ.filter fun p => ∀ w ∈ p.1.support, w ∈ S
  have hne : Pset.Nonempty := by
    refine ⟨⟨p₀.bypass, p₀.bypass_isPath⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩⟩
    exact hp₀ w (SimpleGraph.Walk.support_bypass_subset p₀ hw)
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ :=
    Finset.exists_min_image Pset (fun p => vertexPathLen ℓ p.1) hne
  have hpmin_S : ∀ w ∈ pmin.1.support, w ∈ S := (Finset.mem_filter.mp hpmin_mem).2
  refine ⟨pmin.1, pmin.2, hpmin_S, le_antisymm ?_ (subDist_le_walkLen Γ hℓ pmin.1 hpmin_S)⟩
  unfold subDist
  refine le_csInf ⟨vertexPathLen ℓ p₀, p₀, hp₀, rfl⟩ ?_
  rintro d ⟨q, hqS, rfl⟩
  have hq_mem : (⟨q.bypass, q.bypass_isPath⟩ : {p : Γ.Walk u v // p.IsPath}) ∈ Pset :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => hqS w (SimpleGraph.Walk.support_bypass_subset q hw)⟩
  exact (hpmin_le _ hq_mem).trans (vertexPathLen_bypass_le hℓ q)

/-- Splitting a shortest `S`-walk at any vertex on its support gives exact sub-distances. -/
theorem shortest_subWalk_split {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {u v : Fin n}
    (p : Γ.Walk u v) (hpS : ∀ w ∈ p.support, w ∈ S)
    (hp : vertexPathLen ℓ p = subDist Γ ℓ S u v)
    {w : Fin n} (hw : w ∈ p.support) :
    vertexPathLen ℓ (p.takeUntil w hw) = subDist Γ ℓ S u w ∧
    vertexPathLen ℓ (p.dropUntil w hw) = subDist Γ ℓ S w v ∧
    subDist Γ ℓ S u w + subDist Γ ℓ S w v = subDist Γ ℓ S u v := by
  have hpreS : ∀ z ∈ (p.takeUntil w hw).support, z ∈ S := fun z hz =>
    hpS z (SimpleGraph.Walk.support_takeUntil_subset p hw hz)
  have hpostS : ∀ z ∈ (p.dropUntil w hw).support, z ∈ S := fun z hz =>
    hpS z (SimpleGraph.Walk.support_dropUntil_subset p hw hz)
  have hsum := vertexPathLen_takeUntil_add_dropUntil ℓ p hw
  have h1 := subDist_le_walkLen Γ hℓ (p.takeUntil w hw) hpreS
  have h2 := subDist_le_walkLen Γ hℓ (p.dropUntil w hw) hpostS
  have htri := subDist_triangle Γ hℓ ⟨p.takeUntil w hw, hpreS⟩ ⟨p.dropUntil w hw, hpostS⟩
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Monotone threshold splitting on a shortest simple `S`-path `p : Γ.Walk s₀ x`. -/
theorem shortest_subWalk_first_ge {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {eMax : ℝ} (heMax : 0 ≤ eMax)
    (hedge : ∀ a b : Fin n, Γ.Adj a b → (ℓ a + ℓ b) / 2 ≤ eMax)
    {s₀ x : Fin n} (p : Γ.Walk s₀ x) (hp_path : p.IsPath)
    (hpS : ∀ w ∈ p.support, w ∈ S)
    (hp : vertexPathLen ℓ p = subDist Γ ℓ S s₀ x)
    {t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ subDist Γ ℓ S s₀ x) :
    ∃ (v : Fin n) (hv : v ∈ p.support),
      t ≤ subDist Γ ℓ S s₀ v ∧
      subDist Γ ℓ S s₀ v ≤ t + eMax ∧
      (∀ w ∈ (p.takeUntil v hv).support, w ≠ v → subDist Γ ℓ S s₀ w < t) ∧
      (∀ w ∈ (p.dropUntil v hv).support, t ≤ subDist Γ ℓ S s₀ w) := by
  classical
  have aux : ∀ {u x' : Fin n} (q : Γ.Walk u x'),
      q.IsPath →
      (∀ w (hw : w ∈ q.support),
        subDist Γ ℓ S s₀ w = subDist Γ ℓ S s₀ u + vertexPathLen ℓ (q.takeUntil w hw)) →
      subDist Γ ℓ S s₀ u ≤ t + eMax →
      t ≤ subDist Γ ℓ S s₀ x' →
      ∃ (v : Fin n) (hv : v ∈ q.support),
        t ≤ subDist Γ ℓ S s₀ v ∧
        subDist Γ ℓ S s₀ v ≤ t + eMax ∧
        (∀ w ∈ (q.takeUntil v hv).support, w ≠ v → subDist Γ ℓ S s₀ w < t) ∧
        (∀ w ∈ (q.dropUntil v hv).support, t ≤ subDist Γ ℓ S s₀ w) := by
    intro u x' q
    induction q with
    | @nil z =>
      intro _ _ hle htx'
      refine ⟨z, by simp, htx', hle, ?_, ?_⟩
      · intro w hw hne
        have hw' := SimpleGraph.Walk.support_takeUntil_subset SimpleGraph.Walk.nil (by simp) hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
        exact False.elim (hne hw')
      · intro w hw
        have hw' := SimpleGraph.Walk.support_dropUntil_subset SimpleGraph.Walk.nil (by simp) hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
        exact hw' ▸ htx'
    | @cons a b y hab q' ih =>
      intro hpath hadd hle htx'
      have ha_not_q' : a ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff hab q').mp hpath |>.2
      have hq'_path : q'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hab q').mp hpath |>.1
      by_cases hat : t ≤ subDist Γ ℓ S s₀ a
      · refine ⟨a, by simp, hat, hle, ?_, ?_⟩
        · intro w hw hne
          simp [SimpleGraph.Walk.takeUntil] at hw
          exact False.elim (hne hw)
        · intro w hw
          have hw_sup : w ∈ (SimpleGraph.Walk.cons hab q').support :=
            SimpleGraph.Walk.support_dropUntil_subset _ _ hw
          have h1 := hadd w hw_sup
          have hnn := vertexPathLen_nonneg hℓ ((SimpleGraph.Walk.cons hab q').takeUntil w hw_sup)
          linarith
      · push Not at hat
        have hb_mem : b ∈ (SimpleGraph.Walk.cons hab q').support := by simp
        have hb_eq : subDist Γ ℓ S s₀ b = subDist Γ ℓ S s₀ a + (ℓ a + ℓ b) / 2 := by
          have h1 := hadd b hb_mem
          have h2 : vertexPathLen ℓ ((SimpleGraph.Walk.cons hab q').takeUntil b hb_mem) =
              (ℓ a + ℓ b) / 2 := by
            conv_lhs => unfold SimpleGraph.Walk.takeUntil; rw [dif_neg hab.ne]
            have hnil : q'.takeUntil b (SimpleGraph.Walk.start_mem_support q') = SimpleGraph.Walk.nil := by
              cases q' <;> simp [SimpleGraph.Walk.takeUntil]
            simp only [vertexPathLen, hnil, add_zero]
          linarith
        have hble : subDist Γ ℓ S s₀ b ≤ t + eMax := by linarith [hedge a b hab]
        have hadd' : ∀ w (hw : w ∈ q'.support),
            subDist Γ ℓ S s₀ w = subDist Γ ℓ S s₀ b + vertexPathLen ℓ (q'.takeUntil w hw) := by
          intro w hw
          have hwa : a ≠ w := fun h => ha_not_q' (h ▸ hw)
          have hw' : w ∈ (SimpleGraph.Walk.cons hab q').support := by simp [hw]
          have h1 := hadd w hw'
          have h2 : vertexPathLen ℓ ((SimpleGraph.Walk.cons hab q').takeUntil w hw') =
              (ℓ a + ℓ b) / 2 + vertexPathLen ℓ (q'.takeUntil w hw) := by
            conv_lhs => unfold SimpleGraph.Walk.takeUntil; rw [dif_neg hwa]
            rfl
          linarith
        obtain ⟨v, hv, hvt1, hvt2, hpre, hpost⟩ := ih hq'_path hadd' hble htx'
        have hva : a ≠ v := fun h => ha_not_q' (h ▸ hv)
        have hv' : v ∈ (SimpleGraph.Walk.cons hab q').support := by simp [hv]
        refine ⟨v, hv', hvt1, hvt2, ?_, ?_⟩
        · intro w hw hne
          unfold SimpleGraph.Walk.takeUntil at hw
          rw [dif_neg hva] at hw
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact hat
          · exact hpre w hw' hne
        · intro w hw
          unfold SimpleGraph.Walk.dropUntil at hw
          rw [dif_neg hva] at hw
          exact hpost w hw
  have hs₀S : s₀ ∈ S := hpS s₀ (by simp)
  have hadd0 : ∀ w (hw : w ∈ p.support),
      subDist Γ ℓ S s₀ w = subDist Γ ℓ S s₀ s₀ + vertexPathLen ℓ (p.takeUntil w hw) := by
    intro w hw
    have hsp := shortest_subWalk_split Γ hℓ p hpS hp hw
    rw [subDist_self Γ hℓ hs₀S, zero_add, hsp.1]
  have hs0_le : subDist Γ ℓ S s₀ s₀ ≤ t + eMax := by
    rw [subDist_self Γ hℓ hs₀S]; linarith
  exact aux p hp_path hadd0 hs0_le htx

/-- Closed `subDist` balls inside a subset `S` are connected in `Γ`. -/
theorem subClosedBall_connected {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset (Fin n)} {s : Fin n} (hs : s ∈ S)
    {R : ℝ} (hR : 0 ≤ R) (B : Finset (Fin n))
    (hB : ∀ w : Fin n, w ∈ B ↔ SubReach Γ S s w ∧ subDist Γ ℓ S s w ≤ R) :
    (Γ.induce {w : Fin n | w ∈ B}).Connected := by
  classical
  have hsB : s ∈ B := (hB s).mpr ⟨⟨SimpleGraph.Walk.nil, fun w hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; rwa [hw]⟩,
    by rw [subDist_self Γ hℓ hs]; exact hR⟩
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨s, hsB⟩⟩
  have hto_s : ∀ x : {w : Fin n // w ∈ B},
      (Γ.induce {w : Fin n | w ∈ B}).Reachable ⟨s, hsB⟩ x := by
    intro x
    have hx := (hB x.1).mp x.2
    obtain ⟨p, _, hpS, hp_len⟩ := exists_shortest_subWalk Γ hℓ hx.1
    refine walk_induce_of_subset p hsB x.2 fun w hw => ?_
    have hsp := shortest_subWalk_split Γ hℓ p hpS hp_len hw
    refine (hB w).mpr ⟨⟨p.takeUntil w hw, fun z hz =>
      hpS z (SimpleGraph.Walk.support_takeUntil_subset p hw hz)⟩, ?_⟩
    have hnn := subDist_nonneg Γ hℓ S w x.1
    linarith [hsp.2.2, hx.2]
  exact (hto_s a).symm.trans (hto_s b)

/-! ### 3.1 2-Round Thick-Buffer Overlapping BFS Construction -/

/-- Buffered strip `[2 k r - B₁, (2 k + 4) r + B₁]` around `s₁`. -/
noncomputable def bufSet {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (s₁ : Fin n) (r B₁ : ℝ) (k : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w =>
    2 * (k : ℝ) * r - B₁ ≤ vertexDist Γ ℓ s₁ w ∧
    vertexDist Γ ℓ s₁ w ≤ (2 * (k : ℝ) + 4) * r + B₁

theorem mem_bufSet {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {s₁ : Fin n} {r B₁ : ℝ} {k : ℕ} {w : Fin n} :
    w ∈ bufSet Γ ℓ s₁ r B₁ k ↔
      2 * (k : ℝ) * r - B₁ ≤ vertexDist Γ ℓ s₁ w ∧
      vertexDist Γ ℓ s₁ w ≤ (2 * (k : ℝ) + 4) * r + B₁ := by
  classical
  simp [bufSet]

/-- Round-2 strip inside a Round-1 component `A₁` using distance `subDist Γ ℓ C₁ s₂` in the
buffered component `C₁`. -/
noncomputable def stripSet2 {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (A₁ C₁ : Finset (Fin n)) (s₂ : Fin n) (r : ℝ) (m : ℕ) : Finset (Fin n) := by
  classical
  exact A₁.filter fun w =>
    2 * (m : ℝ) * r ≤ subDist Γ ℓ C₁ s₂ w ∧ subDist Γ ℓ C₁ s₂ w < (2 * (m : ℝ) + 4) * r

theorem mem_stripSet2 {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {A₁ C₁ : Finset (Fin n)} {s₂ : Fin n} {r : ℝ} {m : ℕ} {w : Fin n} :
    w ∈ stripSet2 Γ ℓ A₁ C₁ s₂ r m ↔
      w ∈ A₁ ∧ 2 * (m : ℝ) * r ≤ subDist Γ ℓ C₁ s₂ w ∧
      subDist Γ ℓ C₁ s₂ w < (2 * (m : ℝ) + 4) * r := by
  classical
  simp [stripSet2]

/-- `TwoRoundSpec` witnesses the exact provenance of an output cluster `A₂` of the
2-round thick-buffer overlapping BFS cover (`B₁ = 600 * r`). -/
def TwoRoundSpec {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (s₁ : Fin n) (r : ℝ) (A₂ : Finset (Fin n)) : Prop :=
  ∃ (k : ℕ) (x₁ : Fin n),
    x₁ ∈ stripSet Γ ℓ s₁ r k ∧
    ∃ (m : ℕ) (x₂ : Fin n),
      x₂ ∈ stripSet2 Γ ℓ (subsetComp Γ (stripSet Γ ℓ s₁ r k) x₁)
        (subsetComp Γ (bufSet Γ ℓ s₁ r (600 * r) k) x₁) x₁ r m ∧
      A₂ = subsetComp Γ (stripSet2 Γ ℓ (subsetComp Γ (stripSet Γ ℓ s₁ r k) x₁)
        (subsetComp Γ (bufSet Γ ℓ s₁ r (600 * r) k) x₁) x₁ r m) x₂

/-- **2-Round Thick-Buffer Covering & Overlap `≤ 4`**:
on any connected graph `(Γ, ℓ)` with root `s₁` and radius `r > 0`, the 2-round thick-buffer
(`B₁ = 600 * r`) overlapping BFS cover produces `(M, F)` where:
1. every cluster `F i` satisfies `TwoRoundSpec Γ ℓ s₁ r (F i)`;
2. every closed `r`-ball `B_Γ(v, r)` is contained in some cluster `F i`;
3. every vertex `v` belongs to at most `4` clusters. -/
theorem twoRoundStrips_cover_and_overlap {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (hconn : Γ.Connected) (s₁ : Fin n) {r : ℝ} (hr : 0 < r) :
    ∃ (M : ℕ) (F : Fin M → Finset (Fin n)),
      (∀ i : Fin M, TwoRoundSpec Γ ℓ s₁ r (F i)) ∧
      (∀ v : Fin n, ∃ i : Fin M, ∀ u : Fin n, vertexDist Γ ℓ v u ≤ r → u ∈ F i) ∧
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin M => v ∈ F i).card ≤ 4) := by
  classical
  -- Step 1: Finite upper bound `Kmax` on Round-1 strip index `k`.
  have hKbound : ∃ Kmax : ℕ, ∀ v : Fin n, vertexDist Γ ℓ s₁ v < 2 * (Kmax : ℝ) * r := by
    let U : ℝ := (Finset.univ.sup' ⟨s₁, Finset.mem_univ s₁⟩ fun v => vertexDist Γ ℓ s₁ v) + 2 * r
    refine ⟨⌊U / (2 * r)⌋₊ + 1, fun v => ?_⟩
    have hv : vertexDist Γ ℓ s₁ v ≤
        Finset.univ.sup' ⟨s₁, Finset.mem_univ s₁⟩ (fun v => vertexDist Γ ℓ s₁ v) :=
      Finset.le_sup' (fun v => vertexDist Γ ℓ s₁ v) (Finset.mem_univ v)
    have hfl : U / (2 * r) < ((⌊U / (2 * r)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2r : (0 : ℝ) < 2 * r := by linarith
    have hmul : U < 2 * ((⌊U / (2 * r)⌋₊ + 1 : ℕ) : ℝ) * r := by
      have := (div_lt_iff₀ h2r).mp hfl; linarith
    linarith
  obtain ⟨Kmax, hKmax⟩ := hKbound
  -- Round-1 components for each `k : Fin Kmax`.
  let Comps1 (k : Fin Kmax) : Finset (Finset (Fin n)) :=
    (stripSet Γ ℓ s₁ r k.1).image (subsetComp Γ (stripSet Γ ℓ s₁ r k.1))
  let Idx1 := Σ k : Fin Kmax, {A₁ : Finset (Fin n) // A₁ ∈ Comps1 k}
  -- For each Round-1 component `c₁ = ⟨k, A₁⟩`, pick a canonical root `root1 c₁ ∈ stripSet ...` with `subsetComp = A₁`.
  have hroot1_ex : ∀ c₁ : Idx1,
      ∃ x₁ ∈ stripSet Γ ℓ s₁ r c₁.1.1, subsetComp Γ (stripSet Γ ℓ s₁ r c₁.1.1) x₁ = c₁.2.1 :=
    fun c₁ => Finset.mem_image.mp c₁.2.2
  let root1 (c₁ : Idx1) : Fin n := Classical.choose (hroot1_ex c₁)
  have hroot1_mem : ∀ c₁ : Idx1, root1 c₁ ∈ stripSet Γ ℓ s₁ r c₁.1.1 :=
    fun c₁ => (Classical.choose_spec (hroot1_ex c₁)).1
  have hroot1_eq : ∀ c₁ : Idx1, subsetComp Γ (stripSet Γ ℓ s₁ r c₁.1.1) (root1 c₁) = c₁.2.1 :=
    fun c₁ => (Classical.choose_spec (hroot1_ex c₁)).2
  let C1Of (c₁ : Idx1) : Finset (Fin n) :=
    subsetComp Γ (bufSet Γ ℓ s₁ r (600 * r) c₁.1.1) (root1 c₁)
  -- Helper: `stripSet ⊆ bufSet` and `A₁ ⊆ C₁`.
  have hstrip_sub_buf : ∀ (k : ℕ) (w : Fin n),
      w ∈ stripSet Γ ℓ s₁ r k → w ∈ bufSet Γ ℓ s₁ r (600 * r) k := by
    intro k w hw
    rw [mem_stripSet] at hw; rw [mem_bufSet]
    exact ⟨by linarith, by linarith⟩
  have hA1_sub_C1 : ∀ (c₁ : Idx1), c₁.2.1 ⊆ C1Of c₁ := by
    intro c₁ w hw
    rw [← hroot1_eq c₁] at hw
    obtain ⟨p⟩ := subsetComp_connected Γ (hroot1_mem c₁)
      ⟨root1 c₁, mem_subsetComp_self Γ (hroot1_mem c₁)⟩ ⟨w, hw⟩
    have hlift : ∀ {a b : {z : Fin n // z ∈ subsetComp Γ (stripSet Γ ℓ s₁ r c₁.1.1) (root1 c₁)}}
        (q : (Γ.induce {z : Fin n | z ∈ subsetComp Γ (stripSet Γ ℓ s₁ r c₁.1.1) (root1 c₁)}).Walk a b),
        a.1 ∈ C1Of c₁ → b.1 ∈ C1Of c₁ := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons a₁ a₂ _ hstep _ ih =>
        intro ha1
        have ha2_strip : a₂.1 ∈ stripSet Γ ℓ s₁ r c₁.1.1 :=
          subsetComp_subset Γ _ (root1 c₁) a₂.2
        exact ih (subsetComp_closed_adj Γ ha1 (hstrip_sub_buf c₁.1.1 a₂.1 ha2_strip) hstep)
    exact hlift p (mem_subsetComp_self Γ (hstrip_sub_buf c₁.1.1 (root1 c₁) (hroot1_mem c₁)))
  -- For each `c₁ : Idx1`, pick finite upper bound `Mmax c₁` on Round-2 strip index `m`.
  have hMbound : ∀ c₁ : Idx1, ∃ Mmax : ℕ,
      ∀ v : Fin n, subDist Γ ℓ (C1Of c₁) (root1 c₁) v < 2 * (Mmax : ℝ) * r := by
    intro c₁
    let U : ℝ := (Finset.univ.sup' ⟨root1 c₁, Finset.mem_univ _⟩
      fun v => subDist Γ ℓ (C1Of c₁) (root1 c₁) v) + 2 * r
    refine ⟨⌊U / (2 * r)⌋₊ + 1, fun v => ?_⟩
    have hv : subDist Γ ℓ (C1Of c₁) (root1 c₁) v ≤
        Finset.univ.sup' ⟨root1 c₁, Finset.mem_univ _⟩
          (fun v => subDist Γ ℓ (C1Of c₁) (root1 c₁) v) :=
      Finset.le_sup' (fun v => subDist Γ ℓ (C1Of c₁) (root1 c₁) v) (Finset.mem_univ v)
    have hfl : U / (2 * r) < ((⌊U / (2 * r)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2r : (0 : ℝ) < 2 * r := by linarith
    have hmul : U < 2 * ((⌊U / (2 * r)⌋₊ + 1 : ℕ) : ℝ) * r := by
      have := (div_lt_iff₀ h2r).mp hfl; linarith
    linarith
  let Mmax (c₁ : Idx1) : ℕ := Classical.choose (hMbound c₁)
  have hMmax : ∀ (c₁ : Idx1) (v : Fin n),
      subDist Γ ℓ (C1Of c₁) (root1 c₁) v < 2 * (Mmax c₁ : ℝ) * r :=
    fun c₁ => Classical.choose_spec (hMbound c₁)
  -- Round-2 components for each `(c₁, m)`.
  let Comps2 (c₁ : Idx1) (m : Fin (Mmax c₁)) : Finset (Finset (Fin n)) :=
    (stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m.1).image
      (subsetComp Γ (stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m.1))
  let Idx2 := Σ c₁ : Idx1, Σ m : Fin (Mmax c₁), {A₂ : Finset (Fin n) // A₂ ∈ Comps2 c₁ m}
  let eIdx : Idx2 ≃ Fin (Fintype.card Idx2) := Fintype.equivFin Idx2
  refine ⟨Fintype.card Idx2, fun i => (eIdx.symm i).2.2.1, ?_, ?_, ?_⟩
  · -- 1. Every cluster satisfies `TwoRoundSpec`.
    intro i
    dsimp only
    cases h : eIdx.symm i with
    | mk c₁ rest =>
      rcases rest with ⟨m, ⟨A₂, hA₂_mem⟩⟩
      obtain ⟨x₂, hx₂, hA₂_eq⟩ := Finset.mem_image.mp hA₂_mem
      refine ⟨c₁.1.1, root1 c₁, hroot1_mem c₁, m.1, x₂, ?_, ?_⟩
      · rw [hroot1_eq c₁]; exact hx₂
      · rw [hroot1_eq c₁]; exact hA₂_eq.symm
  · -- 2. Every closed `r`-ball `B_Γ(v, r)` is contained in some output cluster `A₂`.
    intro v
    obtain ⟨k, hk⟩ := halfOpenStrip_cover_exists hr (vertexDist_nonneg Γ hℓ s₁ v)
    have hv_in1 : v ∈ stripSet Γ ℓ s₁ r k :=
      mem_stripSet.mpr (hk (vertexDist Γ ℓ s₁ v) (vertexDist_nonneg Γ hℓ s₁ v) (by simp [hr.le]))
    have hk_lt : k < Kmax := by
      have h1 := (mem_stripSet.mp hv_in1).1
      have h2 := hKmax v
      by_contra hge; push Not at hge
      have h3 : (Kmax : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      have : 2 * (Kmax : ℝ) * r ≤ 2 * (k : ℝ) * r := by nlinarith
      linarith
    let kFin : Fin Kmax := ⟨k, hk_lt⟩
    let A₁ : Finset (Fin n) := subsetComp Γ (stripSet Γ ℓ s₁ r k) v
    have hA₁_mem : A₁ ∈ Comps1 kFin := Finset.mem_image_of_mem _ hv_in1
    let c₁ : Idx1 := ⟨kFin, ⟨A₁, hA₁_mem⟩⟩
    have hv_A₁ : v ∈ c₁.2.1 := mem_subsetComp_self Γ hv_in1
    have hv_C₁ : v ∈ C1Of c₁ := hA1_sub_C1 c₁ hv_A₁
    have hr1_C₁ : root1 c₁ ∈ C1Of c₁ :=
      mem_subsetComp_self Γ (hstrip_sub_buf k (root1 c₁) (hroot1_mem c₁))
    obtain ⟨m, hm⟩ := halfOpenStrip_cover_exists hr (subDist_nonneg Γ hℓ (C1Of c₁) (root1 c₁) v)
    have hv_in2 : v ∈ stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m :=
      mem_stripSet2.mpr ⟨hv_A₁, hm (subDist Γ ℓ (C1Of c₁) (root1 c₁) v)
        (subDist_nonneg Γ hℓ (C1Of c₁) (root1 c₁) v) (by simp [hr.le])⟩
    have hm_lt : m < Mmax c₁ := by
      have h1 := (mem_stripSet2.mp hv_in2).2.1
      have h2 := hMmax c₁ v
      by_contra hge; push Not at hge
      have h3 : (Mmax c₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      have : 2 * (Mmax c₁ : ℝ) * r ≤ 2 * (m : ℝ) * r := by nlinarith
      linarith
    let mFin : Fin (Mmax c₁) := ⟨m, hm_lt⟩
    let A₂ : Finset (Fin n) := subsetComp Γ (stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m) v
    have hA₂_mem : A₂ ∈ Comps2 c₁ mFin := Finset.mem_image_of_mem _ hv_in2
    refine ⟨eIdx ⟨c₁, mFin, ⟨A₂, hA₂_mem⟩⟩, fun u hdu => ?_⟩
    dsimp only
    rw [eIdx.symm_apply_apply]
    dsimp only [A₂]
    obtain ⟨p, _, hp_len⟩ := exists_shortest_walk Γ hℓ (hconn v u)
    -- Every vertex on `p` stays in `stripSet k`, hence in `A₁`, hence in `C₁`!
    have hp_strip1 : ∀ w ∈ p.support, w ∈ stripSet Γ ℓ s₁ r k := by
      intro w hw
      have hsp := shortest_walk_split Γ hℓ p hp_len hw
      have hdvw : vertexDist Γ ℓ v w ≤ r := by
        have hnn := vertexDist_nonneg Γ hℓ w u; linarith [hsp.2.2]
      have h1 := vertexDist_triangle Γ hℓ (hconn s₁ v) (hconn v w)
      have h2 := vertexDist_triangle Γ hℓ (hconn s₁ w) (hconn w v)
      rw [vertexDist_symm Γ ℓ w v] at h2
      have habs : |vertexDist Γ ℓ s₁ w - vertexDist Γ ℓ s₁ v| ≤ r := by
        rw [abs_le]; constructor <;> linarith
      exact mem_stripSet.mpr (hk (vertexDist Γ ℓ s₁ w) (vertexDist_nonneg Γ hℓ s₁ w) habs)
    have hp_A₁ : ∀ w ∈ p.support, w ∈ c₁.2.1 := by
      have hstep : ∀ {a b : Fin n} (q : Γ.Walk a b),
          a ∈ c₁.2.1 → (∀ z ∈ q.support, z ∈ stripSet Γ ℓ s₁ r k) →
          ∀ z ∈ q.support, z ∈ c₁.2.1 := by
        intro a b q
        induction q with
        | nil => intro ha _ z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
        | @cons a₁ a₂ _ h12 q₁ ih =>
          intro ha1 hsub z hz
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          have ha2 : a₂ ∈ c₁.2.1 := subsetComp_closed_adj Γ ha1 (hsub a₂ (by simp)) h12
          rcases hz with rfl | hz'
          · exact ha1
          · exact ih ha2 (fun t ht => hsub t (by simp [ht])) z hz'
      exact hstep p hv_A₁ hp_strip1
    -- Hence for every `w ∈ p.support`, `subDist Γ ℓ (C1Of c₁) v w ≤ r`, so `w ∈ stripSet2 m`!
    have hp_strip2 : ∀ w ∈ p.support, w ∈ stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m := by
      intro w hw
      have hw_A₁ : w ∈ c₁.2.1 := hp_A₁ w hw
      have hw_C₁ : w ∈ C1Of c₁ := hA1_sub_C1 c₁ hw_A₁
      have hpre_C₁ : ∀ z ∈ (p.takeUntil w hw).support, z ∈ C1Of c₁ := fun z hz =>
        hA1_sub_C1 c₁ (hp_A₁ z (SimpleGraph.Walk.support_takeUntil_subset p hw hz))
      have hsp := shortest_walk_split Γ hℓ p hp_len hw
      have hsub_vw : subDist Γ ℓ (C1Of c₁) v w ≤ r := by
        have h1 := subDist_le_walkLen Γ hℓ (p.takeUntil w hw) hpre_C₁
        have hnn := vertexDist_nonneg Γ hℓ w u
        linarith [hsp.1, hsp.2.2]
      have hreach_r1v : SubReach Γ (C1Of c₁) (root1 c₁) v :=
        subReach_of_subsetComp Γ (hstrip_sub_buf k (root1 c₁) (hroot1_mem c₁)) hr1_C₁ hv_C₁
      have hreach_r1w : SubReach Γ (C1Of c₁) (root1 c₁) w :=
        subReach_of_subsetComp Γ (hstrip_sub_buf k (root1 c₁) (hroot1_mem c₁)) hr1_C₁ hw_C₁
      have hreach_vw : SubReach Γ (C1Of c₁) v w := ⟨p.takeUntil w hw, hpre_C₁⟩
      have hreach_wv : SubReach Γ (C1Of c₁) w v :=
        subReach_of_subsetComp Γ (hstrip_sub_buf k (root1 c₁) (hroot1_mem c₁)) hw_C₁ hv_C₁
      have h1 := subDist_triangle Γ hℓ hreach_r1v hreach_vw
      have h2 := subDist_triangle Γ hℓ hreach_r1w hreach_wv
      rw [subDist_symm Γ ℓ (C1Of c₁) w v] at h2
      have habs : |subDist Γ ℓ (C1Of c₁) (root1 c₁) w - subDist Γ ℓ (C1Of c₁) (root1 c₁) v| ≤ r := by
        rw [abs_le]; constructor <;> linarith
      exact mem_stripSet2.mpr ⟨hw_A₁, hm (subDist Γ ℓ (C1Of c₁) (root1 c₁) w)
        (subDist_nonneg Γ hℓ (C1Of c₁) (root1 c₁) w) habs⟩
    -- Walk `p` stays inside `stripSet2 m`, so `u ∈ subsetComp Γ (stripSet2 ...) v`!
    have hstep2 : ∀ {a b : Fin n} (q : Γ.Walk a b),
        a ∈ subsetComp Γ (stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m) v →
        (∀ z ∈ q.support, z ∈ stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m) →
        b ∈ subsetComp Γ (stripSet2 Γ ℓ c₁.2.1 (C1Of c₁) (root1 c₁) r m) v := by
      intro a b q
      induction q with
      | nil => intro ha _; exact ha
      | @cons a₁ a₂ _ h12 q₁ ih =>
        intro ha1 hsub
        exact ih (subsetComp_closed_adj Γ ha1 (hsub a₂ (by simp)) h12)
          (fun z hz => hsub z (by simp [hz]))
    exact hstep2 p (mem_subsetComp_self Γ hv_in2) hp_strip2
  · -- 3. Overlap `≤ 4`: at most 2 Round-1 components containing `v`, each with at most 2 Round-2 components!
    intro v
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card Idx2) => v ∈ (eIdx.symm i).2.2.1).card =
        (Finset.univ.filter fun x : Idx2 => v ∈ x.2.2.1).card := by
      refine Finset.card_bij (fun i _ => eIdx.symm i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact eIdx.symm.injective h
      · intro x hx
        refine ⟨eIdx x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eIdx.symm_apply_apply x⟩
        rw [eIdx.symm_apply_apply]; exact (Finset.mem_filter.mp hx).2
    rw [hbij]
    -- Count `Idx1` containing `v` is `≤ 2`.
    let Hit1 : Finset Idx1 := Finset.univ.filter fun c₁ : Idx1 => v ∈ c₁.2.1
    have hHit1_le : Hit1.card ≤ 2 := by
      have hcard : Hit1.card ≤ ((Finset.range Kmax).filter fun k : ℕ =>
          2 * (k : ℝ) * r ≤ vertexDist Γ ℓ s₁ v ∧ vertexDist Γ ℓ s₁ v < (2 * (k : ℝ) + 4) * r).card := by
        refine Finset.card_le_card_of_injOn (fun c₁ => c₁.1.1) ?_ ?_
        · intro c₁ hc₁
          have hvA : v ∈ c₁.2.1 := (Finset.mem_filter.mp hc₁).2
          have hvS : v ∈ stripSet Γ ℓ s₁ r c₁.1.1 :=
            subsetComp_subset Γ _ (root1 c₁) (hroot1_eq c₁ ▸ hvA)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c₁.1.2,
            mem_stripSet.mp hvS⟩)
        · intro c₁ hc₁ c₂ hc₂ heq
          have hv1 : v ∈ c₁.2.1 := (Finset.mem_filter.mp hc₁).2
          have hv2 : v ∈ c₂.2.1 := (Finset.mem_filter.mp hc₂).2
          have h1 := hroot1_eq c₁
          have h2 := hroot1_eq c₂
          rcases c₁ with ⟨k₁, ⟨A₁, hA₁⟩⟩
          rcases c₂ with ⟨k₂, ⟨A₂, hA₂⟩⟩
          have hk : k₁ = k₂ := Fin.ext heq
          subst hk
          dsimp only at hv1 hv2 h1 h2
          have hAeq : A₁ = A₂ := by
            rw [← h1] at hv1 ⊢; rw [← h2] at hv2 ⊢
            exact (subsetComp_eq_of_mem Γ hv1).symm.trans (subsetComp_eq_of_mem Γ hv2)
          subst hAeq; rfl
      exact hcard.trans (halfOpenStrip_overlap_le_two hr Kmax)
    -- For each `c₁ ∈ Hit1`, the fiber `{x : Idx2 | x.1 = c₁ ∧ v ∈ x.2.2.1}` has card `≤ 2`.
    let Hit2 : Finset Idx2 := Finset.univ.filter fun x : Idx2 => v ∈ x.2.2.1
    have hfiber_le : ∀ c₁ ∈ Hit1, (Hit2.filter fun x : Idx2 => x.1 = c₁).card ≤ 2 := by
      intro c₁ _
      have hcard : (Hit2.filter fun x : Idx2 => x.1 = c₁).card ≤
          ((Finset.range (Mmax c₁)).filter fun m : ℕ =>
            2 * (m : ℝ) * r ≤ subDist Γ ℓ (C1Of c₁) (root1 c₁) v ∧
            subDist Γ ℓ (C1Of c₁) (root1 c₁) v < (2 * (m : ℝ) + 4) * r).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.2.1.1) ?_ ?_
        · intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hvA2 : v ∈ x.2.2.1 := (Finset.mem_filter.mp hx'.1).2
          have hxc : x.1 = c₁ := hx'.2
          rcases x with ⟨c₁', m, ⟨A₂, hA₂⟩⟩
          dsimp only at hxc hvA2
          subst hxc
          obtain ⟨y, _, hyA2⟩ := Finset.mem_image.mp hA₂
          have hvS2 : v ∈ stripSet2 Γ ℓ c₁'.2.1 (C1Of c₁') (root1 c₁') r m.1 :=
            subsetComp_subset Γ _ y (hyA2 ▸ hvA2)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr m.2,
            (mem_stripSet2.mp hvS2).2⟩)
        · intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' := Finset.mem_filter.mp hx₁
          have hx₂' := Finset.mem_filter.mp hx₂
          have hv1 : v ∈ x₁.2.2.1 := (Finset.mem_filter.mp hx₁'.1).2
          have hv2 : v ∈ x₂.2.2.1 := (Finset.mem_filter.mp hx₂'.1).2
          have hc1 : x₁.1 = c₁ := hx₁'.2
          have hc2 : x₂.1 = c₁ := hx₂'.2
          rcases x₁ with ⟨c₁', m₁, ⟨A₂₁, hA₂₁⟩⟩
          rcases x₂ with ⟨c₂', m₂, ⟨A₂₂, hA₂₂⟩⟩
          dsimp only at hc1 hc2 hv1 hv2 heq
          subst hc1 hc2
          have hm : m₁ = m₂ := Fin.ext heq
          subst hm
          obtain ⟨y₁, _, h1⟩ := Finset.mem_image.mp hA₂₁
          obtain ⟨y₂, _, h2⟩ := Finset.mem_image.mp hA₂₂
          have hAeq : A₂₁ = A₂₂ := by
            rw [← h1] at hv1 ⊢; rw [← h2] at hv2 ⊢
            exact (subsetComp_eq_of_mem Γ hv1).symm.trans (subsetComp_eq_of_mem Γ hv2)
          subst hAeq; rfl
      exact hcard.trans (halfOpenStrip_overlap_le_two hr (Mmax c₁))
    -- Every `x ∈ Hit2` has `x.1 ∈ Hit1` (since `A₂ ⊆ stripSet2 ⊆ A₁`).
    have hmap_Hit1 : ∀ x ∈ Hit2, x.1 ∈ Hit1 := by
      intro x hx
      have hvA2 : v ∈ x.2.2.1 := (Finset.mem_filter.mp hx).2
      obtain ⟨y, _, hyA2⟩ := Finset.mem_image.mp x.2.2.2
      have hvS2 := subsetComp_subset Γ _ y (hyA2 ▸ hvA2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_stripSet2.mp hvS2).1⟩
    have hsum : Hit2.card = ∑ c₁ ∈ Hit1, (Hit2.filter fun x : Idx2 => x.1 = c₁).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hx => ⟨x.1, hmap_Hit1 x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hbound4 : ∑ c₁ ∈ Hit1, (Hit2.filter fun x : Idx2 => x.1 = c₁).card ≤ ∑ _c₁ ∈ Hit1, 2 :=
      Finset.sum_le_sum hfiber_le
    simp only [Finset.sum_const, smul_eq_mul] at hbound4
    change Hit2.card ≤ 4
    omega

/-! ## Section 4: Weak Diameter `≤ 60000000 * r` for `(3 * r)`-Fat-`K_4`-Minor-Free Graphs -/

/-! ### 4.1 General Walk Utilities (`walkVertex`, `walk_subwalk`, Minimum-Hop Walks, Band Extraction) -/

/-- Lift connectivity of `Γ.induce {w | w ∈ S}` to an explicit `Γ.Walk` staying inside `S`. -/
theorem exists_walk_in_connected {n : ℕ} {Γ : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hconn : (Γ.induce {w : Fin n | w ∈ S}).Connected) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : Γ.Walk u v, ∀ w ∈ p.support, w ∈ S := by
  obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  have aux : ∀ {a b : {w : Fin n // w ∈ S}} (q : (Γ.induce {w : Fin n | w ∈ S}).Walk a b),
      ∃ q' : Γ.Walk a.1 b.1, ∀ w ∈ q'.support, w ∈ S := by
    intro a b q
    induction q with
    | @nil a₀ => exact ⟨SimpleGraph.Walk.nil, fun w hw => by simp at hw; subst hw; exact a₀.2⟩
    | @cons a₁ a₂ _ hstep _ ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨SimpleGraph.Walk.cons hstep q', fun w hw => by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact a₁.2
        · exact hq' w hw'⟩
  exact aux p

/-- The `i`-th vertex along a walk `q : Γ.Walk u v` (`0 ≤ i ≤ q.length`). -/
def walkVertex {n : ℕ} {Γ : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (q : Γ.Walk u v) (i : ℕ), i ≤ q.length → Fin n
  | u, _, .nil, _, _ => u
  | u, _, .cons _ _, 0, _ => u
  | _, _, .cons _ q', i + 1, hi => walkVertex q' i (Nat.le_of_succ_le_succ hi)

theorem walkVertex_zero {n : ℕ} {Γ : SimpleGraph (Fin n)} {u v : Fin n} (q : Γ.Walk u v) :
    walkVertex q 0 (Nat.zero_le _) = u := by
  cases q <;> rfl

theorem walkVertex_length {n : ℕ} {Γ : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (q : Γ.Walk u v), walkVertex q q.length le_rfl = v
  | _, _, .nil => rfl
  | _, _, .cons _ q' => walkVertex_length q'

theorem walkVertex_mem_support {n : ℕ} {Γ : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (q : Γ.Walk u v) (i : ℕ) (hi : i ≤ q.length),
      walkVertex q i hi ∈ q.support
  | _, _, .nil, _, _ => by simp [walkVertex]
  | _, _, .cons _ _, 0, _ => by simp [walkVertex]
  | _, _, .cons _ q', i + 1, hi => by
    simp only [walkVertex, SimpleGraph.Walk.support_cons, List.mem_cons]
    exact Or.inr (walkVertex_mem_support q' i (Nat.le_of_succ_le_succ hi))

theorem mem_support_iff_walkVertex {n : ℕ} {Γ : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (q : Γ.Walk u v) (w : Fin n),
      w ∈ q.support ↔ ∃ (i : ℕ) (hi : i ≤ q.length), w = walkVertex q i hi
  | u, _, .nil, w => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, SimpleGraph.Walk.length_nil]
    constructor
    · intro h; exact ⟨0, le_rfl, h⟩
    · rintro ⟨i, hi, h⟩; exact h
  | u, _, .cons h q', w => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.length_cons]
    constructor
    · rintro (rfl | hw)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := (mem_support_iff_walkVertex q' w).mp hw
        exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i =>
        right
        exact (mem_support_iff_walkVertex q' _).mpr ⟨i, Nat.le_of_succ_le_succ hi, rfl⟩

theorem walkVertex_adj {n : ℕ} {Γ : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (q : Γ.Walk u v) (i : ℕ) (hi : i + 1 ≤ q.length),
      Γ.Adj (walkVertex q i (Nat.le_of_succ_le hi)) (walkVertex q (i + 1) hi)
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons h q', 0, _ => by
    simp only [walkVertex, walkVertex_zero]
    exact h
  | _, _, .cons _ q', i + 1, hi =>
    walkVertex_adj q' i (Nat.le_of_succ_le_succ hi)

theorem walkVertex_congr {n : ℕ} {Γ : SimpleGraph (Fin n)} {u v : Fin n} (q : Γ.Walk u v)
    {i j : ℕ} (hi : i ≤ q.length) (hj : j ≤ q.length) (h : i = j) :
    walkVertex q i hi = walkVertex q j hj := by
  subst h; rfl

/-- Extract the contiguous subwalk of `q` between indices `i ≤ j ≤ q.length`, with exact
length `j - i` and exact vertex support `{walkVertex q t | i ≤ t ≤ j}`. -/
theorem walk_subwalk_len {n : ℕ} {Γ : SimpleGraph (Fin n)} {u v : Fin n} (q : Γ.Walk u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ q.length) :
    ∃ r : Γ.Walk (walkVertex q i (hij.trans hj)) (walkVertex q j hj),
      r.length = j - i ∧
      (∀ w ∈ r.support, ∃ (t : ℕ) (ht : t ≤ q.length), i ≤ t ∧ t ≤ j ∧ w = walkVertex q t ht) ∧
      (∀ (t : ℕ) (ht : t ≤ q.length), i ≤ t → t ≤ j → walkVertex q t ht ∈ r.support) := by
  have aux : ∀ (d : ℕ) (i₀ : ℕ) (h : i₀ + d ≤ q.length),
      ∃ r : Γ.Walk (walkVertex q i₀ (by omega)) (walkVertex q (i₀ + d) h),
        r.length = d ∧
        (∀ w ∈ r.support, ∃ (t : ℕ) (ht : t ≤ q.length), i₀ ≤ t ∧ t ≤ i₀ + d ∧ w = walkVertex q t ht) ∧
        (∀ (t : ℕ) (ht : t ≤ q.length), i₀ ≤ t → t ≤ i₀ + d → walkVertex q t ht ∈ r.support) := by
    intro d
    induction d with
    | zero =>
      intro i₀ h
      refine ⟨SimpleGraph.Walk.nil, rfl, ?_, ?_⟩
      · intro w hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        exact ⟨i₀, h, le_rfl, le_rfl, hw⟩
      · intro t ht h1 h2
        have hteq : t = i₀ := by omega
        subst hteq; simp
    | succ d ih =>
      intro i₀ h
      obtain ⟨r', hr'_len, hr'_sub, hr'_mem⟩ := ih (i₀ + 1) (by omega)
      have hadj : Γ.Adj (walkVertex q i₀ (by omega)) (walkVertex q (i₀ + 1) (by omega)) :=
        walkVertex_adj q i₀ (by omega)
      let r'' : Γ.Walk (walkVertex q (i₀ + 1) (by omega)) (walkVertex q (i₀ + (d + 1)) h) :=
        r'.copy rfl (walkVertex_congr q (by omega) h (by omega))
      refine ⟨SimpleGraph.Walk.cons hadj r'', by simp [r'', hr'_len], ?_, ?_⟩
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, r'', SimpleGraph.Walk.support_copy] at hw
        rcases hw with rfl | hw'
        · exact ⟨i₀, by omega, le_rfl, by omega, rfl⟩
        · obtain ⟨t, ht, h1, h2, hweq⟩ := hr'_sub w hw'
          exact ⟨t, ht, by omega, by omega, hweq⟩
      · intro t ht h1 h2
        by_cases ht0 : t = i₀
        · subst ht0; simp
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, r'', SimpleGraph.Walk.support_copy]
          right
          exact hr'_mem t ht (by omega) (by omega)
  obtain ⟨r, hr_len, hr1, hr2⟩ := aux (j - i) i (by omega)
  let r' : Γ.Walk (walkVertex q i (hij.trans hj)) (walkVertex q j hj) :=
    r.copy rfl (walkVertex_congr q (by omega) hj (by omega))
  refine ⟨r', by simp [r', hr_len], fun w hw => ?_, fun t ht h1 h2 => ?_⟩
  · simp only [r', SimpleGraph.Walk.support_copy] at hw
    obtain ⟨t, ht, h1, h2, hweq⟩ := hr1 w hw
    exact ⟨t, ht, h1, by omega, hweq⟩
  · simp only [r', SimpleGraph.Walk.support_copy]
    exact hr2 t ht h1 (by omega)

/-- Minimum-hop walk inside `S` from `N₁` to `N₃`: every vertex except the start avoids `N₁`,
and every vertex except the end avoids `N₃`! -/
theorem exists_minHop_subWalk_between {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {S N₁ N₃ : Finset (Fin n)}
    {u₀ v₀ : Fin n} (p₀ : Γ.Walk u₀ v₀) (hp₀S : ∀ w ∈ p₀.support, w ∈ S)
    (hu₀ : u₀ ∈ N₁) (hv₀ : v₀ ∈ N₃) :
    ∃ (a b : Fin n) (Q : Γ.Walk a b),
      a ∈ N₁ ∧ b ∈ N₃ ∧ Q.IsPath ∧
      (∀ w ∈ Q.support, w ∈ S) ∧
      (∀ (i : ℕ) (hi : i ≤ Q.length), 0 < i → walkVertex Q i hi ∉ N₁) ∧
      (∀ (i : ℕ) (hi : i ≤ Q.length), i < Q.length → walkVertex Q i hi ∉ N₃) := by
  classical
  have hex : ∃ k : ℕ, ∃ (a b : Fin n) (Q : Γ.Walk a b),
      Q.length = k ∧ a ∈ N₁ ∧ b ∈ N₃ ∧ ∀ w ∈ Q.support, w ∈ S :=
    ⟨p₀.length, u₀, v₀, p₀, rfl, hu₀, hv₀, hp₀S⟩
  let kmin := Nat.find hex
  obtain ⟨a, b, Qraw, hlen, ha, hb, hQS⟩ := Nat.find_spec hex
  have hmin : ∀ (a' b' : Fin n) (Q' : Γ.Walk a' b'),
      a' ∈ N₁ → b' ∈ N₃ → (∀ w ∈ Q'.support, w ∈ S) → kmin ≤ Q'.length := by
    intro a' b' Q' ha' hb' hQ'S
    exact Nat.find_min' hex ⟨a', b', Q', rfl, ha', hb', hQ'S⟩
  let Q := Qraw.bypass
  have hQ_len_le : Q.length ≤ Qraw.length := SimpleGraph.Walk.length_bypass_le Qraw
  have hQ_S : ∀ w ∈ Q.support, w ∈ S := fun w hw => hQS w (SimpleGraph.Walk.support_bypass_subset Qraw hw)
  have hQ_len : Q.length = kmin := le_antisymm (hQ_len_le.trans hlen.le) (hmin a b Q ha hb hQ_S)
  refine ⟨a, b, Q, ha, hb, Qraw.bypass_isPath, hQ_S, ?_, ?_⟩
  · intro i hi hi_pos hmem
    obtain ⟨r, hr_len, hr_sub, _⟩ := walk_subwalk_len Q hi le_rfl
    have hr_S : ∀ w ∈ r.support, w ∈ S := fun w hw => by
      obtain ⟨t, ht, _, _, rfl⟩ := hr_sub w hw
      exact hQ_S _ (walkVertex_mem_support Q t ht)
    have hge := hmin (walkVertex Q i hi) (walkVertex Q Q.length le_rfl) r hmem
      (by rwa [walkVertex_length]) hr_S
    omega
  · intro i hi hi_lt hmem
    obtain ⟨r, hr_len, hr_sub, _⟩ := walk_subwalk_len Q (Nat.zero_le i) hi
    have hr_S : ∀ w ∈ r.support, w ∈ S := fun w hw => by
      obtain ⟨t, ht, _, _, rfl⟩ := hr_sub w hw
      exact hQ_S _ (walkVertex_mem_support Q t ht)
    have hge := hmin (walkVertex Q 0 (Nat.zero_le _)) (walkVertex Q i hi) r
      (by rwa [walkVertex_zero]) hmem hr_S
    omega

/-- Band extraction along a walk: if `p : Γ.Walk x y` stays in `H`, `f` is `step`-Lipschitz
on edges of `Γ`, `f x ≤ lo`, `hi < f y`, and `lo + step ≤ hi`, then there exist `u₀, v₀ ∈ H`
and a walk `p' : Γ.Walk u₀ v₀` whose support stays inside `H ∩ {lo ≤ f ≤ hi}` with
`lo ≤ f u₀ ≤ lo + step` and `hi - step ≤ f v₀ ≤ hi`. -/
theorem walk_extract_band {n : ℕ} {Γ : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {f : Fin n → ℝ} {step lo hi : ℝ} (hstep : 0 ≤ step)
    (hlip : ∀ a b : Fin n, Γ.Adj a b → |f a - f b| ≤ step)
    (hgap : lo + step ≤ hi)
    {x y : Fin n} (p : Γ.Walk x y) (hpH : ∀ w ∈ p.support, w ∈ H)
    (hx : f x ≤ lo) (hy : hi < f y) :
    ∃ (u₀ v₀ : Fin n) (p' : Γ.Walk u₀ v₀),
      (∀ w ∈ p'.support, w ∈ H ∧ lo ≤ f w ∧ f w ≤ hi) ∧
      (lo ≤ f u₀ ∧ f u₀ ≤ lo + step) ∧
      (hi - step ≤ f v₀ ∧ f v₀ ≤ hi) := by
  classical
  -- Step 1: First index `j ≤ p.length` where `hi < f (walkVertex p j _)`.
  let Jset : Finset ℕ := (Finset.range (p.length + 1)).filter fun t =>
    ∃ ht : t ≤ p.length, hi < f (walkVertex p t ht)
  have hJne : Jset.Nonempty := ⟨p.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), le_rfl, by rwa [walkVertex_length]⟩⟩
  let j := Jset.min' hJne
  have hj_mem := Finset.min'_mem Jset hJne
  obtain ⟨hj_le, hj_gt⟩ := (Finset.mem_filter.mp hj_mem).2
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hveq : walkVertex p j hj_le = x :=
      (walkVertex_congr p hj_le (Nat.zero_le _) hj0).trans (walkVertex_zero p)
    rw [hveq] at hj_gt
    linarith
  have hj1_le : j - 1 ≤ p.length := by omega
  have hall_le_hi : ∀ (t : ℕ) (ht : t ≤ p.length), t ≤ j - 1 → f (walkVertex p t ht) ≤ hi := by
    intro t ht htle
    by_contra hgt; push Not at hgt
    have ht_mem : t ∈ Jset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hgt⟩
    have := Finset.min'_le Jset t ht_mem
    omega
  have hv₀_hi : f (walkVertex p (j - 1) hj1_le) ≤ hi := hall_le_hi (j - 1) hj1_le le_rfl
  have hv₀_lo : hi - step ≤ f (walkVertex p (j - 1) hj1_le) := by
    have hadj : Γ.Adj (walkVertex p (j - 1) hj1_le) (walkVertex p j hj_le) := by
      have h := walkVertex_adj p (j - 1) (by omega)
      rwa [walkVertex_congr p (i := j - 1 + 1) (j := j) (by omega) hj_le (by omega)] at h
    have hdiff := hlip _ _ hadj
    have h1 : f (walkVertex p j hj_le) - f (walkVertex p (j - 1) hj1_le) ≤ step :=
      (le_abs_self _).trans (by rwa [abs_sub_comm])
    linarith
  -- Step 2: Check whether any `t ≤ j - 1` has `f (walkVertex p t _) < lo`.
  let Iset : Finset ℕ := (Finset.range j).filter fun t =>
    ∃ ht : t ≤ p.length, f (walkVertex p t ht) < lo
  by_cases hIne : Iset.Nonempty
  · let t₀ := Iset.max' hIne
    have ht₀_mem := Finset.max'_mem Iset hIne
    have ht₀_lt_j : t₀ < j := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
    obtain ⟨ht₀_le, ht₀_lt_lo⟩ := (Finset.mem_filter.mp ht₀_mem).2
    have ht₀_lt_j1 : t₀ < j - 1 := by
      by_contra hge
      have heq : t₀ = j - 1 := by omega
      have hveq : walkVertex p t₀ ht₀_le = walkVertex p (j - 1) hj1_le :=
        walkVertex_congr p ht₀_le hj1_le heq
      rw [hveq] at ht₀_lt_lo
      linarith
    have hi_le : t₀ + 1 ≤ j - 1 := by omega
    obtain ⟨r, _, hr_sub, _⟩ := walk_subwalk_len p hi_le hj1_le
    refine ⟨walkVertex p (t₀ + 1) (by omega), walkVertex p (j - 1) hj1_le, r, ?_, ?_, hv₀_lo, hv₀_hi⟩
    · intro w hw
      obtain ⟨t, ht, h1, h2, rfl⟩ := hr_sub w hw
      refine ⟨hpH _ (walkVertex_mem_support p t ht), ?_, hall_le_hi t ht h2⟩
      by_contra hlt; push Not at hlt
      have ht_mem : t ∈ Iset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hlt⟩
      have := Finset.le_max' Iset t ht_mem
      omega
    · constructor
      · by_contra hlt; push Not at hlt
        have ht_mem : t₀ + 1 ∈ Iset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, hlt⟩
        have := Finset.le_max' Iset (t₀ + 1) ht_mem
        omega
      · have hadj := walkVertex_adj p t₀ (by omega)
        have hdiff := hlip _ _ hadj
        have h1 : f (walkVertex p (t₀ + 1) (by omega)) - f (walkVertex p t₀ ht₀_le) ≤ step :=
          (le_abs_self _).trans (by rwa [abs_sub_comm])
        linarith
  · -- No `t ≤ j - 1` has `f < lo`, so `t = 0` already has `f x = lo`!
    obtain ⟨r, _, hr_sub, _⟩ := walk_subwalk_len p (Nat.zero_le (j - 1)) hj1_le
    have hx_ge : lo ≤ f (walkVertex p 0 (Nat.zero_le _)) := by
      by_contra hlt; push Not at hlt
      exact hIne ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_pos, Nat.zero_le _, hlt⟩⟩
    refine ⟨walkVertex p 0 (Nat.zero_le _), walkVertex p (j - 1) hj1_le, r, ?_, ?_, hv₀_lo, hv₀_hi⟩
    · intro w hw
      obtain ⟨t, ht, _, h2, rfl⟩ := hr_sub w hw
      refine ⟨hpH _ (walkVertex_mem_support p t ht), ?_, hall_le_hi t ht h2⟩
      by_contra hlt; push Not at hlt
      exact hIne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hlt⟩⟩
    · rw [walkVertex_zero] at hx_ge ⊢
      exact ⟨hx_ge, by linarith⟩

/-! ### 4.2 Two-Round Contradiction Context (`K4Ctx`), Type-1/Type-2 Decomposition, and Case 1 -/

/-- Bundled hypotheses for the weak-diameter contradiction on a 2-round cluster `A₂`. -/
structure K4Ctx where
  n : ℕ
  Γ : SimpleGraph (Fin n)
  ℓ : Fin n → ℝ
  hℓ : ∀ v, 0 ≤ ℓ v
  hconn : Γ.Connected
  r : ℝ
  hr : 0 < r
  hedge : ∀ a b : Fin n, Γ.Adj a b → (ℓ a + ℓ b) / 2 ≤ 2 * r
  s₁ : Fin n
  k : ℕ
  s₂ : Fin n
  hs₂ : s₂ ∈ stripSet Γ ℓ s₁ r k
  m : ℕ
  x₂ : Fin n
  hx₂ : x₂ ∈ stripSet2 Γ ℓ (subsetComp Γ (stripSet Γ ℓ s₁ r k) s₂)
    (subsetComp Γ (bufSet Γ ℓ s₁ r (600 * r) k) s₂) s₂ r m
  p_start : Fin n
  p_end : Fin n
  hp_start : p_start ∈ subsetComp Γ (stripSet2 Γ ℓ (subsetComp Γ (stripSet Γ ℓ s₁ r k) s₂)
    (subsetComp Γ (bufSet Γ ℓ s₁ r (600 * r) k) s₂) s₂ r m) x₂
  hp_end : p_end ∈ subsetComp Γ (stripSet2 Γ ℓ (subsetComp Γ (stripSet Γ ℓ s₁ r k) s₂)
    (subsetComp Γ (bufSet Γ ℓ s₁ r (600 * r) k) s₂) s₂ r m) x₂
  hfar : 60000000 * r < vertexDist Γ ℓ p_start p_end

namespace K4Ctx

def K (c : K4Ctx) : ℝ := 3 * c.r
def R (c : K4Ctx) : ℝ := 1000 * c.K
def L₁ (c : K4Ctx) : ℝ := 2 * (c.k : ℝ) * c.r
def L₂ (c : K4Ctx) : ℝ := 2 * (c.m : ℝ) * c.r

noncomputable def A₁ (c : K4Ctx) : Finset (Fin c.n) :=
  subsetComp c.Γ (stripSet c.Γ c.ℓ c.s₁ c.r c.k) c.s₂

noncomputable def C₁ (c : K4Ctx) : Finset (Fin c.n) :=
  subsetComp c.Γ (bufSet c.Γ c.ℓ c.s₁ c.r (600 * c.r) c.k) c.s₂

noncomputable def A₂ (c : K4Ctx) : Finset (Fin c.n) :=
  subsetComp c.Γ (stripSet2 c.Γ c.ℓ c.A₁ c.C₁ c.s₂ c.r c.m) c.x₂

noncomputable def U₁ (c : K4Ctx) : Finset (Fin c.n) := by
  classical
  exact Finset.univ.filter fun w => vertexDist c.Γ c.ℓ c.s₁ w ≤ c.L₁ - 700 * c.K

noncomputable def U₂ (c : K4Ctx) : Finset (Fin c.n) := by
  classical
  exact Finset.univ.filter fun w => w ∈ c.C₁ ∧ subDist c.Γ c.ℓ c.C₁ c.s₂ w ≤ c.L₂ - 100 * c.K

def IsType1 (c : K4Ctx) (x : Fin c.n) : Prop :=
  ∃ Q₁ : c.Γ.Walk c.s₁ x, Q₁.IsPath ∧
    vertexPathLen c.ℓ Q₁ = vertexDist c.Γ c.ℓ c.s₁ x ∧
    ∀ w ∈ Q₁.support, c.L₁ - 700 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w →
      ∀ v ∈ c.U₂, 20 * c.K ≤ vertexDist c.Γ c.ℓ w v

theorem K_pos (c : K4Ctx) : 0 < c.K := by unfold K; linarith [c.hr]
theorem R_pos (c : K4Ctx) : 0 < c.R := by unfold R; linarith [c.K_pos]
theorem R_eq_K (c : K4Ctx) : c.R = 1000 * c.K := rfl
theorem eMax_lt_K (c : K4Ctx) : 2 * c.r < c.K := by unfold K; linarith [c.hr]
theorem far_in_R (c : K4Ctx) : 20000 * c.R < vertexDist c.Γ c.ℓ c.p_start c.p_end := by
  have : 20000 * c.R = 60000000 * c.r := by unfold R K; ring
  linarith [c.hfar]

theorem s₂_mem_buf (c : K4Ctx) : c.s₂ ∈ bufSet c.Γ c.ℓ c.s₁ c.r (600 * c.r) c.k := by
  have h := mem_stripSet.mp c.hs₂
  rw [mem_bufSet]
  exact ⟨by linarith [c.hr], by linarith [c.hr]⟩

theorem s₂_mem_C₁ (c : K4Ctx) : c.s₂ ∈ c.C₁ :=
  mem_subsetComp_self c.Γ c.s₂_mem_buf

theorem A₁_sub_C₁ (c : K4Ctx) : c.A₁ ⊆ c.C₁ := by
  intro w hw
  obtain ⟨p⟩ := subsetComp_connected c.Γ c.hs₂ ⟨c.s₂, mem_subsetComp_self c.Γ c.hs₂⟩ ⟨w, hw⟩
  have hlift : ∀ {a b : {z : Fin c.n // z ∈ c.A₁}}
      (q : (c.Γ.induce {z : Fin c.n | z ∈ c.A₁}).Walk a b), a.1 ∈ c.C₁ → b.1 ∈ c.C₁ := by
    intro a b q
    induction q with
    | nil => intro ha; exact ha
    | @cons a₁ a₂ _ hstep _ ih =>
      intro ha1
      have hstrip := mem_stripSet.mp (subsetComp_subset c.Γ _ c.s₂ a₂.2)
      have hbuf : a₂.1 ∈ bufSet c.Γ c.ℓ c.s₁ c.r (600 * c.r) c.k :=
        mem_bufSet.mpr ⟨by linarith [c.hr], by linarith [c.hr]⟩
      exact ih (subsetComp_closed_adj c.Γ ha1 hbuf hstep)
  exact hlift p c.s₂_mem_C₁

theorem A₂_sub_A₁ (c : K4Ctx) : c.A₂ ⊆ c.A₁ := fun w hw =>
  (mem_stripSet2.mp (subsetComp_subset c.Γ _ c.x₂ hw)).1

theorem A₂_sub_C₁ (c : K4Ctx) : c.A₂ ⊆ c.C₁ := fun w hw => c.A₁_sub_C₁ (c.A₂_sub_A₁ hw)

theorem A₂_bounds (c : K4Ctx) {w : Fin c.n} (hw : w ∈ c.A₂) :
    c.L₁ ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧ vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ + 2 * c.K ∧
    c.L₂ ≤ subDist c.Γ c.ℓ c.C₁ c.s₂ w ∧ subDist c.Γ c.ℓ c.C₁ c.s₂ w < c.L₂ + 2 * c.K := by
  have h2 := mem_stripSet2.mp (subsetComp_subset c.Γ _ c.x₂ hw)
  have h1 := mem_stripSet.mp (subsetComp_subset c.Γ _ c.s₂ h2.1)
  unfold L₁ L₂ K
  exact ⟨h1.1, by linarith [c.hr, h1.2], h2.2.1, by linarith [c.hr, h2.2.2]⟩

theorem C₁_depth_bounds (c : K4Ctx) {w : Fin c.n} (hw : w ∈ c.C₁) :
    c.L₁ - 200 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
    vertexDist c.Γ c.ℓ c.s₁ w ≤ c.L₁ + 202 * c.K := by
  have hb := mem_bufSet.mp (subsetComp_subset c.Γ _ c.s₂ hw)
  unfold L₁ K
  exact ⟨by linarith [c.hr, hb.1], by linarith [c.hr, hb.2]⟩

theorem L₁_gt (c : K4Ctx) : 1000 * c.K < c.L₁ := by
  have h1 := c.A₂_bounds c.hp_start
  have h2 := c.A₂_bounds c.hp_end
  have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start c.s₁) (c.hconn c.s₁ c.p_end)
  rw [vertexDist_symm c.Γ c.ℓ c.p_start c.s₁] at htri
  have hfar := c.far_in_R
  have hR := c.R_eq_K
  linarith [c.K_pos]

theorem L₂_gt (c : K4Ctx) : 1000 * c.K < c.L₂ := by
  have h1 := c.A₂_bounds c.hp_start
  have h2 := c.A₂_bounds c.hp_end
  have hr1 : SubReach c.Γ c.C₁ c.p_start c.s₂ :=
    subReach_of_subsetComp c.Γ c.s₂_mem_buf (c.A₂_sub_C₁ c.hp_start) c.s₂_mem_C₁
  have hr2 : SubReach c.Γ c.C₁ c.s₂ c.p_end :=
    subReach_of_subsetComp c.Γ c.s₂_mem_buf c.s₂_mem_C₁ (c.A₂_sub_C₁ c.hp_end)
  have hr12 : SubReach c.Γ c.C₁ c.p_start c.p_end :=
    subReach_of_subsetComp c.Γ c.s₂_mem_buf (c.A₂_sub_C₁ c.hp_start) (c.A₂_sub_C₁ c.hp_end)
  have hle := vertexDist_le_subDist c.Γ c.hℓ hr12
  have htri := subDist_triangle c.Γ c.hℓ hr1 hr2
  rw [subDist_symm c.Γ c.ℓ c.C₁ c.p_start c.s₂] at htri
  have hfar := c.far_in_R
  have hR := c.R_eq_K
  linarith [c.K_pos]

theorem mem_U₁ (c : K4Ctx) {w : Fin c.n} :
    w ∈ c.U₁ ↔ vertexDist c.Γ c.ℓ c.s₁ w ≤ c.L₁ - 700 * c.K := by
  classical simp [U₁]

theorem mem_U₂ (c : K4Ctx) {w : Fin c.n} :
    w ∈ c.U₂ ↔ w ∈ c.C₁ ∧ subDist c.Γ c.ℓ c.C₁ c.s₂ w ≤ c.L₂ - 100 * c.K := by
  classical simp [U₂]

theorem s₁_mem_U₁ (c : K4Ctx) : c.s₁ ∈ c.U₁ := by
  rw [c.mem_U₁, vertexDist_self c.Γ c.hℓ c.s₁]
  linarith [c.L₁_gt, c.K_pos]

theorem s₂_mem_U₂ (c : K4Ctx) : c.s₂ ∈ c.U₂ := by
  rw [c.mem_U₂, subDist_self c.Γ c.hℓ c.s₂_mem_C₁]
  exact ⟨c.s₂_mem_C₁, by linarith [c.L₂_gt, c.K_pos]⟩

theorem U₁_connected (c : K4Ctx) : (c.Γ.induce {w | w ∈ c.U₁}).Connected :=
  closedBall_connected c.Γ c.hℓ c.s₁ (R := c.L₁ - 700 * c.K) (by linarith [c.L₁_gt, c.K_pos]) c.U₁
    (fun w => by rw [c.mem_U₁]; simp [c.hconn c.s₁ w])

theorem subReach_C₁ (c : K4Ctx) {u v : Fin c.n} (hu : u ∈ c.C₁) (hv : v ∈ c.C₁) :
    SubReach c.Γ c.C₁ u v :=
  subReach_of_subsetComp c.Γ c.s₂_mem_buf hu hv

theorem U₂_connected (c : K4Ctx) : (c.Γ.induce {w | w ∈ c.U₂}).Connected := by
  refine subClosedBall_connected c.Γ c.hℓ c.s₂_mem_C₁ (R := c.L₂ - 100 * c.K)
    (by linarith [c.L₂_gt, c.K_pos]) c.U₂ ?_
  intro w
  rw [c.mem_U₂]
  constructor
  · rintro ⟨hwC, hd⟩
    exact ⟨c.subReach_C₁ c.s₂_mem_C₁ hwC, hd⟩
  · rintro ⟨⟨p, hpC⟩, hd⟩
    exact ⟨hpC w (by simp), hd⟩

theorem dist_ge_depth_diff (c : K4Ctx) (a b : Fin c.n) :
    vertexDist c.Γ c.ℓ c.s₁ b - vertexDist c.Γ c.ℓ c.s₁ a ≤ vertexDist c.Γ c.ℓ a b := by
  have := vertexDist_triangle c.Γ c.hℓ (c.hconn c.s₁ a) (c.hconn a b)
  linarith

theorem dist_ge_depth_diff' (c : K4Ctx) (a b : Fin c.n) :
    vertexDist c.Γ c.ℓ c.s₁ a - vertexDist c.Γ c.ℓ c.s₁ b ≤ vertexDist c.Γ c.ℓ a b := by
  rw [vertexDist_symm c.Γ c.ℓ a b]
  exact c.dist_ge_depth_diff b a

theorem no_edge_of_sep (c : K4Ctx) {X Y : Finset (Fin c.n)}
    (hsep : ∀ u ∈ X, ∀ v ∈ Y, c.K < vertexDist c.Γ c.ℓ u v) :
    Disjoint X Y ∧ ∀ u ∈ X, ∀ v ∈ Y, ¬ c.Γ.Adj u v := by
  refine ⟨Finset.disjoint_left.mpr fun u huX huY => ?_, fun u hu v hv hadj => ?_⟩
  · have := hsep u huX u huY; rw [vertexDist_self c.Γ c.hℓ u] at this; linarith [c.K_pos]
  · have h1 := hsep u hu v hv
    have h2 := (vertexDist_le_adj c.Γ c.hℓ hadj).trans (c.hedge u v hadj)
    linarith [c.eMax_lt_K]

/-- Any walk starting in `A₁` that exits `C₁` has length `> 200 * K` (since it must exit `bufSet`). -/
theorem walk_exit_C₁_len_gt (c : K4Ctx) {x y : Fin c.n} (hx : x ∈ c.A₁)
    (p : c.Γ.Walk x y) (hexit : ∃ w ∈ p.support, w ∉ c.C₁) :
    200 * c.K < vertexPathLen c.ℓ p := by
  -- Some vertex on `p` must lie outside `bufSet` (else `subsetComp_closed_adj` keeps `p` inside `C₁`).
  have hout : ∃ z ∈ p.support, z ∉ bufSet c.Γ c.ℓ c.s₁ c.r (600 * c.r) c.k := by
    by_contra hall
    push Not at hall
    have hkeep : ∀ {a b : Fin c.n} (q : c.Γ.Walk a b),
        a ∈ c.C₁ → (∀ z ∈ q.support, z ∈ bufSet c.Γ c.ℓ c.s₁ c.r (600 * c.r) c.k) →
        ∀ z ∈ q.support, z ∈ c.C₁ := by
      intro a b q
      induction q with
      | nil => intro ha _ z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
      | @cons a₁ a₂ _ h12 q₁ ih =>
        intro ha1 hsub z hz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        have ha2 : a₂ ∈ c.C₁ := subsetComp_closed_adj c.Γ ha1 (hsub a₂ (by simp)) h12
        rcases hz with rfl | hz'
        · exact ha1
        · exact ih ha2 (fun t ht => hsub t (by simp [ht])) z hz'
    obtain ⟨w, hw_sup, hw_not⟩ := hexit
    exact hw_not (hkeep p (c.A₁_sub_C₁ hx) hall w hw_sup)
  obtain ⟨z, hz_sup, hz_out⟩ := hout
  have hxS := mem_stripSet.mp (subsetComp_subset c.Γ _ c.s₂ hx)
  rw [mem_bufSet, not_and_or, not_le, not_le] at hz_out
  have hdz : 200 * c.K < vertexDist c.Γ c.ℓ x z := by
    rcases hz_out with hlo | hhi
    · have h1 := c.dist_ge_depth_diff' x z
      have hK : 200 * c.K = 600 * c.r := by unfold K; ring
      linarith [hxS.1]
    · have h1 := c.dist_ge_depth_diff x z
      have hK : 200 * c.K = 600 * c.r := by unfold K; ring
      linarith [hxS.2]
  have hpre := vertexDist_le_walkLen c.Γ c.hℓ (p.takeUntil z hz_sup)
  have hsum := vertexPathLen_takeUntil_add_dropUntil c.ℓ p hz_sup
  have hnn := vertexPathLen_nonneg c.hℓ (p.dropUntil z hz_sup)
  linarith

/-- Key buffer lemma: for `x ∈ A₂` and `u ∈ C₁` with `subDist C₁ s₂ u ≤ L₂ - δ` (where `δ ≤ 200 * K`),
we have `δ ≤ vertexDist Γ ℓ x u` (and strictly `<` gives strictly `>`). -/
theorem dist_A₂_to_C₁_ge (c : K4Ctx) {x u : Fin c.n} (hx : x ∈ c.A₂) (hu : u ∈ c.C₁)
    {δ : ℝ} (hδ : δ ≤ 200 * c.K) (hd : subDist c.Γ c.ℓ c.C₁ c.s₂ u ≤ c.L₂ - δ) :
    δ ≤ vertexDist c.Γ c.ℓ x u := by
  obtain ⟨p, _, hp_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn x u)
  by_cases hin : ∀ w ∈ p.support, w ∈ c.C₁
  · have h1 := subDist_le_walkLen c.Γ c.hℓ p hin
    have htri := subDist_triangle c.Γ c.hℓ
      (c.subReach_C₁ c.s₂_mem_C₁ hu)
      (c.subReach_C₁ hu (c.A₂_sub_C₁ hx))
    rw [subDist_symm c.Γ c.ℓ c.C₁ u x] at htri
    have hx_lo := (c.A₂_bounds hx).2.2.1
    linarith
  · push Not at hin
    have hgt := c.walk_exit_C₁_len_gt (c.A₂_sub_A₁ hx) p hin
    linarith

theorem dist_A₂_to_C₁_gt (c : K4Ctx) {x u : Fin c.n} (hx : x ∈ c.A₂) (hu : u ∈ c.C₁)
    {δ : ℝ} (hδ : δ ≤ 200 * c.K) (hd : subDist c.Γ c.ℓ c.C₁ c.s₂ u < c.L₂ - δ) :
    δ < vertexDist c.Γ c.ℓ x u := by
  obtain ⟨p, _, hp_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn x u)
  by_cases hin : ∀ w ∈ p.support, w ∈ c.C₁
  · have h1 := subDist_le_walkLen c.Γ c.hℓ p hin
    have htri := subDist_triangle c.Γ c.hℓ
      (c.subReach_C₁ c.s₂_mem_C₁ hu)
      (c.subReach_C₁ hu (c.A₂_sub_C₁ hx))
    rw [subDist_symm c.Γ c.ℓ c.C₁ u x] at htri
    have hx_lo := (c.A₂_bounds hx).2.2.1
    linarith
  · push Not at hin
    have hgt := c.walk_exit_C₁_len_gt (c.A₂_sub_A₁ hx) p hin
    linarith

theorem dist_U₁_U₂ (c : K4Ctx) {u v : Fin c.n} (hu : u ∈ c.U₁) (hv : v ∈ c.U₂) :
    500 * c.K ≤ vertexDist c.Γ c.ℓ u v := by
  have h1 := c.mem_U₁.mp hu
  have h2 := (c.C₁_depth_bounds (c.mem_U₂.mp hv).1).1
  linarith [c.dist_ge_depth_diff u v]

theorem dist_A₂_U₂ (c : K4Ctx) {x v : Fin c.n} (hx : x ∈ c.A₂) (hv : v ∈ c.U₂) :
    100 * c.K ≤ vertexDist c.Γ c.ℓ x v :=
  c.dist_A₂_to_C₁_ge hx (c.mem_U₂.mp hv).1 (by linarith [c.K_pos]) (c.mem_U₂.mp hv).2

/-- **Type-2 Decomposition (`type2_decomp`)**:
for any Type-2 vertex `x ∈ A₂` (`¬ c.IsType1 x`), there exist:
- a connected set `Pstar ⊆ B(x, R)` containing `x` and some `w_u ∈ U₂`, with `d(s₁, ·) ≥ L₁ - 300 * K`
  and `d(·, x) < 350 * K`;
- a connected trimmed path `Htop` between `U₁` and `Pstar` (`Disjoint U₁ Htop`, `Disjoint Pstar Htop`,
  adjacent to both `U₁` and `Pstar`) whose every vertex satisfies
  `L₁ - 700 * K < d(s₁, w) < L₁ - 300 * K` and `d(w, x) < 702 * K`;
- and a walk `HtopWalk : s₁ → v_mid` (`v_mid ∈ Pstar`) whose every vertex `w ≠ v_mid` has
  `d(s₁, w) < L₁ - 300 * K` and every `w ∉ U₁` has `d(w, x) < 702 * K`! -/
theorem type2_decomp (c : K4Ctx) {x : Fin c.n} (hx : x ∈ c.A₂) (hnot1 : ¬ c.IsType1 x) :
    ∃ (Pstar Htop : Finset (Fin c.n)) (w_u v_mid : Fin c.n) (HtopWalk : c.Γ.Walk c.s₁ v_mid),
      x ∈ Pstar ∧ w_u ∈ Pstar ∧ w_u ∈ c.U₂ ∧ v_mid ∈ Pstar ∧
      (c.Γ.induce {w | w ∈ Pstar}).Connected ∧
      (∀ w ∈ Pstar, c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧ vertexDist c.Γ c.ℓ w x < 350 * c.K) ∧
      Htop.Nonempty ∧ (c.Γ.induce {w | w ∈ Htop}).Connected ∧
      Disjoint c.U₁ Htop ∧ Disjoint Pstar Htop ∧
      (∃ u ∈ c.U₁, ∃ a ∈ Htop, c.Γ.Adj u a) ∧ (∃ p ∈ Pstar, ∃ b ∈ Htop, c.Γ.Adj p b) ∧
      (∀ w ∈ Htop, c.L₁ - 700 * c.K < vertexDist c.Γ c.ℓ c.s₁ w ∧
        vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K ∧ vertexDist c.Γ c.ℓ w x < 702 * c.K) ∧
      (∀ w ∈ HtopWalk.support, w ≠ v_mid → vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K) ∧
      (∀ w ∈ HtopWalk.support, w ∉ c.U₁ → vertexDist c.Γ c.ℓ w x < 702 * c.K) := by
  classical
  obtain ⟨Q₁, hQ₁_path, hQ₁_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn c.s₁ x)
  have hclose : ∃ z ∈ Q₁.support, c.L₁ - 700 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ z ∧
      ∃ w_u ∈ c.U₂, vertexDist c.Γ c.ℓ z w_u < 20 * c.K := by
    by_contra hno
    push Not at hno
    exact hnot1 ⟨Q₁, hQ₁_path, hQ₁_len, hno⟩
  obtain ⟨z, hz_sup, _, w_u, hw_u, hzw⟩ := hclose
  have hxB := c.A₂_bounds hx
  have hz_depth : c.L₁ - 220 * c.K < vertexDist c.Γ c.ℓ c.s₁ z := by
    have hwu_depth := (c.C₁_depth_bounds (c.mem_U₂.mp hw_u).1).1
    have h1 := c.dist_ge_depth_diff z w_u
    linarith
  -- Split `Q₁` at threshold `L₁ - 300 * K`.
  obtain ⟨v_mid, hv_mid, hvm_lo, hvm_hi, hQ₁_pre, hQ₁_post⟩ :=
    shortest_walk_first_ge c.Γ c.hℓ (by linarith [c.hr] : (0 : ℝ) ≤ 2 * c.r) c.hedge
      Q₁ hQ₁_path hQ₁_len (t := c.L₁ - 300 * c.K)
      (by linarith [c.L₁_gt, c.K_pos]) (by linarith [hxB.1, c.K_pos])
  -- `z` must lie on `Q₁.dropUntil v_mid hv_mid` (since `d(s₁, z) > L₁ - 220 K > L₁ - 299 K ≥ d(s₁, v_mid)`).
  have hz_drop : z ∈ (Q₁.dropUntil v_mid hv_mid).support := by
    have happ := SimpleGraph.Walk.take_spec Q₁ hv_mid
    have hz_in : z ∈ ((Q₁.takeUntil v_mid hv_mid).append (Q₁.dropUntil v_mid hv_mid)).support := by
      rwa [happ]
    rw [SimpleGraph.Walk.support_append] at hz_in
    rcases List.mem_append.mp hz_in with hz_pre | hz_tail
    · by_cases hzeq : z = v_mid
      · subst hzeq; simp
      · have hlt := hQ₁_pre z hz_pre hzeq
        linarith [c.K_pos]
    · exact List.mem_of_mem_tail hz_tail
  -- Shortest walk `S` from `z` to `w_u` of length `< 20 * K`.
  obtain ⟨S, _, hS_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn z w_u)
  let Hbot : Finset (Fin c.n) := (Q₁.dropUntil v_mid hv_mid).support.toFinset
  let Sset : Finset (Fin c.n) := S.support.toFinset
  let Pstar : Finset (Fin c.n) := Hbot ∪ Sset
  have hPstar_conn : (c.Γ.induce {w | w ∈ Pstar}).Connected :=
    connected_union_of_inter (walk_support_connected (Q₁.dropUntil v_mid hv_mid))
      (walk_support_connected S)
      (Or.inl ⟨z, List.mem_toFinset.mpr hz_drop, List.mem_toFinset.mpr (by simp)⟩)
  have hPstar_props : ∀ w ∈ Pstar,
      c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧ vertexDist c.Γ c.ℓ w x < 350 * c.K := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwH | hwS
    · have hw_drop := List.mem_toFinset.mp hwH
      have hw_Q₁ := SimpleGraph.Walk.support_dropUntil_subset Q₁ hv_mid hw_drop
      have hsp := shortest_walk_split c.Γ c.hℓ Q₁ hQ₁_len hw_Q₁
      have hlo := hQ₁_post w hw_drop
      exact ⟨hlo, by linarith [hxB.2.1, hsp.2.2, c.K_pos]⟩
    · have hw_S := List.mem_toFinset.mp hwS
      have hspS := shortest_walk_split c.Γ c.hℓ S hS_len hw_S
      have hdwz : vertexDist c.Γ c.ℓ z w < 20 * c.K := by
        have hnn := vertexDist_nonneg c.Γ c.hℓ w w_u
        linarith [hspS.2.2]
      have hspz := shortest_walk_split c.Γ c.hℓ Q₁ hQ₁_len hz_sup
      have hdzx : vertexDist c.Γ c.ℓ z x < 222 * c.K := by linarith [hxB.2.1, hspz.2.2]
      have htri1 := vertexDist_triangle c.Γ c.hℓ (c.hconn w z) (c.hconn z x)
      rw [vertexDist_symm c.Γ c.ℓ w z] at htri1
      have hdepth := c.dist_ge_depth_diff' z w
      exact ⟨by linarith [c.K_pos], by linarith [c.K_pos]⟩
  -- Trim `Htop` from `Q₁.takeUntil v_mid hv_mid` between `U₁` and `Pstar`!
  have hsep_U₁_P : ∀ u ∈ c.U₁, ∀ p ∈ Pstar, c.K < vertexDist c.Γ c.ℓ u p := by
    intro u hu p hp
    have h1 := c.mem_U₁.mp hu
    have h2 := (hPstar_props p hp).1
    linarith [c.dist_ge_depth_diff u p, c.K_pos]
  have hvm_P : v_mid ∈ Pstar := Finset.mem_union_left Sset (List.mem_toFinset.mpr (by simp))
  obtain ⟨Htop, hH_ne, hH_conn, hH_sub, hH_d1, hH_dP, hH_a1, hH_aP⟩ :=
    walk_trim_between (c.no_edge_of_sep hsep_U₁_P).1 (c.no_edge_of_sep hsep_U₁_P).2
      (Q₁.takeUntil v_mid hv_mid) c.s₁_mem_U₁ hvm_P
  refine ⟨Pstar, Htop, w_u, v_mid, Q₁.takeUntil v_mid hv_mid,
    Finset.mem_union_left Sset (List.mem_toFinset.mpr (by simp)),
    Finset.mem_union_right Hbot (List.mem_toFinset.mpr (by simp)),
    hw_u, hvm_P, hPstar_conn, hPstar_props,
    hH_ne, hH_conn, hH_d1, hH_dP, hH_a1, hH_aP, ?_, hQ₁_pre, ?_⟩
  · intro w hw
    have hw_take := List.mem_toFinset.mp (hH_sub hw)
    have hw_Q₁ := SimpleGraph.Walk.support_takeUntil_subset Q₁ hv_mid hw_take
    have hnotU₁ : w ∉ c.U₁ := Finset.disjoint_right.mp hH_d1 hw
    have hnotP : w ∉ Pstar := Finset.disjoint_right.mp hH_dP hw
    have hlo : c.L₁ - 700 * c.K < vertexDist c.Γ c.ℓ c.s₁ w := by
      rw [c.mem_U₁, not_le] at hnotU₁; exact hnotU₁
    have hhi : vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K :=
      hQ₁_pre w hw_take (fun h => hnotP (h ▸ hvm_P))
    have hsp := shortest_walk_split c.Γ c.hℓ Q₁ hQ₁_len hw_Q₁
    exact ⟨hlo, hhi, by linarith [hxB.2.1, hsp.2.2]⟩
  · intro w hw hnotU₁
    have hw_Q₁ := SimpleGraph.Walk.support_takeUntil_subset Q₁ hv_mid hw
    have hlo : c.L₁ - 700 * c.K < vertexDist c.Γ c.ℓ c.s₁ w := by
      rw [c.mem_U₁, not_le] at hnotU₁; exact hnotU₁
    have hsp := shortest_walk_split c.Γ c.hℓ Q₁ hQ₁_len hw_Q₁
    linarith [hxB.2.1, hsp.2.2]

/-- **Case 1 (`k4_case1_hasKFatMinor`)**:
if the ball-truncated component `H ⊆ A₂ ∩ {f ≤ 1000 * R}` contains two Type-1 vertices
`a₀, b₀ ∈ H` with `f a₀ ≤ 250 * R` and `450 * R ≤ f b₀ ≤ 700 * R`, then `Γ` has a
`K`-fat `K_4`-minor (`HasKFatCliqueMinor c.Γ c.ℓ 4 c.K`). -/
theorem k4_case1_hasKFatMinor (c : K4Ctx) (H : Finset (Fin c.n))
    (hH_sub : H ⊆ c.A₂)
    (hH_conn : (c.Γ.induce {w | w ∈ H}).Connected)
    (hH_f : ∀ w ∈ H, vertexDist c.Γ c.ℓ c.p_start w ≤ 1000 * c.R)
    {a₀ b₀ : Fin c.n} (ha₀H : a₀ ∈ H) (hb₀H : b₀ ∈ H)
    (ha₀_t1 : c.IsType1 a₀) (hb₀_t1 : c.IsType1 b₀)
    (ha₀_f : vertexDist c.Γ c.ℓ c.p_start a₀ ≤ 250 * c.R)
    (hb₀_f : 450 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start b₀) :
    HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
  classical
  have hR := c.R_eq_K
  have hK := c.K_pos
  -- Helper: build branch `X(x)` and trimmed edges `E0X`, `E1X` for any Type-1 `x ∈ A₂`.
  have mkType1Branch : ∀ {x : Fin c.n} (hx : x ∈ c.A₂), c.IsType1 x →
      ∃ (Bx E0x E1x : Finset (Fin c.n)),
        x ∈ Bx ∧ (c.Γ.induce {w | w ∈ Bx}).Connected ∧
        (∀ w ∈ Bx, c.L₁ - 210 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
          vertexDist c.Γ c.ℓ w x < 212 * c.K ∧ ∀ v ∈ c.U₂, 10 * c.K ≤ vertexDist c.Γ c.ℓ w v) ∧
        E0x.Nonempty ∧ (c.Γ.induce {w | w ∈ E0x}).Connected ∧
        Disjoint c.U₁ E0x ∧ Disjoint Bx E0x ∧
        (∃ u ∈ c.U₁, ∃ y ∈ E0x, c.Γ.Adj u y) ∧ (∃ u ∈ Bx, ∃ y ∈ E0x, c.Γ.Adj u y) ∧
        (∀ w ∈ E0x, c.L₁ - 700 * c.K < vertexDist c.Γ c.ℓ c.s₁ w ∧
          vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 210 * c.K ∧ vertexDist c.Γ c.ℓ w x < 702 * c.K) ∧
        E1x.Nonempty ∧ (c.Γ.induce {w | w ∈ E1x}).Connected ∧
        Disjoint c.U₂ E1x ∧ Disjoint Bx E1x ∧
        (∃ u ∈ c.U₂, ∃ y ∈ E1x, c.Γ.Adj u y) ∧ (∃ u ∈ Bx, ∃ y ∈ E1x, c.Γ.Adj u y) ∧
        (∀ w ∈ E1x, w ∈ c.C₁ ∧ subDist c.Γ c.ℓ c.C₁ c.s₂ w < c.L₂ - 10 * c.K ∧
          vertexDist c.Γ c.ℓ w x < 102 * c.K) := by
    intro x hx ht1
    obtain ⟨Q₁, hQ₁_path, hQ₁_len, hQ₁_t1⟩ := ht1
    have hxB := c.A₂_bounds hx
    obtain ⟨v₁, hv₁, _, _, hQ₁_pre, hQ₁_post⟩ :=
      shortest_walk_first_ge c.Γ c.hℓ (by linarith [c.hr]) c.hedge Q₁ hQ₁_path hQ₁_len
        (t := c.L₁ - 210 * c.K) (by linarith [c.L₁_gt]) (by linarith [hxB.1])
    obtain ⟨Q₂, hQ₂_path, hQ₂_C₁, hQ₂_len⟩ :=
      exists_shortest_subWalk c.Γ c.hℓ (c.subReach_C₁ c.s₂_mem_C₁ (c.A₂_sub_C₁ hx))
    obtain ⟨v₂, hv₂, _, _, hQ₂_pre, hQ₂_post⟩ :=
      shortest_subWalk_first_ge c.Γ c.hℓ (by linarith [c.hr]) c.hedge Q₂ hQ₂_path hQ₂_C₁ hQ₂_len
        (t := c.L₂ - 10 * c.K) (by linarith [c.L₂_gt]) (by linarith [hxB.2.2.1])
    let Q₁top : Finset (Fin c.n) := (Q₁.dropUntil v₁ hv₁).support.toFinset
    let Q₂top : Finset (Fin c.n) := (Q₂.dropUntil v₂ hv₂).support.toFinset
    let Bx : Finset (Fin c.n) := Q₁top ∪ Q₂top
    have hBx_conn : (c.Γ.induce {w | w ∈ Bx}).Connected :=
      connected_union_of_inter (walk_support_connected (Q₁.dropUntil v₁ hv₁))
        (walk_support_connected (Q₂.dropUntil v₂ hv₂))
        (Or.inl ⟨x, List.mem_toFinset.mpr (by simp), List.mem_toFinset.mpr (by simp)⟩)
    have hBx_props : ∀ w ∈ Bx, c.L₁ - 210 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
        vertexDist c.Γ c.ℓ w x < 212 * c.K ∧ ∀ v ∈ c.U₂, 10 * c.K ≤ vertexDist c.Γ c.ℓ w v := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · have hw_drop := List.mem_toFinset.mp hw1
        have hw_Q₁ := SimpleGraph.Walk.support_dropUntil_subset Q₁ hv₁ hw_drop
        have hlo := hQ₁_post w hw_drop
        have hsp := shortest_walk_split c.Γ c.hℓ Q₁ hQ₁_len hw_Q₁
        refine ⟨hlo, by linarith [hxB.2.1, hsp.2.2], fun v hv => ?_⟩
        have h20 := hQ₁_t1 w hw_Q₁ (by linarith) v hv
        linarith
      · have hw_drop := List.mem_toFinset.mp hw2
        have hw_Q₂ := SimpleGraph.Walk.support_dropUntil_subset Q₂ hv₂ hw_drop
        have hwC := hQ₂_C₁ w hw_Q₂
        have hsp := shortest_subWalk_split c.Γ c.hℓ Q₂ hQ₂_C₁ hQ₂_len hw_Q₂
        have hwx_sub : subDist c.Γ c.ℓ c.C₁ w x < 12 * c.K := by
          linarith [hxB.2.2.2, hQ₂_post w hw_drop, hsp.2.2]
        have hwx : vertexDist c.Γ c.ℓ w x < 12 * c.K :=
          (vertexDist_le_subDist c.Γ c.hℓ
            (subReach_of_subsetComp c.Γ c.s₂_mem_buf hwC (c.A₂_sub_C₁ hx))).trans_lt hwx_sub
        refine ⟨by linarith [(c.C₁_depth_bounds hwC).1], by linarith, fun v hv => ?_⟩
        have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn x w) (c.hconn w v)
        rw [vertexDist_symm c.Γ c.ℓ x w] at htri
        have hxU₂ := c.dist_A₂_U₂ hx hv
        linarith
    -- Trim `E0x` from `Q₁.takeUntil v₁ hv₁` between `U₁` and `Bx`
    have hsep0 : ∀ u ∈ c.U₁, ∀ w ∈ Bx, c.K < vertexDist c.Γ c.ℓ u w := fun u hu w hw => by
      linarith [c.mem_U₁.mp hu, (hBx_props w hw).1, c.dist_ge_depth_diff u w]
    have hv₁_Bx : v₁ ∈ Bx := Finset.mem_union_left Q₂top (List.mem_toFinset.mpr (by simp))
    obtain ⟨E0x, hE0_ne, hE0_conn, hE0_sub, hE0_d0, hE0_dB, hE0_a0, hE0_aB⟩ :=
      walk_trim_between (c.no_edge_of_sep hsep0).1 (c.no_edge_of_sep hsep0).2
        (Q₁.takeUntil v₁ hv₁) c.s₁_mem_U₁ hv₁_Bx
    -- Trim `E1x` from `Q₂.takeUntil v₂ hv₂` between `U₂` and `Bx`
    have hsep1 : ∀ u ∈ c.U₂, ∀ w ∈ Bx, c.K < vertexDist c.Γ c.ℓ u w := fun u hu w hw => by
      rw [vertexDist_symm c.Γ c.ℓ u w]
      linarith [(hBx_props w hw).2.2 u hu]
    have hv₂_Bx : v₂ ∈ Bx := Finset.mem_union_right Q₁top (List.mem_toFinset.mpr (by simp))
    obtain ⟨E1x, hE1_ne, hE1_conn, hE1_sub, hE1_d1, hE1_dB, hE1_a1, hE1_aB⟩ :=
      walk_trim_between (c.no_edge_of_sep hsep1).1 (c.no_edge_of_sep hsep1).2
        (Q₂.takeUntil v₂ hv₂) c.s₂_mem_U₂ hv₂_Bx
    refine ⟨Bx, E0x, E1x, Finset.mem_union_left Q₂top (List.mem_toFinset.mpr (by simp)),
      hBx_conn, hBx_props, hE0_ne, hE0_conn, hE0_d0, hE0_dB, hE0_a0, hE0_aB, ?_,
      hE1_ne, hE1_conn, hE1_d1, hE1_dB, hE1_a1, hE1_aB, ?_⟩
    · intro w hw
      have hw_take := List.mem_toFinset.mp (hE0_sub hw)
      have hw_Q₁ := SimpleGraph.Walk.support_takeUntil_subset Q₁ hv₁ hw_take
      have hnot0 : w ∉ c.U₁ := Finset.disjoint_right.mp hE0_d0 hw
      have hnotB : w ∉ Bx := Finset.disjoint_right.mp hE0_dB hw
      have hlo : c.L₁ - 700 * c.K < vertexDist c.Γ c.ℓ c.s₁ w := by
        rw [c.mem_U₁, not_le] at hnot0; exact hnot0
      have hhi := hQ₁_pre w hw_take (fun h => hnotB (h ▸ hv₁_Bx))
      have hsp := shortest_walk_split c.Γ c.hℓ Q₁ hQ₁_len hw_Q₁
      exact ⟨hlo, hhi, by linarith [hxB.2.1, hsp.2.2]⟩
    · intro w hw
      have hw_take := List.mem_toFinset.mp (hE1_sub hw)
      have hw_Q₂ := SimpleGraph.Walk.support_takeUntil_subset Q₂ hv₂ hw_take
      have hwC := hQ₂_C₁ w hw_Q₂
      have hnot1 : w ∉ c.U₂ := Finset.disjoint_right.mp hE1_d1 hw
      have hnotB : w ∉ Bx := Finset.disjoint_right.mp hE1_dB hw
      have hlo : c.L₂ - 100 * c.K < subDist c.Γ c.ℓ c.C₁ c.s₂ w := by
        rw [c.mem_U₂, not_and_or, not_le] at hnot1
        exact hnot1.resolve_left (not_not.mpr hwC)
      have hhi := hQ₂_pre w hw_take (fun h => hnotB (h ▸ hv₂_Bx))
      have hsp := shortest_subWalk_split c.Γ c.hℓ Q₂ hQ₂_C₁ hQ₂_len hw_Q₂
      have hwx : vertexDist c.Γ c.ℓ w x < 102 * c.K :=
        (vertexDist_le_subDist c.Γ c.hℓ (c.subReach_C₁ hwC (c.A₂_sub_C₁ hx))).trans_lt
          (by linarith [hxB.2.2.2, hsp.2.2])
      exact ⟨hwC, hhi, hwx⟩
  -- Build branches around `a₀` (`B2, E02, E12`) and `b₀` (`B3, E03, E13`).
  obtain ⟨B2, E02, E12, ha₀_B2, hB2_conn, hB2_p, hE02_ne, hE02_conn, hE02_d0, hE02_d2, hE02_a0,
    hE02_a2, hE02_p, hE12_ne, hE12_conn, hE12_d1, hE12_d2, hE12_a1, hE12_a2, hE12_p⟩ :=
    mkType1Branch (hH_sub ha₀H) ha₀_t1
  obtain ⟨B3, E03, E13, hb₀_B3, hB3_conn, hB3_p, hE03_ne, hE03_conn, hE03_d0, hE03_d3, hE03_a0,
    hE03_a3, hE03_p, hE13_ne, hE13_conn, hE13_d1, hE13_d3, hE13_a1, hE13_a3, hE13_p⟩ :=
    mkType1Branch (hH_sub hb₀H) hb₀_t1
  -- Build `E01` via `p_end`: `Q₁(p_end) ++ Q₂(p_end).reverse` trimmed between `U₁` and `U₂`.
  obtain ⟨Q₁e, _, hQ₁e_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn c.s₁ c.p_end)
  obtain ⟨Q₂e, _, hQ₂e_C₁, hQ₂e_len⟩ := exists_shortest_subWalk c.Γ c.hℓ
    (c.subReach_C₁ c.s₂_mem_C₁ (c.A₂_sub_C₁ c.hp_end))
  have hBB01 : ∀ u ∈ c.U₁, ∀ v ∈ c.U₂, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    linarith [c.dist_U₁_U₂ hu hv]
  obtain ⟨E01, hE01_ne, hE01_conn, hE01_sub, hE01_d0, hE01_d1, hE01_a0, hE01_a1⟩ :=
    walk_trim_between (c.no_edge_of_sep hBB01).1 (c.no_edge_of_sep hBB01).2
      (Q₁e.append Q₂e.reverse) c.s₁_mem_U₁ c.s₂_mem_U₂
  have hE01_near_end : ∀ w ∈ E01, vertexDist c.Γ c.ℓ w c.p_end < c.R := by
    intro w hw
    have hw_app := List.mem_toFinset.mp (hE01_sub hw)
    rw [SimpleGraph.Walk.support_append] at hw_app
    have heB := c.A₂_bounds c.hp_end
    rcases List.mem_append.mp hw_app with hw1 | hw2
    · have hnot0 : w ∉ c.U₁ := Finset.disjoint_right.mp hE01_d0 hw
      rw [c.mem_U₁, not_le] at hnot0
      have hsp := shortest_walk_split c.Γ c.hℓ Q₁e hQ₁e_len hw1
      linarith [heB.2.1, hsp.2.2]
    · have hw2' : w ∈ Q₂e.support := by
        simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail hw2
      have hwC := hQ₂e_C₁ w hw2'
      have hnot1 : w ∉ c.U₂ := Finset.disjoint_right.mp hE01_d1 hw
      rw [c.mem_U₂, not_and_or, not_le] at hnot1
      have hlo := hnot1.resolve_left (not_not.mpr hwC)
      have hsp := shortest_subWalk_split c.Γ c.hℓ Q₂e hQ₂e_C₁ hQ₂e_len hw2'
      have hle := vertexDist_le_subDist c.Γ c.hℓ (c.subReach_C₁ hwC (c.A₂_sub_C₁ c.hp_end))
      linarith [heB.2.2.2, hsp.2.2]
  -- Helper: `a₀` and `b₀` are `≥ 200 * R` apart, so anything in `B(a₀, R)` and `B(b₀, R)` are `> K` apart!
  have hab_dist : 200 * c.R ≤ vertexDist c.Γ c.ℓ a₀ b₀ := by
    have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a₀) (c.hconn a₀ b₀)
    linarith
  have hsep_ab : ∀ {u v : Fin c.n},
      vertexDist c.Γ c.ℓ u a₀ < c.R → vertexDist c.Γ c.ℓ v b₀ < c.R →
      c.K < vertexDist c.Γ c.ℓ u v := by
    intro u v hu hv
    have h1 := vertexDist_triangle c.Γ c.hℓ (c.hconn a₀ u) (c.hconn u b₀)
    have h2 := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v b₀)
    rw [vertexDist_symm c.Γ c.ℓ a₀ u] at h1
    linarith
  have hBB23 : ∀ u ∈ B2, ∀ v ∈ B3, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv =>
    hsep_ab (by linarith [(hB2_p u hu).2.1]) (by linarith [(hB3_p v hv).2.1])
  -- Build `E23` inside `H ⊆ A₂` between `B2` (`a₀ ∈ B2`) and `B3` (`b₀ ∈ B3`).
  obtain ⟨pH, hpH_sub⟩ := exists_walk_in_connected hH_conn ha₀H hb₀H
  obtain ⟨E23, hE23_ne, hE23_conn, hE23_sub, hE23_d2, hE23_d3, hE23_a2, hE23_a3⟩ :=
    walk_trim_between (c.no_edge_of_sep hBB23).1 (c.no_edge_of_sep hBB23).2 pH ha₀_B2 hb₀_B3
  have hE23_in_H : ∀ w ∈ E23, w ∈ H := fun w hw => hpH_sub w (List.mem_toFinset.mp (hE23_sub hw))
  -- Helper: anything with `f w ≤ 1001 * R` is far from `E01`!
  have hsep_E01 : ∀ {w u : Fin c.n},
      vertexDist c.Γ c.ℓ c.p_start w ≤ 1001 * c.R → u ∈ E01 →
      c.K < vertexDist c.Γ c.ℓ w u := by
    intro w u hw hu
    have hue := hE01_near_end u hu
    have h1 := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start w) (c.hconn w c.p_end)
    have h2 := vertexDist_triangle c.Γ c.hℓ (c.hconn w u) (c.hconn u c.p_end)
    linarith [c.far_in_R]
  have hf_near_a : ∀ {w : Fin c.n}, vertexDist c.Γ c.ℓ w a₀ < c.R →
      vertexDist c.Γ c.ℓ c.p_start w ≤ 1001 * c.R := fun {w} hw => by
    have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a₀) (c.hconn a₀ w)
    rw [vertexDist_symm c.Γ c.ℓ a₀ w] at htri
    linarith
  have hf_near_b : ∀ {w : Fin c.n}, vertexDist c.Γ c.ℓ w b₀ < c.R →
      vertexDist c.Γ c.ℓ c.p_start w ≤ 1001 * c.R := fun {w} hw => by
    have hb_hi := hH_f b₀ hb₀H
    have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start b₀) (c.hconn b₀ w)
    rw [vertexDist_symm c.Γ c.ℓ b₀ w] at htri
    linarith
  -- Assemble all 33 pairs via `mkKFatK4Minor`!
  refine mkKFatK4Minor c.hℓ c.hconn hK.le c.U₁ c.U₂ B2 B3 E01 E02 E03 E12 E13 E23
    ⟨⟨c.s₁, c.s₁_mem_U₁⟩, c.U₁_connected⟩ ⟨⟨c.s₂, c.s₂_mem_U₂⟩, c.U₂_connected⟩
    ⟨⟨a₀, ha₀_B2⟩, hB2_conn⟩ ⟨⟨b₀, hb₀_B3⟩, hB3_conn⟩
    ⟨hE01_ne, hE01_conn⟩ ⟨hE02_ne, hE02_conn⟩ ⟨hE03_ne, hE03_conn⟩
    ⟨hE12_ne, hE12_conn⟩ ⟨hE13_ne, hE13_conn⟩ ⟨hE23_ne, hE23_conn⟩
    ⟨hE01_d0, hE01_d1⟩ ⟨hE02_d0, hE02_d2⟩ ⟨hE03_d0, hE03_d3⟩
    ⟨hE12_d1, hE12_d2⟩ ⟨hE13_d1, hE13_d3⟩ ⟨hE23_d2, hE23_d3⟩
    ⟨hE01_a0, hE01_a1⟩ ⟨hE02_a0, hE02_a2⟩ ⟨hE03_a0, hE03_a3⟩
    ⟨hE12_a1, hE12_a2⟩ ⟨hE13_a1, hE13_a3⟩ ⟨hE23_a2, hE23_a3⟩
    hBB01
    (fun u hu v hv => by linarith [c.mem_U₁.mp hu, (hB2_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [c.mem_U₁.mp hu, (hB3_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by rw [vertexDist_symm c.Γ c.ℓ u v]; linarith [(hB2_p v hv).2.2 u hu])
    (fun u hu v hv => by rw [vertexDist_symm c.Γ c.ℓ u v]; linarith [(hB3_p v hv).2.2 u hu])
    hBB23
    -- 12 BE separations
    (fun u hu v hv => hsep_E01 (hf_near_a (by linarith [(hB2_p u hu).2.1])) hv)
    (fun u hu v hv => hsep_E01 (hf_near_b (by linarith [(hB3_p u hu).2.1])) hv)
    (fun u hu v hv => by
      have h1 := (c.C₁_depth_bounds (c.mem_U₂.mp hu).1).1
      have h2 := (hE02_p v hv).2.1
      linarith [c.dist_ge_depth_diff' u v])
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_ab (by linarith [(hE02_p v hv).2.2]) (by linarith [(hB3_p u hu).2.1]))
    (fun u hu v hv => by
      have h1 := (c.C₁_depth_bounds (c.mem_U₂.mp hu).1).1
      have h2 := (hE03_p v hv).2.1
      linarith [c.dist_ge_depth_diff' u v])
    (fun u hu v hv => hsep_ab (by linarith [(hB2_p u hu).2.1]) (by linarith [(hE03_p v hv).2.2]))
    (fun u hu v hv => by
      linarith [c.mem_U₁.mp hu, (c.C₁_depth_bounds (hE12_p v hv).1).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_ab (by linarith [(hE12_p v hv).2.2]) (by linarith [(hB3_p u hu).2.1]))
    (fun u hu v hv => by
      linarith [c.mem_U₁.mp hu, (c.C₁_depth_bounds (hE13_p v hv).1).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => hsep_ab (by linarith [(hB2_p u hu).2.1]) (by linarith [(hE13_p v hv).2.2]))
    (fun u hu v hv => by
      linarith [c.mem_U₁.mp hu, (c.A₂_bounds (hH_sub (hE23_in_H v hv))).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      linarith [c.dist_A₂_U₂ (hH_sub (hE23_in_H v hv)) hu])
    -- 15 EE separations
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_E01 (hf_near_a (by linarith [(hE02_p v hv).2.2])) hu)
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_E01 (hf_near_b (by linarith [(hE03_p v hv).2.2])) hu)
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_E01 (hf_near_a (by linarith [(hE12_p v hv).2.2])) hu)
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_E01 (hf_near_b (by linarith [(hE13_p v hv).2.2])) hu)
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_E01 (by linarith [hH_f v (hE23_in_H v hv), c.R_pos]) hu)
    (fun u hu v hv => hsep_ab (by linarith [(hE02_p u hu).2.2]) (by linarith [(hE03_p v hv).2.2]))
    (fun u hu v hv => by
      linarith [(hE02_p u hu).2.1, (c.C₁_depth_bounds (hE12_p v hv).1).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => hsep_ab (by linarith [(hE02_p u hu).2.2]) (by linarith [(hE13_p v hv).2.2]))
    (fun u hu v hv => by
      linarith [(hE02_p u hu).2.1, (c.A₂_bounds (hH_sub (hE23_in_H v hv))).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      exact hsep_ab (by linarith [(hE12_p v hv).2.2]) (by linarith [(hE03_p u hu).2.2]))
    (fun u hu v hv => by
      linarith [(hE03_p u hu).2.1, (c.C₁_depth_bounds (hE13_p v hv).1).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      linarith [(hE03_p u hu).2.1, (c.A₂_bounds (hH_sub (hE23_in_H v hv))).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => hsep_ab (by linarith [(hE12_p u hu).2.2]) (by linarith [(hE13_p v hv).2.2]))
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      have hgt := c.dist_A₂_to_C₁_gt (hH_sub (hE23_in_H v hv)) (hE12_p u hu).1
        (by linarith) (hE12_p u hu).2.1
      linarith)
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      have hgt := c.dist_A₂_to_C₁_gt (hH_sub (hE23_in_H v hv)) (hE13_p u hu).1
        (by linarith) (hE13_p u hu).2.1
      linarith)

/-! ### 4.3 Case 2: All-Type-2 Band `H'` (`k4_case2_hasKFatMinor`, Subcases 2A and 2B) -/

/-- Helper: a walk starting in `subsetComp Γ S x₀` whose vertices all stay in `S` ends in
`subsetComp Γ S x₀`. -/
theorem walk_mem_subsetComp {n : ℕ} (Γ : SimpleGraph (Fin n)) {S : Finset (Fin n)} {x₀ : Fin n} :
    ∀ {a b : Fin n} (q : Γ.Walk a b),
      a ∈ subsetComp Γ S x₀ → (∀ w ∈ q.support, w ∈ S) → b ∈ subsetComp Γ S x₀
  | _, _, .nil, ha, _ => ha
  | _, _, .cons h12 q₁, ha1, hsub =>
    walk_mem_subsetComp Γ q₁ (subsetComp_closed_adj Γ ha1 (hsub _ (by simp)) h12)
      (fun w hw => hsub w (by simp [hw]))

/-- Standalone Subcase 2A assembly for `k4_case2_hasKFatMinor`. -/
private theorem k4_case2A_assemble (c : K4Ctx) (F₀ : ℝ)
    (B1b K₂ Pxm B3b Htop_u₀ Htop_xm Htop_v₀ E₁₂ E13 E₂₃ : Finset (Fin c.n))
    (u₀ xm v₀ : Fin c.n)
    (hu₀_B1b : u₀ ∈ B1b) (hB1b_conn : (c.Γ.induce {w | w ∈ B1b}).Connected)
    (hxm_K₂ : xm ∈ K₂) (hK₂_conn : (c.Γ.induce {w | w ∈ K₂}).Connected)
    (hxm_Px : xm ∈ Pxm) (hPx_conn : (c.Γ.induce {w | w ∈ Pxm}).Connected)
    (hv₀_B3b : v₀ ∈ B3b) (hB3b_conn : (c.Γ.induce {w | w ∈ B3b}).Connected)
    (hHu_ne : Htop_u₀.Nonempty) (hHu_conn : (c.Γ.induce {w | w ∈ Htop_u₀}).Connected)
    (hHx_ne : Htop_xm.Nonempty) (hHx_conn : (c.Γ.induce {w | w ∈ Htop_xm}).Connected)
    (hHv_ne : Htop_v₀.Nonempty) (hHv_conn : (c.Γ.induce {w | w ∈ Htop_v₀}).Connected)
    (hE12_ne : E₁₂.Nonempty) (hE12_conn : (c.Γ.induce {w | w ∈ E₁₂}).Connected)
    (hE13_ne : E13.Nonempty) (hE13_conn : (c.Γ.induce {w | w ∈ E13}).Connected)
    (hE23_ne : E₂₃.Nonempty) (hE23_conn : (c.Γ.induce {w | w ∈ E₂₃}).Connected)
    (hHu_d1 : Disjoint c.U₁ Htop_u₀) (hHx_d1 : Disjoint c.U₁ Htop_xm) (hHv_d1 : Disjoint c.U₁ Htop_v₀)
    (hE12_d1 : Disjoint B1b E₁₂) (hE12_d2 : Disjoint K₂ E₁₂)
    (hE13_d1 : Disjoint B1b E13) (hE13_d3 : Disjoint B3b E13)
    (hE23_d2 : Disjoint K₂ E₂₃) (hE23_d3 : Disjoint B3b E₂₃)
    (hHu_a1 : ∃ u ∈ c.U₁, ∃ a ∈ Htop_u₀, c.Γ.Adj u a)
    (hHu_aB1 : ∃ p ∈ B1b, ∃ b ∈ Htop_u₀, c.Γ.Adj p b)
    (hHx_a1 : ∃ u ∈ c.U₁, ∃ a ∈ Htop_xm, c.Γ.Adj u a)
    (hHx_aPx : ∃ p ∈ Pxm, ∃ b ∈ Htop_xm, c.Γ.Adj p b)
    (hHv_a1 : ∃ u ∈ c.U₁, ∃ a ∈ Htop_v₀, c.Γ.Adj u a)
    (hHv_aB3 : ∃ p ∈ B3b, ∃ b ∈ Htop_v₀, c.Γ.Adj p b)
    (hE12_a1 : ∃ a ∈ B1b, ∃ x ∈ E₁₂, c.Γ.Adj a x)
    (hE12_a2 : ∃ b ∈ K₂, ∃ y ∈ E₁₂, c.Γ.Adj b y)
    (hE13_a1 : ∃ a ∈ B1b, ∃ x ∈ E13, c.Γ.Adj a x)
    (hE13_a3 : ∃ b ∈ B3b, ∃ y ∈ E13, c.Γ.Adj b y)
    (hE23_a2 : ∃ a ∈ K₂, ∃ x ∈ E₂₃, c.Γ.Adj a x)
    (hE23_a3 : ∃ b ∈ B3b, ∃ y ∈ E₂₃, c.Γ.Adj b y)
    (hB1b_p : ∀ w ∈ B1b, vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R ∧
      c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w)
    (hB3b_p : ∀ w ∈ B3b, 160 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w)
    (hK₂_A₂ : K₂ ⊆ c.A₂)
    (hsep_B1_K2 : ∀ u ∈ B1b, ∀ v ∈ K₂, c.K < vertexDist c.Γ c.ℓ u v)
    (hsep_K2_B3 : ∀ u ∈ K₂, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v)
    (hPx_p : ∀ w ∈ Pxm, c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      98 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 102 * c.R)
    (hHu_p : ∀ w ∈ Htop_u₀, vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 2 * c.R)
    (hHx_p : ∀ w ∈ Htop_xm, vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K ∧
      98 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 102 * c.R)
    (hHv_p : ∀ w ∈ Htop_v₀, vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K ∧
      198 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀)
    (hE12_p : ∀ w ∈ E₁₂, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R + 4 * c.K ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hE23_p : ∀ w ∈ E₂₃, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      160 * c.R - 4 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hE13_p : ∀ w ∈ E13, (∃ u ∈ c.U₂, vertexDist c.Γ c.ℓ w u ≤ 12 * c.K) ∧
      c.L₁ - 212 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      (∀ a ∈ c.A₂, 88 * c.K ≤ vertexDist c.Γ c.ℓ w a) ∧
      (∀ p ∈ Pxm, c.K < vertexDist c.Γ c.ℓ w p)) :
    HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
  classical
  have hR := c.R_eq_K
  have hK := c.K_pos
  have hdist_ge_g : ∀ a b : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start b - F₀) - (vertexDist c.Γ c.ℓ c.p_start a - F₀) ≤
      vertexDist c.Γ c.ℓ a b := fun a b => by
    have := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a) (c.hconn a b); linarith
  have hdist_ge_g' : ∀ a b : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start a - F₀) - (vertexDist c.Γ c.ℓ c.p_start b - F₀) ≤
      vertexDist c.Γ c.ℓ a b := fun a b => by
    rw [vertexDist_symm c.Γ c.ℓ a b]; exact hdist_ge_g b a
  let B2_2A : Finset (Fin c.n) := K₂ ∪ Pxm
  have hB2_2A_conn : (c.Γ.induce {w | w ∈ B2_2A}).Connected :=
    connected_union_of_inter hK₂_conn hPx_conn (Or.inl ⟨xm, hxm_K₂, hxm_Px⟩)
  have hHu_dB1 : Disjoint B1b Htop_u₀ := Finset.disjoint_left.mpr fun w hwB hwH => by
    linarith [(hB1b_p w hwB).2, (hHu_p w hwH).1]
  have hHx_dB2 : Disjoint B2_2A Htop_xm := Finset.disjoint_left.mpr fun w hwB hwH => by
    rcases Finset.mem_union.mp hwB with hwK | hwP
    · linarith [(c.A₂_bounds (hK₂_A₂ hwK)).1, (hHx_p w hwH).1]
    · linarith [(hPx_p w hwP).1, (hHx_p w hwH).1]
  have hHv_dB3 : Disjoint B3b Htop_v₀ := Finset.disjoint_left.mpr fun w hwB hwH => by
    linarith [(hB3b_p w hwB).2, (hHv_p w hwH).1]
  have hE12_dB2 : Disjoint B2_2A E₁₂ := Finset.disjoint_left.mpr fun w hwB hwE => by
    rcases Finset.mem_union.mp hwB with hwK | hwP
    · exact Finset.disjoint_left.mp hE12_d2 hwK hwE
    · linarith [(hPx_p w hwP).2.1, (hE12_p w hwE).2.1]
  have hE23_dB2 : Disjoint B2_2A E₂₃ := Finset.disjoint_left.mpr fun w hwB hwE => by
    rcases Finset.mem_union.mp hwB with hwK | hwP
    · exact Finset.disjoint_left.mp hE23_d2 hwK hwE
    · linarith [(hPx_p w hwP).2.2, (hE23_p w hwE).2.1]
  refine mkKFatK4Minor c.hℓ c.hconn hK.le c.U₁ B1b B2_2A B3b
    Htop_u₀ Htop_xm Htop_v₀ E₁₂ E13 E₂₃
    ⟨⟨c.s₁, c.s₁_mem_U₁⟩, c.U₁_connected⟩ ⟨⟨u₀, hu₀_B1b⟩, hB1b_conn⟩
    ⟨⟨xm, Finset.mem_union_left Pxm hxm_K₂⟩, hB2_2A_conn⟩ ⟨⟨v₀, hv₀_B3b⟩, hB3b_conn⟩
    ⟨hHu_ne, hHu_conn⟩ ⟨hHx_ne, hHx_conn⟩ ⟨hHv_ne, hHv_conn⟩
    ⟨hE12_ne, hE12_conn⟩ ⟨hE13_ne, hE13_conn⟩ ⟨hE23_ne, hE23_conn⟩
    ⟨hHu_d1, hHu_dB1⟩ ⟨hHx_d1, hHx_dB2⟩ ⟨hHv_d1, hHv_dB3⟩
    ⟨hE12_d1, hE12_dB2⟩ ⟨hE13_d1, hE13_d3⟩ ⟨hE23_dB2, hE23_d3⟩
    ⟨hHu_a1, hHu_aB1⟩
    ⟨hHx_a1, let ⟨p, hp, b, hb, hadj⟩ := hHx_aPx; ⟨p, Finset.mem_union_right K₂ hp, b, hb, hadj⟩⟩
    ⟨hHv_a1, hHv_aB3⟩
    ⟨hE12_a1, let ⟨u, hu, y, hy, hadj⟩ := hE12_a2; ⟨u, Finset.mem_union_left Pxm hu, y, hy, hadj⟩⟩
    ⟨hE13_a1, hE13_a3⟩
    ⟨let ⟨u, hu, y, hy, hadj⟩ := hE23_a2; ⟨u, Finset.mem_union_left Pxm hu, y, hy, hadj⟩, hE23_a3⟩
    -- 6 BB
    (fun u hu v hv => by linarith [c.mem_U₁.mp hu, (hB1b_p v hv).2, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      rcases Finset.mem_union.mp hv with hvK | hvP
      · linarith [c.mem_U₁.mp hu, (c.A₂_bounds (hK₂_A₂ hvK)).1, c.dist_ge_depth_diff u v]
      · linarith [c.mem_U₁.mp hu, (hPx_p v hvP).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [c.mem_U₁.mp hu, (hB3b_p v hv).2, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      rcases Finset.mem_union.mp hv with hvK | hvP
      · exact hsep_B1_K2 u hu v hvK
      · linarith [(hB1b_p u hu).1, (hPx_p v hvP).2.1, hdist_ge_g u v])
    (fun u hu v hv => by linarith [(hB1b_p u hu).1, (hB3b_p v hv).1, hdist_ge_g u v])
    (fun u hu v hv => by
      rcases Finset.mem_union.mp hu with huK | huP
      · exact hsep_K2_B3 u huK v hv
      · linarith [(hPx_p u huP).2.2, (hB3b_p v hv).1, hdist_ge_g u v])
    -- 12 BE
    (fun u hu v hv => by
      rcases Finset.mem_union.mp hu with huK | huP
      · linarith [(c.A₂_bounds (hK₂_A₂ huK)).1, (hHu_p v hv).1, c.dist_ge_depth_diff' u v]
      · linarith [(hPx_p u huP).2.1, (hHu_p v hv).2, hdist_ge_g' u v])
    (fun u hu v hv => by linarith [(hB3b_p u hu).1, (hHu_p v hv).2, hdist_ge_g' u v])
    (fun u hu v hv => by linarith [(hB1b_p u hu).1, (hHx_p v hv).2.1, hdist_ge_g u v])
    (fun u hu v hv => by linarith [(hB3b_p u hu).1, (hHx_p v hv).2.2, hdist_ge_g' u v])
    (fun u hu v hv => by linarith [(hB1b_p u hu).1, (hHv_p v hv).2, hdist_ge_g u v])
    (fun u hu v hv => by
      rcases Finset.mem_union.mp hu with huK | huP
      · linarith [(c.A₂_bounds (hK₂_A₂ huK)).1, (hHv_p v hv).1, c.dist_ge_depth_diff' u v]
      · linarith [(hPx_p u huP).2.2, (hHv_p v hv).2, hdist_ge_g u v])
    (fun u hu v hv => by linarith [c.mem_U₁.mp hu, (hE12_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hB3b_p u hu).1, (hE12_p v hv).2.1, hdist_ge_g' u v])
    (fun u hu v hv => by linarith [c.mem_U₁.mp hu, (hE13_p v hv).2.1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      rcases Finset.mem_union.mp hu with huK | huP
      · rw [vertexDist_symm c.Γ c.ℓ u v]
        linarith [(hE13_p v hv).2.2.1 u (hK₂_A₂ huK)]
      · rw [vertexDist_symm c.Γ c.ℓ u v]
        exact (hE13_p v hv).2.2.2 u huP)
    (fun u hu v hv => by linarith [c.mem_U₁.mp hu, (hE23_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hB1b_p u hu).1, (hE23_p v hv).2.1, hdist_ge_g u v])
    -- 15 EE
    (fun u hu v hv => by linarith [(hHu_p u hu).2, (hHx_p v hv).2.1, hdist_ge_g u v])
    (fun u hu v hv => by linarith [(hHu_p u hu).2, (hHv_p v hv).2, hdist_ge_g u v])
    (fun u hu v hv => by linarith [(hHu_p u hu).1, (hE12_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHu_p u hu).1, (hE13_p v hv).2.1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHu_p u hu).1, (hE23_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHx_p u hu).2.2, (hHv_p v hv).2, hdist_ge_g u v])
    (fun u hu v hv => by linarith [(hHx_p u hu).1, (hE12_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHx_p u hu).1, (hE13_p v hv).2.1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHx_p u hu).1, (hE23_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHv_p u hu).1, (hE12_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHv_p u hu).1, (hE13_p v hv).2.1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by linarith [(hHv_p u hu).1, (hE23_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      obtain ⟨u₂, hu₂, hvu₂⟩ := (hE13_p v hv).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v u₂)
      linarith [(hE12_p u hu).2.2 u₂ hu₂])
    (fun u hu v hv => by linarith [(hE12_p u hu).2.1, (hE23_p v hv).2.1, hdist_ge_g u v])
    (fun u hu v hv => by
      obtain ⟨u₂, hu₂, huu₂⟩ := (hE13_p u hu).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn v u) (c.hconn u u₂)
      rw [vertexDist_symm c.Γ c.ℓ v u] at htri
      linarith [(hE23_p v hv).2.2 u₂ hu₂])

/-- Standalone Subcase 2B assembly (when no `≤ 10 * K` shortcut crosses `[a, b]`). -/
private theorem k4_case2B_assemble (c : K4Ctx) (F₀ : ℝ)
    {y_s y_e : Fin c.n} (P₁₃ : c.Γ.Walk y_s y_e) (hP13_U₂ : ∀ w ∈ P₁₃.support, w ∈ c.U₂)
    (a b : ℕ)
    (B1b K₂ B3b B3_2B Pxm E₁₂ E02 E03 E₂₃ E13 E23 : Finset (Fin c.n))
    (u₀ xm v₀ ystar : Fin c.n)
    (hu₀_B1b : u₀ ∈ B1b) (hB1b_conn : (c.Γ.induce {w | w ∈ B1b}).Connected)
    (hxm_K₂ : xm ∈ K₂) (hK₂_conn : (c.Γ.induce {w | w ∈ K₂}).Connected)
    (hv₀_B3b : v₀ ∈ B3b) (hB3b_conn : (c.Γ.induce {w | w ∈ B3b}).Connected)
    (hstar_B3 : ystar ∈ B3_2B) (hB3_conn : (c.Γ.induce {w | w ∈ B3_2B}).Connected)
    (hE12_ne : E₁₂.Nonempty) (hE12_conn : (c.Γ.induce {w | w ∈ E₁₂}).Connected)
    (hE02_ne : E02.Nonempty) (hE02_conn : (c.Γ.induce {w | w ∈ E02}).Connected)
    (hE03_ne : E03.Nonempty) (hE03_conn : (c.Γ.induce {w | w ∈ E03}).Connected)
    (hE23k_ne : E₂₃.Nonempty) (hE23k_conn : (c.Γ.induce {w | w ∈ E₂₃}).Connected)
    (hE13_ne : E13.Nonempty) (hE13_conn : (c.Γ.induce {w | w ∈ E13}).Connected)
    (hE23b_ne : E23.Nonempty) (hE23b_conn : (c.Γ.induce {w | w ∈ E23}).Connected)
    (hE12_d1 : Disjoint B1b E₁₂) (hE12_d2 : Disjoint K₂ E₁₂)
    (hE02_d0 : Disjoint B1b E02) (hE02_d2 : Disjoint B3b E02)
    (hE03_d0 : Disjoint B1b E03) (hE03_d3 : Disjoint B3_2B E03)
    (hE23k_d2 : Disjoint K₂ E₂₃) (hE23k_d3 : Disjoint B3b E₂₃)
    (hE13_d1 : Disjoint K₂ E13) (hE13_d3 : Disjoint B3_2B E13)
    (hE23b_d2 : Disjoint B3b E23) (hE23b_d3 : Disjoint B3_2B E23)
    (hE12_a1 : ∃ a ∈ B1b, ∃ x ∈ E₁₂, c.Γ.Adj a x) (hE12_a2 : ∃ b ∈ K₂, ∃ y ∈ E₁₂, c.Γ.Adj b y)
    (hE02_a0 : ∃ a ∈ B1b, ∃ x ∈ E02, c.Γ.Adj a x) (hE02_a2 : ∃ b ∈ B3b, ∃ y ∈ E02, c.Γ.Adj b y)
    (hE03_a0 : ∃ a ∈ B1b, ∃ x ∈ E03, c.Γ.Adj a x) (hE03_a3 : ∃ b ∈ B3_2B, ∃ y ∈ E03, c.Γ.Adj b y)
    (hE23k_a2 : ∃ a ∈ K₂, ∃ x ∈ E₂₃, c.Γ.Adj a x) (hE23k_a3 : ∃ b ∈ B3b, ∃ y ∈ E₂₃, c.Γ.Adj b y)
    (hE13_a1 : ∃ a ∈ K₂, ∃ x ∈ E13, c.Γ.Adj a x) (hE13_a3 : ∃ b ∈ B3_2B, ∃ y ∈ E13, c.Γ.Adj b y)
    (hE23b_a2 : ∃ a ∈ B3b, ∃ x ∈ E23, c.Γ.Adj a x) (hE23b_a3 : ∃ b ∈ B3_2B, ∃ y ∈ E23, c.Γ.Adj b y)
    (hB1b_p : ∀ w ∈ B1b, vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R)
    (hB3b_p : ∀ w ∈ B3b, 160 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀)
    (hK₂_A₂ : K₂ ⊆ c.A₂)
    (hB3_U₂ : ∀ w ∈ B3_2B, w ∈ c.U₂)
    (hBB01 : ∀ u ∈ B1b, ∀ v ∈ K₂, c.K < vertexDist c.Γ c.ℓ u v)
    (hBB02 : ∀ u ∈ B1b, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v)
    (hBB03 : ∀ u ∈ B1b, ∀ v ∈ B3_2B, c.K < vertexDist c.Γ c.ℓ u v)
    (hBB12 : ∀ u ∈ K₂, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v)
    (hBB13 : ∀ u ∈ K₂, ∀ v ∈ B3_2B, c.K < vertexDist c.Γ c.ℓ u v)
    (hBB23 : ∀ u ∈ B3b, ∀ v ∈ B3_2B, c.K < vertexDist c.Γ c.ℓ u v)
    (hE12_p : ∀ w ∈ E₁₂, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R + 4 * c.K ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hE23k_p : ∀ w ∈ E₂₃, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      160 * c.R - 4 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hE02_p : ∀ w ∈ E02, vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K ∧
      (w ∈ c.U₁ ∨ vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 2 * c.R ∨
        198 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀))
    (hE03_p : ∀ w ∈ E03,
      (∃ (z : ℕ) (hz : z ≤ P₁₃.length), z < a ∧ vertexDist c.Γ c.ℓ w (walkVertex P₁₃ z hz) ≤ 2 * c.K) ∧
      (∀ b₃ ∈ B3b, c.K < vertexDist c.Γ c.ℓ w b₃))
    (hE23b_p : ∀ w ∈ E23,
      (∃ (z' : ℕ) (hz' : z' ≤ P₁₃.length), b < z' ∧ vertexDist c.Γ c.ℓ w (walkVertex P₁₃ z' hz') ≤ 2 * c.K) ∧
      (∀ b₁ ∈ B1b, c.K < vertexDist c.Γ c.ℓ w b₁))
    (hE13_p : ∀ w ∈ E13, (∃ p ∈ Pxm, vertexDist c.Γ c.ℓ w p ≤ c.K) ∧
      c.L₁ - 301 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      97 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 103 * c.R)
    (hfar_left : ∀ (t : ℕ) (ht : t ≤ P₁₃.length), t < a →
      ∀ p ∈ Pxm, 4 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ t ht) p)
    (hfar_right : ∀ (t : ℕ) (ht : t ≤ P₁₃.length), b < t →
      ∀ p ∈ Pxm, 4 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ t ht) p)
    (hshort : ∀ (z z' : ℕ) (hz : z ≤ P₁₃.length) (hz' : z' ≤ P₁₃.length),
      z < a → b < z' → 10 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ z hz) (walkVertex P₁₃ z' hz')) :
    HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
  have hR := c.R_eq_K
  have hK := c.K_pos
  have hdist_ge_g : ∀ a b : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start b - F₀) - (vertexDist c.Γ c.ℓ c.p_start a - F₀) ≤
      vertexDist c.Γ c.ℓ a b := fun a b => by
    have := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a) (c.hconn a b); linarith
  have hdist_ge_g' : ∀ a b : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start a - F₀) - (vertexDist c.Γ c.ℓ c.p_start b - F₀) ≤
      vertexDist c.Γ c.ℓ a b := fun a b => by
    rw [vertexDist_symm c.Γ c.ℓ a b]; exact hdist_ge_g b a
  refine mkKFatK4Minor c.hℓ c.hconn hK.le B1b K₂ B3b B3_2B
    E₁₂ E02 E03 E₂₃ E13 E23
    ⟨⟨u₀, hu₀_B1b⟩, hB1b_conn⟩ ⟨⟨xm, hxm_K₂⟩, hK₂_conn⟩
    ⟨⟨v₀, hv₀_B3b⟩, hB3b_conn⟩ ⟨⟨ystar, hstar_B3⟩, hB3_conn⟩
    ⟨hE12_ne, hE12_conn⟩ ⟨hE02_ne, hE02_conn⟩ ⟨hE03_ne, hE03_conn⟩
    ⟨hE23k_ne, hE23k_conn⟩ ⟨hE13_ne, hE13_conn⟩ ⟨hE23b_ne, hE23b_conn⟩
    ⟨hE12_d1, hE12_d2⟩ ⟨hE02_d0, hE02_d2⟩ ⟨hE03_d0, hE03_d3⟩
    ⟨hE23k_d2, hE23k_d3⟩ ⟨hE13_d1, hE13_d3⟩ ⟨hE23b_d2, hE23b_d3⟩
    ⟨hE12_a1, hE12_a2⟩ ⟨hE02_a0, hE02_a2⟩ ⟨hE03_a0, hE03_a3⟩
    ⟨hE23k_a2, hE23k_a3⟩ ⟨hE13_a1, hE13_a3⟩ ⟨hE23b_a2, hE23b_a3⟩
    -- 6 BB
    hBB01 hBB02 hBB03 hBB12 hBB13 hBB23
    -- 12 BE
    (fun u hu v hv => by linarith [hB3b_p u hu, (hE12_p v hv).2.1, hdist_ge_g' u v])
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      linarith [(hE12_p v hv).2.2 u (hB3_U₂ u hu)])
    (fun u hu v hv => by
      linarith [(c.A₂_bounds (hK₂_A₂ hu)).1, (hE02_p v hv).1, c.dist_ge_depth_diff' u v])
    (fun u hu v hv => by
      linarith [(c.C₁_depth_bounds (c.mem_U₂.mp (hB3_U₂ u hu)).1).1, (hE02_p v hv).1, c.dist_ge_depth_diff' u v])
    (fun u hu v hv => by
      obtain ⟨z, hz, _, hvz⟩ := (hE03_p v hv).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v (walkVertex P₁₃ z hz))
      linarith [c.dist_A₂_U₂ (hK₂_A₂ hu) (hP13_U₂ _ (walkVertex_mem_support P₁₃ z hz))])
    (fun u hu v hv => by rw [vertexDist_symm c.Γ c.ℓ u v]; exact (hE03_p v hv).2 u hu)
    (fun u hu v hv => by linarith [hB1b_p u hu, (hE23k_p v hv).2.1, hdist_ge_g u v])
    (fun u hu v hv => by
      rw [vertexDist_symm c.Γ c.ℓ u v]
      linarith [(hE23k_p v hv).2.2 u (hB3_U₂ u hu)])
    (fun u hu v hv => by linarith [hB1b_p u hu, (hE13_p v hv).2.2.1, hdist_ge_g u v])
    (fun u hu v hv => by linarith [hB3b_p u hu, (hE13_p v hv).2.2.2, hdist_ge_g' u v])
    (fun u hu v hv => by rw [vertexDist_symm c.Γ c.ℓ u v]; exact (hE23b_p v hv).2 u hu)
    (fun u hu v hv => by
      obtain ⟨z', hz', _, hvz'⟩ := (hE23b_p v hv).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v (walkVertex P₁₃ z' hz'))
      linarith [c.dist_A₂_U₂ (hK₂_A₂ hu) (hP13_U₂ _ (walkVertex_mem_support P₁₃ z' hz'))])
    -- 15 EE
    (fun u hu v hv => by linarith [(hE12_p u hu).1, (hE02_p v hv).1, c.dist_ge_depth_diff' u v])
    (fun u hu v hv => by
      obtain ⟨z, hz, _, hvz⟩ := (hE03_p v hv).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v (walkVertex P₁₃ z hz))
      linarith [(hE12_p u hu).2.2 _ (hP13_U₂ _ (walkVertex_mem_support P₁₃ z hz))])
    (fun u hu v hv => by linarith [(hE12_p u hu).2.1, (hE23k_p v hv).2.1, hdist_ge_g u v])
    (fun u hu v hv => by linarith [(hE12_p u hu).2.1, (hE13_p v hv).2.2.1, hdist_ge_g u v])
    (fun u hu v hv => by
      obtain ⟨z', hz', _, hvz'⟩ := (hE23b_p v hv).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v (walkVertex P₁₃ z' hz'))
      linarith [(hE12_p u hu).2.2 _ (hP13_U₂ _ (walkVertex_mem_support P₁₃ z' hz'))])
    (fun u hu v hv => by
      obtain ⟨z, hz, _, hvz⟩ := (hE03_p v hv).1
      have h1 := (c.C₁_depth_bounds (c.mem_U₂.mp (hP13_U₂ _ (walkVertex_mem_support P₁₃ z hz))).1).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v (walkVertex P₁₃ z hz))
      linarith [(hE02_p u hu).1, c.dist_ge_depth_diff u (walkVertex P₁₃ z hz)])
    (fun u hu v hv => by linarith [(hE02_p u hu).1, (hE23k_p v hv).1, c.dist_ge_depth_diff u v])
    (fun u hu v hv => by
      rcases (hE02_p u hu).2 with huU₁ | hug1 | hug2
      · linarith [c.mem_U₁.mp huU₁, (hE13_p v hv).2.1, c.dist_ge_depth_diff u v]
      · linarith [(hE13_p v hv).2.2.1, hdist_ge_g u v]
      · linarith [(hE13_p v hv).2.2.2, hdist_ge_g' u v])
    (fun u hu v hv => by
      obtain ⟨z', hz', _, hvz'⟩ := (hE23b_p v hv).1
      have h1 := (c.C₁_depth_bounds (c.mem_U₂.mp (hP13_U₂ _ (walkVertex_mem_support P₁₃ z' hz'))).1).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v (walkVertex P₁₃ z' hz'))
      linarith [(hE02_p u hu).1, c.dist_ge_depth_diff u (walkVertex P₁₃ z' hz')])
    (fun u hu v hv => by
      obtain ⟨z, hz, _, huz⟩ := (hE03_p u hu).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn v u) (c.hconn u (walkVertex P₁₃ z hz))
      rw [vertexDist_symm c.Γ c.ℓ v u] at htri
      linarith [(hE23k_p v hv).2.2 _ (hP13_U₂ _ (walkVertex_mem_support P₁₃ z hz))])
    (fun u hu v hv => by
      obtain ⟨z, hz, hza, huz⟩ := (hE03_p u hu).1
      obtain ⟨p, hp, hvp⟩ := (hE13_p v hv).1
      have hfar := hfar_left z hz hza p hp
      have h1 := vertexDist_triangle c.Γ c.hℓ (c.hconn (walkVertex P₁₃ z hz) u) (c.hconn u p)
      have h2 := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v p)
      rw [vertexDist_symm c.Γ c.ℓ (walkVertex P₁₃ z hz) u] at h1
      linarith)
    (fun u hu v hv => by
      obtain ⟨z, hz, hza, huz⟩ := (hE03_p u hu).1
      obtain ⟨z', hz', hbz', hvz'⟩ := (hE23b_p v hv).1
      have hno := hshort z z' hz hz' hza hbz'
      have h1 := vertexDist_triangle c.Γ c.hℓ
        (c.hconn (walkVertex P₁₃ z hz) u) (c.hconn u (walkVertex P₁₃ z' hz'))
      have h2 := vertexDist_triangle c.Γ c.hℓ
        (c.hconn u v) (c.hconn v (walkVertex P₁₃ z' hz'))
      rw [vertexDist_symm c.Γ c.ℓ (walkVertex P₁₃ z hz) u] at h1
      linarith)
    (fun u hu v hv => by linarith [(hE23k_p u hu).2.1, (hE13_p v hv).2.2.2, hdist_ge_g' u v])
    (fun u hu v hv => by
      obtain ⟨z', hz', _, hvz'⟩ := (hE23b_p v hv).1
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn u v) (c.hconn v (walkVertex P₁₃ z' hz'))
      linarith [(hE23k_p u hu).2.2 _ (hP13_U₂ _ (walkVertex_mem_support P₁₃ z' hz'))])
    (fun u hu v hv => by
      obtain ⟨p, hp, hup⟩ := (hE13_p u hu).1
      obtain ⟨z', hz', hbz', hvz'⟩ := (hE23b_p v hv).1
      have hfar := hfar_right z' hz' hbz' p hp
      have h1 := vertexDist_triangle c.Γ c.hℓ (c.hconn (walkVertex P₁₃ z' hz') v) (c.hconn v p)
      have h2 := vertexDist_triangle c.Γ c.hℓ (c.hconn v u) (c.hconn u p)
      rw [vertexDist_symm c.Γ c.ℓ (walkVertex P₁₃ z' hz') v] at h1
      rw [vertexDist_symm c.Γ c.ℓ v u] at h2
      linarith)

/-- Standalone builder + assembler for the no-shortcut base case of Subcase 2B. -/
private theorem k4_case2B_build (c : K4Ctx) (F₀ : ℝ)
    (B1b K₂ Pxm B3b E₁₂ E₂₃ : Finset (Fin c.n))
    (u₀ xm v₀ vmu₀ vmv₀ b₁_y b₃_y y_s y_e p_star : Fin c.n)
    (Hw_u₀ : c.Γ.Walk c.s₁ vmu₀) (Hw_v₀ : c.Γ.Walk c.s₁ vmv₀)
    (P₁₃ : c.Γ.Walk y_s y_e) (W₀ : c.Γ.Walk b₁_y y_s) (W_M : c.Γ.Walk y_e b₃_y)
    (a b i_star : ℕ) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbM : b ≤ P₁₃.length - 1)
    (hi_star : i_star ≤ P₁₃.length) (ha_star : a ≤ i_star) (hstar_b : i_star ≤ b)
    (hp_star : p_star ∈ Pxm)
    (hstar_dist : vertexDist c.Γ c.ℓ (walkVertex P₁₃ i_star hi_star) p_star ≤ c.K)
    (hu₀_B1b : u₀ ∈ B1b) (hvmu₀_B1b : vmu₀ ∈ B1b) (hb₁_y : b₁_y ∈ B1b)
    (hB1b_conn : (c.Γ.induce {w | w ∈ B1b}).Connected)
    (hxm_K₂ : xm ∈ K₂) (hK₂_conn : (c.Γ.induce {w | w ∈ K₂}).Connected)
    (hxm_Px : xm ∈ Pxm) (hPx_conn : (c.Γ.induce {w | w ∈ Pxm}).Connected)
    (hv₀_B3b : v₀ ∈ B3b) (hvmv₀_B3b : vmv₀ ∈ B3b) (hb₃_y : b₃_y ∈ B3b)
    (hB3b_conn : (c.Γ.induce {w | w ∈ B3b}).Connected)
    (hE12_ne : E₁₂.Nonempty) (hE12_conn : (c.Γ.induce {w | w ∈ E₁₂}).Connected)
    (hE23_ne : E₂₃.Nonempty) (hE23_conn : (c.Γ.induce {w | w ∈ E₂₃}).Connected)
    (hE12_d1 : Disjoint B1b E₁₂) (hE12_d2 : Disjoint K₂ E₁₂)
    (hE23_d2 : Disjoint K₂ E₂₃) (hE23_d3 : Disjoint B3b E₂₃)
    (hE12_a1 : ∃ a ∈ B1b, ∃ x ∈ E₁₂, c.Γ.Adj a x) (hE12_a2 : ∃ b ∈ K₂, ∃ y ∈ E₁₂, c.Γ.Adj b y)
    (hE23_a2 : ∃ a ∈ K₂, ∃ x ∈ E₂₃, c.Γ.Adj a x) (hE23_a3 : ∃ b ∈ B3b, ∃ y ∈ E₂₃, c.Γ.Adj b y)
    (hu₀_g : vertexDist c.Γ c.ℓ c.p_start u₀ - F₀ ≤ c.K)
    (hv₀_g : 200 * c.R - c.K ≤ vertexDist c.Γ c.ℓ c.p_start v₀ - F₀)
    (hB1b_p : ∀ w ∈ B1b, vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R)
    (hB3b_p : ∀ w ∈ B3b, 160 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀)
    (hK₂_A₂ : K₂ ⊆ c.A₂)
    (hsep_B1_K2 : ∀ u ∈ B1b, ∀ v ∈ K₂, c.K < vertexDist c.Γ c.ℓ u v)
    (hsep_B1b_B3b : ∀ u ∈ B1b, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v)
    (hsep_K2_B3 : ∀ u ∈ K₂, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v)
    (hPx_p : ∀ w ∈ Pxm, c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      98 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 102 * c.R)
    (hE12_p : ∀ w ∈ E₁₂, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R + 4 * c.K ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hE23_p : ∀ w ∈ E₂₃, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      160 * c.R - 4 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hHwu_pre : ∀ w ∈ Hw_u₀.support, w ≠ vmu₀ → vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K)
    (hHwu_near : ∀ w ∈ Hw_u₀.support, w ∉ c.U₁ → vertexDist c.Γ c.ℓ w u₀ < 702 * c.K)
    (hHwv_pre : ∀ w ∈ Hw_v₀.support, w ≠ vmv₀ → vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K)
    (hHwv_near : ∀ w ∈ Hw_v₀.support, w ∉ c.U₁ → vertexDist c.Γ c.ℓ w v₀ < 702 * c.K)
    (hys_g : vertexDist c.Γ c.ℓ c.p_start y_s - F₀ ≤ 40 * c.R + 2 * c.K)
    (hye_g : 160 * c.R - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start y_e - F₀)
    (hP13_U₂ : ∀ w ∈ P₁₃.support, w ∈ c.U₂)
    (hP13_noM₁ : ∀ (i : ℕ) (hi : i ≤ P₁₃.length), 0 < i →
      ∀ b₁ ∈ B1b, 2 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ i hi) b₁)
    (hP13_noM₃ : ∀ (i : ℕ) (hi : i ≤ P₁₃.length), i < P₁₃.length →
      ∀ b₃ ∈ B3b, 2 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ i hi) b₃)
    (hW0_p : ∀ w ∈ W₀.support, vertexDist c.Γ c.ℓ w y_s ≤ 2 * c.K ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R + 2 * c.K)
    (hWM_p : ∀ w ∈ W_M.support, vertexDist c.Γ c.ℓ w y_e ≤ 2 * c.K ∧
      160 * c.R - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀)
    (hfar_left : ∀ (t : ℕ) (ht : t ≤ P₁₃.length), t < a →
      ∀ p ∈ Pxm, 4 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ t ht) p)
    (hfar_right : ∀ (t : ℕ) (ht : t ≤ P₁₃.length), b < t →
      ∀ p ∈ Pxm, 4 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ t ht) p)
    (hshort : ∀ (z z' : ℕ) (hz : z ≤ P₁₃.length) (hz' : z' ≤ P₁₃.length),
      z < a → b < z' → 10 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ z hz) (walkVertex P₁₃ z' hz')) :
    HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
  classical
  have hR := c.R_eq_K
  have hK := c.K_pos
  have hdist_ge_g : ∀ x y : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start y - F₀) - (vertexDist c.Γ c.ℓ c.p_start x - F₀) ≤
      vertexDist c.Γ c.ℓ x y := fun x y => by
    have := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start x) (c.hconn x y); linarith
  have hdist_ge_g' : ∀ x y : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start x - F₀) - (vertexDist c.Γ c.ℓ c.p_start y - F₀) ≤
      vertexDist c.Γ c.ℓ x y := fun x y => by
    rw [vertexDist_symm c.Γ c.ℓ x y]; exact hdist_ge_g y x
  obtain ⟨Pmid, _, hPmid_sub, hPmid_mem⟩ := walk_subwalk_len P₁₃ (i := a) (j := b) hab (by omega)
  let B3_2B : Finset (Fin c.n) := Pmid.support.toFinset
  have hB3_conn : (c.Γ.induce {w | w ∈ B3_2B}).Connected := walk_support_connected Pmid
  have ha_B3 : walkVertex P₁₃ a (by omega) ∈ B3_2B := List.mem_toFinset.mpr (by simp)
  have hb_B3 : walkVertex P₁₃ b (by omega) ∈ B3_2B := List.mem_toFinset.mpr (by simp)
  have hstar_B3 : walkVertex P₁₃ i_star hi_star ∈ B3_2B :=
    List.mem_toFinset.mpr (hPmid_mem i_star hi_star ha_star hstar_b)
  have hB3_p : ∀ w ∈ B3_2B, w ∈ c.U₂ ∧
      (∀ b₁ ∈ B1b, 2 * c.K < vertexDist c.Γ c.ℓ w b₁) ∧
      (∀ b₃ ∈ B3b, 2 * c.K < vertexDist c.Γ c.ℓ w b₃) := by
    intro w hw
    obtain ⟨t, ht, ht1, ht2, rfl⟩ := hPmid_sub w (List.mem_toFinset.mp hw)
    exact ⟨hP13_U₂ _ (walkVertex_mem_support P₁₃ t ht),
      hP13_noM₁ t ht (by omega), hP13_noM₃ t ht (by omega)⟩
  have hBB03 : ∀ u ∈ B1b, ∀ v ∈ B3_2B, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    rw [vertexDist_symm c.Γ c.ℓ u v]; linarith [(hB3_p v hv).2.1 u hu]
  have hBB13 : ∀ u ∈ K₂, ∀ v ∈ B3_2B, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    linarith [c.dist_A₂_U₂ (hK₂_A₂ hu) (hB3_p v hv).1]
  have hBB23 : ∀ u ∈ B3b, ∀ v ∈ B3_2B, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    rw [vertexDist_symm c.Γ c.ℓ u v]; linarith [(hB3_p v hv).2.2 u hu]
  obtain ⟨E02, hE02_ne, hE02_conn, hE02_sub, hE02_d0, hE02_d2, hE02_a0, hE02_a2⟩ :=
    walk_trim_between (c.no_edge_of_sep hsep_B1b_B3b).1 (c.no_edge_of_sep hsep_B1b_B3b).2
      (Hw_u₀.reverse.append Hw_v₀) hvmu₀_B1b hvmv₀_B3b
  have hE02_p : ∀ w ∈ E02, vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K ∧
      (w ∈ c.U₁ ∨ vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 2 * c.R ∨
        198 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀) := by
    intro w hw
    have hw_app := List.mem_toFinset.mp (hE02_sub hw)
    rw [SimpleGraph.Walk.support_append] at hw_app
    rcases List.mem_append.mp hw_app with hw1 | hw2
    · have hw1' : w ∈ Hw_u₀.support := by simpa [SimpleGraph.Walk.support_reverse] using hw1
      have hne : w ≠ vmu₀ := fun h => Finset.disjoint_right.mp hE02_d0 hw (h ▸ hvmu₀_B1b)
      refine ⟨hHwu_pre w hw1' hne, ?_⟩
      by_cases hwU₁ : w ∈ c.U₁
      · exact Or.inl hwU₁
      · right; left; linarith [hHwu_near w hw1' hwU₁, hdist_ge_g' w u₀]
    · have hw2' := List.mem_of_mem_tail hw2
      have hne : w ≠ vmv₀ := fun h => Finset.disjoint_right.mp hE02_d2 hw (h ▸ hvmv₀_B3b)
      refine ⟨hHwv_pre w hw2' hne, ?_⟩
      by_cases hwU₁ : w ∈ c.U₁
      · exact Or.inl hwU₁
      · right; right; linarith [hHwv_near w hw2' hwU₁, hdist_ge_g w v₀]
  obtain ⟨P0a, _, hP0a_sub, _⟩ := walk_subwalk_len P₁₃ (Nat.zero_le a) (by omega)
  obtain ⟨E03, hE03_ne, hE03_conn, hE03_sub, hE03_d0, hE03_d3, hE03_a0, hE03_a3⟩ :=
    walk_trim_between (c.no_edge_of_sep hBB03).1 (c.no_edge_of_sep hBB03).2
      (W₀.append (P0a.copy (walkVertex_zero P₁₃) rfl)) hb₁_y ha_B3
  have hE03_p : ∀ w ∈ E03,
      (∃ (z : ℕ) (hz : z ≤ P₁₃.length), z < a ∧ vertexDist c.Γ c.ℓ w (walkVertex P₁₃ z hz) ≤ 2 * c.K) ∧
      (∀ b₃ ∈ B3b, c.K < vertexDist c.Γ c.ℓ w b₃) := by
    intro w hw
    have hw_app := List.mem_toFinset.mp (hE03_sub hw)
    rw [SimpleGraph.Walk.support_append] at hw_app
    rcases List.mem_append.mp hw_app with hw0 | hwP
    · refine ⟨⟨0, Nat.zero_le _, by omega, by rw [walkVertex_zero]; exact (hW0_p w hw0).1⟩,
        fun b₃ hb₃ => by linarith [(hW0_p w hw0).2, hB3b_p b₃ hb₃, hdist_ge_g w b₃]⟩
    · have hwP' := List.mem_of_mem_tail hwP
      simp only [SimpleGraph.Walk.support_copy] at hwP'
      obtain ⟨t, ht, _, hta, rfl⟩ := hP0a_sub w hwP'
      have ht_lt : t < a := by
        by_contra hge
        have hteq : t = a := by omega
        have hveq : walkVertex P₁₃ t ht = walkVertex P₁₃ a (by omega) :=
          walkVertex_congr P₁₃ ht (by omega) hteq
        exact Finset.disjoint_right.mp hE03_d3 hw (hveq ▸ ha_B3)
      refine ⟨⟨t, ht, ht_lt, by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩, fun b₃ hb₃ => ?_⟩
      by_cases ht0 : t = 0
      · have hveq : walkVertex P₁₃ t ht = y_s :=
          (walkVertex_congr P₁₃ ht (Nat.zero_le _) ht0).trans (walkVertex_zero P₁₃)
        rw [hveq]; linarith [hys_g, hB3b_p b₃ hb₃, hdist_ge_g y_s b₃]
      · linarith [hP13_noM₃ t ht (by omega) b₃ hb₃]
  obtain ⟨PbM, _, hPbM_sub, _⟩ := walk_subwalk_len P₁₃ (i := b) (j := P₁₃.length) (by omega) le_rfl
  have hBB32 : ∀ u ∈ B3_2B, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    linarith [(hB3_p u hu).2.2 v hv]
  obtain ⟨E23, hE23_ne_b, hE23_conn_b, hE23_sub_b, hE23_d3_b, hE23_d2_b, hE23_a3_b, hE23_a2_b⟩ :=
    walk_trim_between (c.no_edge_of_sep hBB32).1 (c.no_edge_of_sep hBB32).2
      ((PbM.copy rfl (walkVertex_length P₁₃)).append W_M) hb_B3 hb₃_y
  have hE23_p_b : ∀ w ∈ E23,
      (∃ (z' : ℕ) (hz' : z' ≤ P₁₃.length), b < z' ∧ vertexDist c.Γ c.ℓ w (walkVertex P₁₃ z' hz') ≤ 2 * c.K) ∧
      (∀ b₁ ∈ B1b, c.K < vertexDist c.Γ c.ℓ w b₁) := by
    intro w hw
    have hw_app := List.mem_toFinset.mp (hE23_sub_b hw)
    rw [SimpleGraph.Walk.support_append] at hw_app
    rcases List.mem_append.mp hw_app with hwP | hwM
    · simp only [SimpleGraph.Walk.support_copy] at hwP
      obtain ⟨t, ht, hbt, _, rfl⟩ := hPbM_sub w hwP
      have ht_gt : b < t := by
        by_contra hle
        have hteq : t = b := by omega
        have hveq : walkVertex P₁₃ t ht = walkVertex P₁₃ b (by omega) :=
          walkVertex_congr P₁₃ ht (by omega) hteq
        exact Finset.disjoint_right.mp hE23_d3_b hw (hveq ▸ hb_B3)
      refine ⟨⟨t, ht, ht_gt, by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩, fun b₁ hb₁ => ?_⟩
      by_cases htM : t = P₁₃.length
      · have hveq : walkVertex P₁₃ t ht = y_e :=
          (walkVertex_congr P₁₃ ht le_rfl htM).trans (walkVertex_length P₁₃)
        rw [hveq]; linarith [hye_g, hB1b_p b₁ hb₁, hdist_ge_g' y_e b₁]
      · linarith [hP13_noM₁ t ht (by omega) b₁ hb₁]
    · have hwM' := List.mem_of_mem_tail hwM
      refine ⟨⟨P₁₃.length, le_rfl, by omega, by rw [walkVertex_length]; exact (hWM_p w hwM').1⟩,
        fun b₁ hb₁ => by linarith [(hWM_p w hwM').2, hB1b_p b₁ hb₁, hdist_ge_g' w b₁]⟩
  obtain ⟨WPx, hWPx_sub⟩ := exists_walk_in_connected hPx_conn hxm_Px hp_star
  obtain ⟨Wbr, _, hWbr_len⟩ := exists_shortest_walk c.Γ c.hℓ
    (c.hconn p_star (walkVertex P₁₃ i_star hi_star))
  obtain ⟨E13, hE13_ne, hE13_conn, hE13_sub, hE13_d1, hE13_d3, hE13_a1, hE13_a3⟩ :=
    walk_trim_between (c.no_edge_of_sep hBB13).1 (c.no_edge_of_sep hBB13).2
      (WPx.append Wbr) hxm_K₂ hstar_B3
  have hE13_p : ∀ w ∈ E13, (∃ p ∈ Pxm, vertexDist c.Γ c.ℓ w p ≤ c.K) ∧
      c.L₁ - 301 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      97 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 103 * c.R := by
    intro w hw
    have hnear : ∃ p ∈ Pxm, vertexDist c.Γ c.ℓ w p ≤ c.K := by
      have hw_app := List.mem_toFinset.mp (hE13_sub hw)
      rw [SimpleGraph.Walk.support_append] at hw_app
      rcases List.mem_append.mp hw_app with hwP | hwB
      · exact ⟨w, hWPx_sub w hwP, by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩
      · have hwB' := List.mem_of_mem_tail hwB
        have hsp := shortest_walk_split c.Γ c.hℓ Wbr hWbr_len hwB'
        have hnn := vertexDist_nonneg c.Γ c.hℓ w (walkVertex P₁₃ i_star hi_star)
        rw [vertexDist_symm c.Γ c.ℓ (walkVertex P₁₃ i_star hi_star) p_star] at hstar_dist
        refine ⟨p_star, hp_star, ?_⟩
        rw [vertexDist_symm c.Γ c.ℓ w p_star]
        linarith [hsp.2.2]
    obtain ⟨p, hp, hwp⟩ := hnear
    exact ⟨⟨p, hp, hwp⟩,
      by linarith [(hPx_p p hp).1, c.dist_ge_depth_diff w p],
      by linarith [(hPx_p p hp).2.1, hdist_ge_g w p],
      by linarith [(hPx_p p hp).2.2, hdist_ge_g' w p]⟩
  exact c.k4_case2B_assemble F₀ P₁₃ hP13_U₂ a b B1b K₂ B3b B3_2B Pxm
    E₁₂ E02 E03 E₂₃ E13 E23 u₀ xm v₀ (walkVertex P₁₃ i_star hi_star)
    hu₀_B1b hB1b_conn hxm_K₂ hK₂_conn hv₀_B3b hB3b_conn hstar_B3 hB3_conn
    hE12_ne hE12_conn hE02_ne hE02_conn hE03_ne hE03_conn
    hE23_ne hE23_conn hE13_ne hE13_conn hE23_ne_b hE23_conn_b
    hE12_d1 hE12_d2 hE02_d0 hE02_d2 hE03_d0 hE03_d3
    hE23_d2 hE23_d3 hE13_d1 hE13_d3 hE23_d2_b hE23_d3_b
    hE12_a1 hE12_a2 hE02_a0 hE02_a2 hE03_a0 hE03_a3
    hE23_a2 hE23_a3 hE13_a1 hE13_a3 hE23_a2_b hE23_a3_b
    hB1b_p hB3b_p hK₂_A₂ (fun w hw => (hB3_p w hw).1)
    hsep_B1_K2 hsep_B1b_B3b hBB03 hsep_K2_B3 hBB13 hBB23
    hE12_p hE23_p hE02_p hE03_p hE23_p_b hE13_p
    hfar_left hfar_right hshort

/-- Standalone Subcase 2A/2B router and strong induction on `[a, b]` along `P₁₃`. -/
private theorem k4_case2_route_induction (c : K4Ctx) (F₀ : ℝ)
    (B1b K₂ Pxm B3b E₁₂ E₂₃ : Finset (Fin c.n))
    (u₀ xm v₀ vmu₀ vmv₀ b₁_y b₃_y y_s y_e : Fin c.n)
    (Hw_u₀ : c.Γ.Walk c.s₁ vmu₀) (Hw_v₀ : c.Γ.Walk c.s₁ vmv₀)
    (P₁₃ : c.Γ.Walk y_s y_e) (W₀ : c.Γ.Walk b₁_y y_s) (W_M : c.Γ.Walk y_e b₃_y)
    (hu₀_B1b : u₀ ∈ B1b) (hvmu₀_B1b : vmu₀ ∈ B1b) (hb₁_y : b₁_y ∈ B1b)
    (hB1b_conn : (c.Γ.induce {w | w ∈ B1b}).Connected)
    (hxm_K₂ : xm ∈ K₂) (hK₂_conn : (c.Γ.induce {w | w ∈ K₂}).Connected)
    (hxm_Px : xm ∈ Pxm) (hPx_conn : (c.Γ.induce {w | w ∈ Pxm}).Connected)
    (hv₀_B3b : v₀ ∈ B3b) (hvmv₀_B3b : vmv₀ ∈ B3b) (hb₃_y : b₃_y ∈ B3b)
    (hB3b_conn : (c.Γ.induce {w | w ∈ B3b}).Connected)
    (hE12_ne : E₁₂.Nonempty) (hE12_conn : (c.Γ.induce {w | w ∈ E₁₂}).Connected)
    (hE23_ne : E₂₃.Nonempty) (hE23_conn : (c.Γ.induce {w | w ∈ E₂₃}).Connected)
    (hE12_d1 : Disjoint B1b E₁₂) (hE12_d2 : Disjoint K₂ E₁₂)
    (hE23_d2 : Disjoint K₂ E₂₃) (hE23_d3 : Disjoint B3b E₂₃)
    (hE12_a1 : ∃ a ∈ B1b, ∃ x ∈ E₁₂, c.Γ.Adj a x) (hE12_a2 : ∃ b ∈ K₂, ∃ y ∈ E₁₂, c.Γ.Adj b y)
    (hE23_a2 : ∃ a ∈ K₂, ∃ x ∈ E₂₃, c.Γ.Adj a x) (hE23_a3 : ∃ b ∈ B3b, ∃ y ∈ E₂₃, c.Γ.Adj b y)
    (hu₀_g : vertexDist c.Γ c.ℓ c.p_start u₀ - F₀ ≤ c.K)
    (hv₀_g : 200 * c.R - c.K ≤ vertexDist c.Γ c.ℓ c.p_start v₀ - F₀)
    (hB1b_p : ∀ w ∈ B1b, vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R)
    (hB3b_p : ∀ w ∈ B3b, 160 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀)
    (hK₂_A₂ : K₂ ⊆ c.A₂)
    (hsep_B1_K2 : ∀ u ∈ B1b, ∀ v ∈ K₂, c.K < vertexDist c.Γ c.ℓ u v)
    (hsep_B1b_B3b : ∀ u ∈ B1b, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v)
    (hsep_K2_B3 : ∀ u ∈ K₂, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v)
    (hPx_p : ∀ w ∈ Pxm, c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      98 * c.R ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 102 * c.R)
    (hE12_p : ∀ w ∈ E₁₂, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R + 4 * c.K ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hE23_p : ∀ w ∈ E₂₃, c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      160 * c.R - 4 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u)
    (hHwu_pre : ∀ w ∈ Hw_u₀.support, w ≠ vmu₀ → vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K)
    (hHwu_near : ∀ w ∈ Hw_u₀.support, w ∉ c.U₁ → vertexDist c.Γ c.ℓ w u₀ < 702 * c.K)
    (hHwv_pre : ∀ w ∈ Hw_v₀.support, w ≠ vmv₀ → vertexDist c.Γ c.ℓ c.s₁ w < c.L₁ - 300 * c.K)
    (hHwv_near : ∀ w ∈ Hw_v₀.support, w ∉ c.U₁ → vertexDist c.Γ c.ℓ w v₀ < 702 * c.K)
    (hys_U₂ : y_s ∈ c.U₂) (hye_U₂ : y_e ∈ c.U₂)
    (hys_b1 : vertexDist c.Γ c.ℓ y_s b₁_y ≤ 2 * c.K)
    (hye_b3 : vertexDist c.Γ c.ℓ y_e b₃_y ≤ 2 * c.K)
    (hys_g : vertexDist c.Γ c.ℓ c.p_start y_s - F₀ ≤ 40 * c.R + 2 * c.K)
    (hye_g : 160 * c.R - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start y_e - F₀)
    (hP13_U₂ : ∀ w ∈ P₁₃.support, w ∈ c.U₂)
    (hP13_noM₁ : ∀ (i : ℕ) (hi : i ≤ P₁₃.length), 0 < i →
      ∀ b₁ ∈ B1b, 2 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ i hi) b₁)
    (hP13_noM₃ : ∀ (i : ℕ) (hi : i ≤ P₁₃.length), i < P₁₃.length →
      ∀ b₃ ∈ B3b, 2 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ i hi) b₃)
    (hW0_p : ∀ w ∈ W₀.support, vertexDist c.Γ c.ℓ w y_s ≤ 2 * c.K ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 40 * c.R + 2 * c.K)
    (hWM_p : ∀ w ∈ W_M.support, vertexDist c.Γ c.ℓ w y_e ≤ 2 * c.K ∧
      160 * c.R - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀)
    (hSubcase2A : ∀ {b₁ b₃ : Fin c.n} (W : c.Γ.Walk b₁ b₃),
      b₁ ∈ B1b → b₃ ∈ B3b →
      (∀ w ∈ W.support, (∃ u ∈ c.U₂, vertexDist c.Γ c.ℓ w u ≤ 12 * c.K) ∧
        (∀ p ∈ Pxm, c.K < vertexDist c.Γ c.ℓ w p)) →
      HasKFatCliqueMinor c.Γ c.ℓ 4 c.K) :
    HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
  classical
  have hR := c.R_eq_K
  have hK := c.K_pos
  have hdist_ge_g : ∀ a b : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start b - F₀) - (vertexDist c.Γ c.ℓ c.p_start a - F₀) ≤
      vertexDist c.Γ c.ℓ a b := fun a b => by
    have := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a) (c.hconn a b); linarith
  have hdist_ge_g' : ∀ a b : Fin c.n,
      (vertexDist c.Γ c.ℓ c.p_start a - F₀) - (vertexDist c.Γ c.ℓ c.p_start b - F₀) ≤
      vertexDist c.Γ c.ℓ a b := fun a b => by
    rw [vertexDist_symm c.Γ c.ℓ a b]; exact hdist_ge_g b a
  by_cases hhit : ∃ (i : ℕ) (hi : i ≤ P₁₃.length), ∃ p ∈ Pxm,
      vertexDist c.Γ c.ℓ (walkVertex P₁₃ i hi) p ≤ c.K
  · obtain ⟨i_star, hi_star, p_star, hp_star, hstar_dist⟩ := hhit
    let NearSet : Finset ℕ := (Finset.range (P₁₃.length + 1)).filter fun i =>
      ∃ (hi : i ≤ P₁₃.length), ∃ p ∈ Pxm, vertexDist c.Γ c.ℓ (walkVertex P₁₃ i hi) p ≤ 4 * c.K
    have hNear_ne : NearSet.Nonempty := ⟨i_star, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hi_star, p_star, hp_star, by linarith⟩⟩
    let i_L := NearSet.min' hNear_ne
    let i_R := NearSet.max' hNear_ne
    have hiL_mem := Finset.min'_mem NearSet hNear_ne
    have hiR_mem := Finset.max'_mem NearSet hNear_ne
    have hiL_le_star : i_L ≤ i_star := Finset.min'_le NearSet i_star
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_star, p_star, hp_star, by linarith⟩)
    have hstar_le_iR : i_star ≤ i_R := Finset.le_max' NearSet i_star
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_star, p_star, hp_star, by linarith⟩)
    have hiL_pos : 1 ≤ i_L := by
      by_contra h0
      have heq : i_L = 0 := by omega
      obtain ⟨h_le, p, hp, hd⟩ := (Finset.mem_filter.mp hiL_mem).2
      have hveq : walkVertex P₁₃ i_L h_le = y_s :=
        (walkVertex_congr P₁₃ h_le (Nat.zero_le _) heq).trans (walkVertex_zero P₁₃)
      rw [hveq] at hd
      linarith [hys_g, (hPx_p p hp).2.1, hdist_ge_g y_s p]
    have hiR_lt : i_R ≤ P₁₃.length - 1 := by
      obtain ⟨h_le, p, hp, hd⟩ := (Finset.mem_filter.mp hiR_mem).2
      by_contra hge
      have heq : i_R = P₁₃.length := by omega
      have hveq : walkVertex P₁₃ i_R h_le = y_e :=
        (walkVertex_congr P₁₃ h_le le_rfl heq).trans (walkVertex_length P₁₃)
      rw [hveq] at hd
      linarith [hye_g, (hPx_p p hp).2.2, hdist_ge_g' y_e p]
    have hfar_left : ∀ (t : ℕ) (ht : t ≤ P₁₃.length), t < i_L →
        ∀ p ∈ Pxm, 4 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ t ht) p := by
      intro t ht hlt p hp
      by_contra hle; push Not at hle
      have hmem : t ∈ NearSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, p, hp, hle⟩
      have := Finset.min'_le NearSet t hmem
      omega
    have hfar_right : ∀ (t : ℕ) (ht : t ≤ P₁₃.length), i_R < t →
        ∀ p ∈ Pxm, 4 * c.K < vertexDist c.Γ c.ℓ (walkVertex P₁₃ t ht) p := by
      intro t ht hgt p hp
      by_contra hle; push Not at hle
      have hmem : t ∈ NearSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, p, hp, hle⟩
      have := Finset.le_max' NearSet t hmem
      omega
    have hind : ∀ (rem : ℕ) (a b : ℕ),
        1 ≤ a → a ≤ i_L → i_R ≤ b → b ≤ P₁₃.length - 1 → P₁₃.length - (b - a) ≤ rem →
        HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
      intro rem
      induction rem with
      | zero => intro a b _ _ _ _ _; omega
      | succ rem ih =>
        intro a b ha1 haL hbR hbM hrem
        by_cases hshort : ∃ (z z' : ℕ) (hz : z ≤ P₁₃.length) (hz' : z' ≤ P₁₃.length),
            z < a ∧ b < z' ∧ vertexDist c.Γ c.ℓ (walkVertex P₁₃ z hz) (walkVertex P₁₃ z' hz') ≤ 10 * c.K
        · obtain ⟨z, z', hz, hz', hza, hbz', hzz'⟩ := hshort
          by_cases hz0 : z = 0
          · have hveq0 : walkVertex P₁₃ z hz = y_s :=
              (walkVertex_congr P₁₃ hz (Nat.zero_le _) hz0).trans (walkVertex_zero P₁₃)
            rw [hveq0] at hzz'
            have hd_b1 : vertexDist c.Γ c.ℓ b₁_y (walkVertex P₁₃ z' hz') ≤ 12 * c.K := by
              have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn b₁_y y_s) (c.hconn y_s (walkVertex P₁₃ z' hz'))
              rw [vertexDist_symm c.Γ c.ℓ y_s b₁_y] at hys_b1
              linarith
            obtain ⟨Wsh, _, hWsh_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn b₁_y (walkVertex P₁₃ z' hz'))
            obtain ⟨Psuf, _, hPsuf_sub, _⟩ := walk_subwalk_len P₁₃ hz' le_rfl
            let Wtot : c.Γ.Walk b₁_y b₃_y := Wsh.append ((Psuf.copy rfl (walkVertex_length P₁₃)).append W_M)
            refine hSubcase2A Wtot hb₁_y hb₃_y ?_
            intro w hw
            rw [SimpleGraph.Walk.support_append] at hw
            rcases List.mem_append.mp hw with hw1 | hw2
            · have hsp := shortest_walk_split c.Γ c.hℓ Wsh hWsh_len hw1
              have hnn1 := vertexDist_nonneg c.Γ c.hℓ b₁_y w
              have hnn2 := vertexDist_nonneg c.Γ c.hℓ w (walkVertex P₁₃ z' hz')
              have hwu : vertexDist c.Γ c.ℓ w (walkVertex P₁₃ z' hz') ≤ 12 * c.K := by linarith [hsp.2.2]
              have hwb1 : vertexDist c.Γ c.ℓ b₁_y w ≤ 12 * c.K := by linarith [hsp.2.2]
              refine ⟨⟨walkVertex P₁₃ z' hz', hP13_U₂ _ (walkVertex_mem_support P₁₃ z' hz'), hwu⟩,
                fun p hp => by linarith [hB1b_p b₁_y hb₁_y, (hPx_p p hp).2.1, hdist_ge_g b₁_y w, hdist_ge_g w p]⟩
            · have hw2' := List.mem_of_mem_tail hw2
              rw [SimpleGraph.Walk.support_append] at hw2'
              rcases List.mem_append.mp hw2' with hwP | hwM
              · simp only [SimpleGraph.Walk.support_copy] at hwP
                obtain ⟨t, ht, ht1, _, rfl⟩ := hPsuf_sub w hwP
                exact ⟨⟨walkVertex P₁₃ t ht, hP13_U₂ _ (walkVertex_mem_support P₁₃ t ht),
                  by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩,
                  fun p hp => by linarith [hfar_right t ht (by omega) p hp]⟩
              · have hwM' := List.mem_of_mem_tail hwM
                exact ⟨⟨y_e, hye_U₂, by linarith [(hWM_p w hwM').1]⟩,
                  fun p hp => by linarith [(hWM_p w hwM').2, (hPx_p p hp).2.2, hdist_ge_g' w p]⟩
          · by_cases hz'M : z' = P₁₃.length
            · have hveqM : walkVertex P₁₃ z' hz' = y_e :=
                (walkVertex_congr P₁₃ hz' le_rfl hz'M).trans (walkVertex_length P₁₃)
              rw [hveqM] at hzz'
              have hd_b3 : vertexDist c.Γ c.ℓ (walkVertex P₁₃ z hz) b₃_y ≤ 12 * c.K := by
                have htri := vertexDist_triangle c.Γ c.hℓ
                  (c.hconn (walkVertex P₁₃ z hz) y_e) (c.hconn y_e b₃_y)
                linarith
              obtain ⟨Wsh, _, hWsh_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn (walkVertex P₁₃ z hz) b₃_y)
              obtain ⟨Ppre, _, hPpre_sub, _⟩ := walk_subwalk_len P₁₃ (Nat.zero_le z) hz
              let Wtot : c.Γ.Walk b₁_y b₃_y := W₀.append ((Ppre.copy (walkVertex_zero P₁₃) rfl).append Wsh)
              refine hSubcase2A Wtot hb₁_y hb₃_y ?_
              intro w hw
              rw [SimpleGraph.Walk.support_append] at hw
              rcases List.mem_append.mp hw with hw0 | hw2
              · exact ⟨⟨y_s, hys_U₂, by linarith [(hW0_p w hw0).1]⟩,
                  fun p hp => by linarith [(hW0_p w hw0).2, (hPx_p p hp).2.1, hdist_ge_g w p]⟩
              · have hw2' := List.mem_of_mem_tail hw2
                rw [SimpleGraph.Walk.support_append] at hw2'
                rcases List.mem_append.mp hw2' with hwP | hwS
                · simp only [SimpleGraph.Walk.support_copy] at hwP
                  obtain ⟨t, ht, _, ht2, rfl⟩ := hPpre_sub w hwP
                  exact ⟨⟨walkVertex P₁₃ t ht, hP13_U₂ _ (walkVertex_mem_support P₁₃ t ht),
                    by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩,
                    fun p hp => by linarith [hfar_left t ht (by omega) p hp]⟩
                · have hwS' := List.mem_of_mem_tail hwS
                  have hsp := shortest_walk_split c.Γ c.hℓ Wsh hWsh_len hwS'
                  have hnn1 := vertexDist_nonneg c.Γ c.hℓ (walkVertex P₁₃ z hz) w
                  have hnn2 := vertexDist_nonneg c.Γ c.hℓ w b₃_y
                  have hwu : vertexDist c.Γ c.ℓ w (walkVertex P₁₃ z hz) ≤ 12 * c.K := by
                    rw [vertexDist_symm c.Γ c.ℓ w _]; linarith [hsp.2.2]
                  have hwb3 : vertexDist c.Γ c.ℓ w b₃_y ≤ 12 * c.K := by linarith [hsp.2.2]
                  refine ⟨⟨walkVertex P₁₃ z hz, hP13_U₂ _ (walkVertex_mem_support P₁₃ z hz), hwu⟩,
                    fun p hp => by linarith [hB3b_p b₃_y hb₃_y, (hPx_p p hp).2.2, hdist_ge_g w b₃_y, hdist_ge_g' w p]⟩
            · exact ih z z' (by omega) (by omega) (by omega) (by omega) (by omega)
        · push Not at hshort
          exact c.k4_case2B_build F₀ B1b K₂ Pxm B3b E₁₂ E₂₃
            u₀ xm v₀ vmu₀ vmv₀ b₁_y b₃_y y_s y_e p_star Hw_u₀ Hw_v₀ P₁₃ W₀ W_M
            a b i_star ha1 (by omega) hbM hi_star (by omega) (by omega) hp_star hstar_dist
            hu₀_B1b hvmu₀_B1b hb₁_y hB1b_conn hxm_K₂ hK₂_conn hxm_Px hPx_conn
            hv₀_B3b hvmv₀_B3b hb₃_y hB3b_conn hE12_ne hE12_conn hE23_ne hE23_conn
            hE12_d1 hE12_d2 hE23_d2 hE23_d3 hE12_a1 hE12_a2 hE23_a2 hE23_a3
            hu₀_g hv₀_g hB1b_p hB3b_p hK₂_A₂ hsep_B1_K2 hsep_B1b_B3b hsep_K2_B3
            hPx_p hE12_p hE23_p hHwu_pre hHwu_near hHwv_pre hHwv_near
            hys_g hye_g hP13_U₂ hP13_noM₁ hP13_noM₃ hW0_p hWM_p
            (fun t ht hta p hp => hfar_left t ht (by omega) p hp)
            (fun t ht hbt p hp => hfar_right t ht (by omega) p hp)
            hshort
    exact hind (P₁₃.length - (i_R - i_L)) i_L i_R hiL_pos le_rfl le_rfl hiR_lt le_rfl
  · push Not at hhit
    refine hSubcase2A (W₀.append (P₁₃.append W_M)) hb₁_y hb₃_y ?_
    intro w hw
    rw [SimpleGraph.Walk.support_append] at hw
    rcases List.mem_append.mp hw with hw0 | hw2
    · exact ⟨⟨y_s, hys_U₂, by linarith [(hW0_p w hw0).1]⟩,
        fun p hp => by linarith [(hW0_p w hw0).2, (hPx_p p hp).2.1, hdist_ge_g w p]⟩
    · have hw2' := List.mem_of_mem_tail hw2
      rw [SimpleGraph.Walk.support_append] at hw2'
      rcases List.mem_append.mp hw2' with hwP | hwM
      · obtain ⟨t, ht, rfl⟩ := (mem_support_iff_walkVertex P₁₃ w).mp hwP
        exact ⟨⟨walkVertex P₁₃ t ht, hP13_U₂ _ (walkVertex_mem_support P₁₃ t ht),
          by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩, hhit t ht⟩
      · have hwM' := List.mem_of_mem_tail hwM
        exact ⟨⟨y_e, hye_U₂, by linarith [(hWM_p w hwM').1]⟩,
          fun p hp => by linarith [(hWM_p w hwM').2, (hPx_p p hp).2.2, hdist_ge_g' w p]⟩

/-- **Case 2 (`k4_case2_hasKFatMinor`)**:
given a connected component `H' ⊆ A₂` where EVERY vertex `w ∈ H'` is Type 2 and has
`g w := f w - F₀ ∈ [0, 200 * R]` (with `u₀, v₀ ∈ H'`, `g u₀ ≤ K`, `g v₀ ≥ 200 * R - K`),
`Γ` has a `K`-fat `K_4`-minor (`HasKFatCliqueMinor c.Γ c.ℓ 4 c.K`). -/
theorem k4_case2_hasKFatMinor (c : K4Ctx) (F₀ : ℝ) (H' : Finset (Fin c.n))
    (hH'_sub : H' ⊆ c.A₂)
    (hH'_conn : (c.Γ.induce {w | w ∈ H'}).Connected)
    (hH'_t2 : ∀ w ∈ H', ¬ c.IsType1 w)
    (hH'_g : ∀ w ∈ H', 0 ≤ vertexDist c.Γ c.ℓ c.p_start w - F₀ ∧
      vertexDist c.Γ c.ℓ c.p_start w - F₀ ≤ 200 * c.R)
    {u₀ v₀ : Fin c.n} (hu₀ : u₀ ∈ H') (hv₀ : v₀ ∈ H')
    (hu₀_g : vertexDist c.Γ c.ℓ c.p_start u₀ - F₀ ≤ c.K)
    (hv₀_g : 200 * c.R - c.K ≤ vertexDist c.Γ c.ℓ c.p_start v₀ - F₀) :
    HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
  classical
  have hR := c.R_eq_K
  have hK := c.K_pos
  let g (w : Fin c.n) : ℝ := vertexDist c.Γ c.ℓ c.p_start w - F₀
  have hg_lip : ∀ a b : Fin c.n, |g a - g b| ≤ vertexDist c.Γ c.ℓ a b := by
    intro a b
    have h1 := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a) (c.hconn a b)
    have h2 := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start b) (c.hconn b a)
    rw [vertexDist_symm c.Γ c.ℓ b a] at h2
    rw [abs_le]; constructor <;> dsimp only [g] <;> linarith
  have hg_edge : ∀ a b : Fin c.n, c.Γ.Adj a b → |g a - g b| ≤ 2 * c.r := fun a b hab =>
    (hg_lip a b).trans ((vertexDist_le_adj c.Γ c.hℓ hab).trans (c.hedge a b hab))
  have hdist_ge_g : ∀ a b : Fin c.n, g b - g a ≤ vertexDist c.Γ c.ℓ a b := fun a b =>
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact hg_lip a b)
  have hdist_ge_g' : ∀ a b : Fin c.n, g a - g b ≤ vertexDist c.Γ c.ℓ a b := fun a b =>
    (le_abs_self _).trans (hg_lip a b)
  -- Step 1: Type-2 decompositions of `u₀` and `v₀`, and base branches `B1_base`, `B3_base`.
  obtain ⟨Pu₀, Htop_u₀, wu₀, vmu₀, Hw_u₀, hu₀_Pu, hwu₀_Pu, hwu₀_U₂, hvmu₀_Pu, hPu_conn, hPu_p,
    hHu_ne, hHu_conn, hHu_d1, hHu_dP, hHu_a1, hHu_aP, hHu_p, hHwu_pre, hHwu_near⟩ :=
    c.type2_decomp (hH'_sub hu₀) (hH'_t2 u₀ hu₀)
  obtain ⟨Pv₀, Htop_v₀, wv₀, vmv₀, Hw_v₀, hv₀_Pv, hwv₀_Pv, hwv₀_U₂, hvmv₀_Pv, hPv_conn, hPv_p,
    hHv_ne, hHv_conn, hHv_d1, hHv_dP, hHv_a1, hHv_aP, hHv_p, hHwv_pre, hHwv_near⟩ :=
    c.type2_decomp (hH'_sub hv₀) (hH'_t2 v₀ hv₀)
  let X₁ : Finset (Fin c.n) := subsetComp c.Γ (H'.filter fun w => g w ≤ 40 * c.R) u₀
  let X₃ : Finset (Fin c.n) := subsetComp c.Γ (H'.filter fun w => 160 * c.R ≤ g w) v₀
  have hu₀_S₁ : u₀ ∈ H'.filter (fun w => g w ≤ 40 * c.R) :=
    Finset.mem_filter.mpr ⟨hu₀, by linarith⟩
  have hv₀_S₃ : v₀ ∈ H'.filter (fun w => 160 * c.R ≤ g w) :=
    Finset.mem_filter.mpr ⟨hv₀, by linarith⟩
  let B1b : Finset (Fin c.n) := X₁ ∪ Pu₀
  let B3b : Finset (Fin c.n) := X₃ ∪ Pv₀
  have hB1b_conn : (c.Γ.induce {w | w ∈ B1b}).Connected :=
    connected_union_of_inter (subsetComp_connected c.Γ hu₀_S₁) hPu_conn
      (Or.inl ⟨u₀, mem_subsetComp_self c.Γ hu₀_S₁, hu₀_Pu⟩)
  have hB3b_conn : (c.Γ.induce {w | w ∈ B3b}).Connected :=
    connected_union_of_inter (subsetComp_connected c.Γ hv₀_S₃) hPv_conn
      (Or.inl ⟨v₀, mem_subsetComp_self c.Γ hv₀_S₃, hv₀_Pv⟩)
  have hu₀_B1b : u₀ ∈ B1b := Finset.mem_union_right X₁ hu₀_Pu
  have hwu₀_B1b : wu₀ ∈ B1b := Finset.mem_union_right X₁ hwu₀_Pu
  have hvmu₀_B1b : vmu₀ ∈ B1b := Finset.mem_union_right X₁ hvmu₀_Pu
  have hv₀_B3b : v₀ ∈ B3b := Finset.mem_union_right X₃ hv₀_Pv
  have hwv₀_B3b : wv₀ ∈ B3b := Finset.mem_union_right X₃ hwv₀_Pv
  have hvmv₀_B3b : vmv₀ ∈ B3b := Finset.mem_union_right X₃ hvmv₀_Pv
  have hB1b_p : ∀ w ∈ B1b, g w ≤ 40 * c.R ∧ c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwX | hwP
    · have hwF := Finset.mem_filter.mp (subsetComp_subset c.Γ _ u₀ hwX)
      exact ⟨hwF.2, by linarith [(c.A₂_bounds (hH'_sub hwF.1)).1]⟩
    · have hp := hPu_p w hwP
      have hgw : g w ≤ g u₀ + vertexDist c.Γ c.ℓ u₀ w := by
        have := hdist_ge_g u₀ w; linarith
      rw [vertexDist_symm c.Γ c.ℓ u₀ w] at hgw
      exact ⟨by linarith, hp.1⟩
  have hB3b_p : ∀ w ∈ B3b, 160 * c.R ≤ g w ∧ c.L₁ - 300 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwX | hwP
    · have hwF := Finset.mem_filter.mp (subsetComp_subset c.Γ _ v₀ hwX)
      exact ⟨hwF.2, by linarith [(c.A₂_bounds (hH'_sub hwF.1)).1]⟩
    · have hp := hPv_p w hwP
      have hgw : g v₀ - vertexDist c.Γ c.ℓ w v₀ ≤ g w := by
        have := hdist_ge_g' v₀ w; rw [vertexDist_symm c.Γ c.ℓ v₀ w] at this; linarith
      exact ⟨by linarith, hp.1⟩
  have hsep_B1b_B3b : ∀ u ∈ B1b, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    linarith [(hB1b_p u hu).1, (hB3b_p v hv).1, hdist_ge_g u v]
  -- Step 2: Anti-sawtooth middle component `K₂` + short bridges `E₁₂`, `E₂₃` via min-hop walk `Q` in `H'`.
  let N₁ : Finset (Fin c.n) := H'.filter fun w => ∃ b ∈ B1b, vertexDist c.Γ c.ℓ w b ≤ 2 * c.K
  let N₃ : Finset (Fin c.n) := H'.filter fun w => ∃ b ∈ B3b, vertexDist c.Γ c.ℓ w b ≤ 2 * c.K
  have hu₀_N₁ : u₀ ∈ N₁ := Finset.mem_filter.mpr
    ⟨hu₀, u₀, hu₀_B1b, by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩
  have hv₀_N₃ : v₀ ∈ N₃ := Finset.mem_filter.mpr
    ⟨hv₀, v₀, hv₀_B3b, by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩
  obtain ⟨pH', hpH'_sub⟩ := exists_walk_in_connected hH'_conn hu₀ hv₀
  obtain ⟨q_s, q_e, Q, hqs_N₁, hqe_N₃, _, hQ_H', hQ_noN₁, hQ_noN₃⟩ :=
    exists_minHop_subWalk_between pH' hpH'_sub hu₀_N₁ hv₀_N₃
  have hN₁_g : ∀ w ∈ N₁, g w ≤ 40 * c.R + 2 * c.K := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := (Finset.mem_filter.mp hw).2
    linarith [(hB1b_p b hb).1, hdist_ge_g' w b]
  have hN₃_g : ∀ w ∈ N₃, 160 * c.R - 2 * c.K ≤ g w := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := (Finset.mem_filter.mp hw).2
    linarith [(hB3b_p b hb).1, hdist_ge_g w b]
  have hQ_len_ge2 : 2 ≤ Q.length := by
    by_contra hlt
    have hdiff : g q_e - g q_s ≤ 2 * c.K := by
      cases Q with
      | nil => simp; linarith
      | cons h1 q1 =>
        cases q1 with
        | nil =>
          have := hg_edge _ _ h1
          have := (le_abs_self _).trans (by rwa [abs_sub_comm] : |g _ - g _| ≤ 2 * c.r)
          linarith [c.eMax_lt_K]
        | cons _ _ => simp at hlt
    linarith [hN₁_g q_s hqs_N₁, hN₃_g q_e hqe_N₃]
  obtain ⟨Qint, _, hQint_sub, hQint_mem⟩ :=
    walk_subwalk_len Q (i := 1) (j := Q.length - 1) (by omega) (by omega)
  let K₂ : Finset (Fin c.n) := Qint.support.toFinset
  have hK₂_conn : (c.Γ.induce {w | w ∈ K₂}).Connected := walk_support_connected Qint
  have hq1_K₂ : walkVertex Q 1 (by omega) ∈ K₂ := List.mem_toFinset.mpr (by simp)
  have hqL1_K₂ : walkVertex Q (Q.length - 1) (by omega) ∈ K₂ := List.mem_toFinset.mpr (by simp)
  have hK₂_H' : K₂ ⊆ H' := by
    intro w hw
    obtain ⟨t, ht, _, _, rfl⟩ := hQint_sub w (List.mem_toFinset.mp hw)
    exact hQ_H' _ (walkVertex_mem_support Q t ht)
  have hK₂_sep_B1b : ∀ w ∈ K₂, ∀ b ∈ B1b, 2 * c.K < vertexDist c.Γ c.ℓ w b := by
    intro w hw b hb
    obtain ⟨t, ht, ht1, _, rfl⟩ := hQint_sub w (List.mem_toFinset.mp hw)
    have hnot := hQ_noN₁ t ht (by omega)
    by_contra hle; push Not at hle
    exact hnot (Finset.mem_filter.mpr ⟨hQ_H' _ (walkVertex_mem_support Q t ht), b, hb, hle⟩)
  have hK₂_sep_B3b : ∀ w ∈ K₂, ∀ b ∈ B3b, 2 * c.K < vertexDist c.Γ c.ℓ w b := by
    intro w hw b hb
    obtain ⟨t, ht, _, ht2, rfl⟩ := hQint_sub w (List.mem_toFinset.mp hw)
    have hnot := hQ_noN₃ t ht (by omega)
    by_contra hle; push Not at hle
    exact hnot (Finset.mem_filter.mpr ⟨hQ_H' _ (walkVertex_mem_support Q t ht), b, hb, hle⟩)
  -- Build `E₁₂` (between `B1b` and `K₂`) and `E₂₃` (between `K₂` and `B3b`).
  obtain ⟨b₁_q, hb₁_q, hqs_b1⟩ := (Finset.mem_filter.mp hqs_N₁).2
  obtain ⟨W12_raw, _, hW12_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn b₁_q q_s)
  have hadj_qs : c.Γ.Adj q_s (walkVertex Q 1 (by omega)) := by
    have h := walkVertex_adj Q 0 (by omega)
    rwa [walkVertex_zero] at h
  have hsep_B1_K2 : ∀ u ∈ B1b, ∀ v ∈ K₂, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    rw [vertexDist_symm c.Γ c.ℓ u v]; linarith [hK₂_sep_B1b v hv u hu]
  obtain ⟨E₁₂, hE12_ne, hE12_conn, hE12_sub, hE12_d1, hE12_d2, hE12_a1, hE12_a2⟩ :=
    walk_trim_between (c.no_edge_of_sep hsep_B1_K2).1 (c.no_edge_of_sep hsep_B1_K2).2
      (W12_raw.append (SimpleGraph.Walk.cons hadj_qs SimpleGraph.Walk.nil)) hb₁_q hq1_K₂
  have hE12_p : ∀ w ∈ E₁₂, vertexDist c.Γ c.ℓ w q_s ≤ 2 * c.K ∧
      c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      g w ≤ 40 * c.R + 4 * c.K ∧ ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u := by
    intro w hw
    have hw_app := List.mem_toFinset.mp (hE12_sub hw)
    rw [SimpleGraph.Walk.support_append] at hw_app
    have hw_W12 : w ∈ W12_raw.support := by
      rcases List.mem_append.mp hw_app with h1 | h2
      · exact h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact False.elim (Finset.disjoint_right.mp hE12_d2 hw (h2 ▸ hq1_K₂))
    have hsp := shortest_walk_split c.Γ c.hℓ W12_raw hW12_len hw_W12
    have hdwq : vertexDist c.Γ c.ℓ w q_s ≤ 2 * c.K := by
      rw [vertexDist_symm c.Γ c.ℓ q_s b₁_q] at hqs_b1
      have hnn := vertexDist_nonneg c.Γ c.hℓ b₁_q w
      linarith [hsp.2.2]
    have hqs_A₂ : q_s ∈ c.A₂ := hH'_sub (Finset.mem_filter.mp hqs_N₁).1
    refine ⟨hdwq, by linarith [(c.A₂_bounds hqs_A₂).1, c.dist_ge_depth_diff w q_s],
      by linarith [hN₁_g q_s hqs_N₁, hdist_ge_g' w q_s], fun u hu => ?_⟩
    have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn q_s w) (c.hconn w u)
    rw [vertexDist_symm c.Γ c.ℓ q_s w] at htri
    linarith [c.dist_A₂_U₂ hqs_A₂ hu]
  obtain ⟨b₃_q, hb₃_q, hqe_b3⟩ := (Finset.mem_filter.mp hqe_N₃).2
  obtain ⟨W23_raw, _, hW23_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn q_e b₃_q)
  have hadj_qe : c.Γ.Adj (walkVertex Q (Q.length - 1) (by omega)) q_e := by
    have h := walkVertex_adj Q (Q.length - 1) (by omega)
    have hveq : walkVertex Q (Q.length - 1 + 1) (by omega) = q_e :=
      (walkVertex_congr Q (by omega) le_rfl (by omega)).trans (walkVertex_length Q)
    rwa [hveq] at h
  have hsep_K2_B3 : ∀ u ∈ K₂, ∀ v ∈ B3b, c.K < vertexDist c.Γ c.ℓ u v := fun u hu v hv => by
    linarith [hK₂_sep_B3b u hu v hv]
  obtain ⟨E₂₃, hE23_ne, hE23_conn, hE23_sub, hE23_d2, hE23_d3, hE23_a2, hE23_a3⟩ :=
    walk_trim_between (c.no_edge_of_sep hsep_K2_B3).1 (c.no_edge_of_sep hsep_K2_B3).2
      (SimpleGraph.Walk.cons hadj_qe W23_raw) hqL1_K₂ hb₃_q
  have hE23_p : ∀ w ∈ E₂₃, vertexDist c.Γ c.ℓ w q_e ≤ 2 * c.K ∧
      c.L₁ - 2 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
      160 * c.R - 4 * c.K ≤ g w ∧ ∀ u ∈ c.U₂, 98 * c.K ≤ vertexDist c.Γ c.ℓ w u := by
    intro w hw
    have hw_cons := List.mem_toFinset.mp (hE23_sub hw)
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw_cons
    have hw_W23 : w ∈ W23_raw.support :=
      hw_cons.resolve_left (fun h => Finset.disjoint_right.mp hE23_d2 hw (h ▸ hqL1_K₂))
    have hsp := shortest_walk_split c.Γ c.hℓ W23_raw hW23_len hw_W23
    have hdwq : vertexDist c.Γ c.ℓ w q_e ≤ 2 * c.K := by
      rw [vertexDist_symm c.Γ c.ℓ w q_e]
      have hnn := vertexDist_nonneg c.Γ c.hℓ w b₃_q
      linarith [hsp.2.2]
    have hqe_A₂ : q_e ∈ c.A₂ := hH'_sub (Finset.mem_filter.mp hqe_N₃).1
    refine ⟨hdwq, by linarith [(c.A₂_bounds hqe_A₂).1, c.dist_ge_depth_diff w q_e],
      by linarith [hN₃_g q_e hqe_N₃, hdist_ge_g w q_e], fun u hu => ?_⟩
    have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn q_e w) (c.hconn w u)
    rw [vertexDist_symm c.Γ c.ℓ q_e w] at htri
    linarith [c.dist_A₂_U₂ hqe_A₂ hu]
  -- Step 3: Pick `x₂ ∈ K₂` with `99 * R ≤ g x₂ ≤ 101 * R`, and extract its Type-2 `P*(x₂)` & `H_top(x₂)`.
  have hq1_g : g (walkVertex Q 1 (by omega)) ≤ 99 * c.R := by
    have h1 := hg_edge _ _ hadj_qs
    have h2 : g (walkVertex Q 1 (by omega)) - g q_s ≤ 2 * c.r :=
      (le_abs_self _).trans (by rwa [abs_sub_comm])
    linarith [hN₁_g q_s hqs_N₁, c.eMax_lt_K]
  have hqL1_g : 99 * c.R ≤ g (walkVertex Q (Q.length - 1) (by omega)) := by
    have h1 := hg_edge _ _ hadj_qe
    have h2 : g q_e - g (walkVertex Q (Q.length - 1) (by omega)) ≤ 2 * c.r :=
      (le_abs_self _).trans (by rwa [abs_sub_comm])
    linarith [hN₃_g q_e hqe_N₃, c.eMax_lt_K]
  obtain ⟨xm, hxm_sup, hxm_lo, hxm_hi⟩ :=
    walk_discrete_ivt (by linarith [c.hr] : (0 : ℝ) ≤ 2 * c.r) hg_edge Qint (99 * c.R) hq1_g hqL1_g
  have hxm_K₂ : xm ∈ K₂ := List.mem_toFinset.mpr hxm_sup
  obtain ⟨Pxm, Htop_xm, _, vmxm, _, hxm_Px, _, _, hvmxm_Px, hPx_conn, hPx_p,
    hHx_ne, hHx_conn, hHx_d1, hHx_dP, hHx_a1, hHx_aP, hHx_p, _, _⟩ :=
    c.type2_decomp (hH'_sub (hK₂_H' hxm_K₂)) (hH'_t2 xm (hK₂_H' hxm_K₂))
  have hPx_g : ∀ w ∈ Pxm, 98 * c.R ≤ g w ∧ g w ≤ 102 * c.R := fun w hw => by
    have hwx := (hPx_p w hw).2
    have h1 := hdist_ge_g w xm
    have h2 := hdist_ge_g' w xm
    exact ⟨by linarith [c.eMax_lt_K], by linarith [c.eMax_lt_K]⟩
  have hHu_g : ∀ w ∈ Htop_u₀, g w ≤ 2 * c.R := fun w hw => by
    have h1 := hdist_ge_g' w u₀; linarith [(hHu_p w hw).2.2]
  have hHx_g : ∀ w ∈ Htop_xm, 98 * c.R ≤ g w ∧ g w ≤ 102 * c.R := fun w hw => by
    have h1 := hdist_ge_g w xm; have h2 := hdist_ge_g' w xm
    exact ⟨by linarith [(hHx_p w hw).2.2, c.eMax_lt_K], by linarith [(hHx_p w hw).2.2, c.eMax_lt_K]⟩
  have hHv_g : ∀ w ∈ Htop_v₀, 198 * c.R ≤ g w := fun w hw => by
    have h1 := hdist_ge_g w v₀; linarith [(hHv_p w hw).2.2]
  -- Step 4: Standalone Subcase 2A helper!
  have hSubcase2A : ∀ {b₁ b₃ : Fin c.n} (W : c.Γ.Walk b₁ b₃),
      b₁ ∈ B1b → b₃ ∈ B3b →
      (∀ w ∈ W.support, (∃ u ∈ c.U₂, vertexDist c.Γ c.ℓ w u ≤ 12 * c.K) ∧
        (∀ p ∈ Pxm, c.K < vertexDist c.Γ c.ℓ w p)) →
      HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
    intro b₁ b₃ W hb₁ hb₃ hW
    obtain ⟨E13, hE13_ne, hE13_conn, hE13_sub, hE13_d1, hE13_d3, hE13_a1, hE13_a3⟩ :=
      walk_trim_between (c.no_edge_of_sep hsep_B1b_B3b).1 (c.no_edge_of_sep hsep_B1b_B3b).2 W hb₁ hb₃
    have hE13_p : ∀ w ∈ E13, (∃ u ∈ c.U₂, vertexDist c.Γ c.ℓ w u ≤ 12 * c.K) ∧
        c.L₁ - 212 * c.K ≤ vertexDist c.Γ c.ℓ c.s₁ w ∧
        (∀ a ∈ c.A₂, 88 * c.K ≤ vertexDist c.Γ c.ℓ w a) ∧
        (∀ p ∈ Pxm, c.K < vertexDist c.Γ c.ℓ w p) := by
      intro w hw
      obtain ⟨⟨u, hu, hwu⟩, hnotPx⟩ := hW w (List.mem_toFinset.mp (hE13_sub hw))
      refine ⟨⟨u, hu, hwu⟩,
        by linarith [(c.C₁_depth_bounds (c.mem_U₂.mp hu).1).1, c.dist_ge_depth_diff w u],
        fun a ha => ?_, hnotPx⟩
      have htri := vertexDist_triangle c.Γ c.hℓ (c.hconn a w) (c.hconn w u)
      rw [vertexDist_symm c.Γ c.ℓ a w] at htri
      linarith [c.dist_A₂_U₂ ha hu]
    exact c.k4_case2A_assemble F₀ B1b K₂ Pxm B3b Htop_u₀ Htop_xm Htop_v₀ E₁₂ E13 E₂₃ u₀ xm v₀
      hu₀_B1b hB1b_conn hxm_K₂ hK₂_conn hxm_Px hPx_conn hv₀_B3b hB3b_conn
      hHu_ne hHu_conn hHx_ne hHx_conn hHv_ne hHv_conn hE12_ne hE12_conn hE13_ne hE13_conn hE23_ne hE23_conn
      hHu_d1 hHx_d1 hHv_d1 hE12_d1 hE12_d2 hE13_d1 hE13_d3 hE23_d2 hE23_d3
      hHu_a1 (let ⟨p, hp, b, hb, hadj⟩ := hHu_aP; ⟨p, Finset.mem_union_right X₁ hp, b, hb, hadj⟩)
      hHx_a1 hHx_aP
      hHv_a1 (let ⟨p, hp, b, hb, hadj⟩ := hHv_aP; ⟨p, Finset.mem_union_right X₃ hp, b, hb, hadj⟩)
      hE12_a1 hE12_a2 hE13_a1 hE13_a3 hE23_a2 hE23_a3
      hB1b_p hB3b_p (fun w hw => hH'_sub (hK₂_H' hw)) hsep_B1_K2 hsep_K2_B3
      (fun w hw => ⟨(hPx_p w hw).1, (hPx_g w hw).1, (hPx_g w hw).2⟩)
      (fun w hw => ⟨(hHu_p w hw).2.1, hHu_g w hw⟩)
      (fun w hw => ⟨(hHx_p w hw).2.1, (hHx_g w hw).1, (hHx_g w hw).2⟩)
      (fun w hw => ⟨(hHv_p w hw).2.1, hHv_g w hw⟩)
      (fun w hw => ⟨(hE12_p w hw).2.1, (hE12_p w hw).2.2.1, (hE12_p w hw).2.2.2⟩)
      (fun w hw => ⟨(hE23_p w hw).2.1, (hE23_p w hw).2.2.1, (hE23_p w hw).2.2.2⟩)
      hE13_p
  -- Step 5: Route minimum-hop walk `P₁₃` inside `U₂` from `M₁` to `M₃`.
  let M₁ : Finset (Fin c.n) := c.U₂.filter fun w => ∃ b ∈ B1b, vertexDist c.Γ c.ℓ w b ≤ 2 * c.K
  let M₃ : Finset (Fin c.n) := c.U₂.filter fun w => ∃ b ∈ B3b, vertexDist c.Γ c.ℓ w b ≤ 2 * c.K
  have hwu₀_M₁ : wu₀ ∈ M₁ := Finset.mem_filter.mpr
    ⟨hwu₀_U₂, wu₀, hwu₀_B1b, by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩
  have hwv₀_M₃ : wv₀ ∈ M₃ := Finset.mem_filter.mpr
    ⟨hwv₀_U₂, wv₀, hwv₀_B3b, by rw [vertexDist_self c.Γ c.hℓ]; linarith⟩
  obtain ⟨pU₂, hpU₂_sub⟩ := exists_walk_in_connected c.U₂_connected hwu₀_U₂ hwv₀_U₂
  obtain ⟨y_s, y_e, P₁₃, hys_M₁, hye_M₃, _, hP13_U₂, hP13_noM₁, hP13_noM₃⟩ :=
    exists_minHop_subWalk_between pU₂ hpU₂_sub hwu₀_M₁ hwv₀_M₃
  have hM₁_g : ∀ w ∈ M₁, g w ≤ 40 * c.R + 2 * c.K := fun w hw => by
    obtain ⟨b, hb, hwb⟩ := (Finset.mem_filter.mp hw).2
    linarith [(hB1b_p b hb).1, hdist_ge_g' w b]
  have hM₃_g : ∀ w ∈ M₃, 160 * c.R - 2 * c.K ≤ g w := fun w hw => by
    obtain ⟨b, hb, hwb⟩ := (Finset.mem_filter.mp hw).2
    linarith [(hB3b_p b hb).1, hdist_ge_g w b]
  have hP13_len_ge2 : 2 ≤ P₁₃.length := by
    by_contra hlt
    have hdiff : g y_e - g y_s ≤ 2 * c.K := by
      cases P₁₃ with
      | nil => simp; linarith
      | cons h1 q1 =>
        cases q1 with
        | nil =>
          have := hg_edge _ _ h1
          have := (le_abs_self _).trans (by rwa [abs_sub_comm] : |g _ - g _| ≤ 2 * c.r)
          linarith [c.eMax_lt_K]
        | cons _ _ => simp at hlt
    linarith [hM₁_g y_s hys_M₁, hM₃_g y_e hye_M₃]
  obtain ⟨b₁_y, hb₁_y, hys_b1⟩ := (Finset.mem_filter.mp hys_M₁).2
  obtain ⟨W₀, _, hW0_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn b₁_y y_s)
  obtain ⟨b₃_y, hb₃_y, hye_b3⟩ := (Finset.mem_filter.mp hye_M₃).2
  obtain ⟨W_M, _, hWM_len⟩ := exists_shortest_walk c.Γ c.hℓ (c.hconn y_e b₃_y)
  have hW0_p : ∀ w ∈ W₀.support, vertexDist c.Γ c.ℓ w y_s ≤ 2 * c.K ∧
      g w ≤ 40 * c.R + 2 * c.K := fun w hw => by
    have hsp := shortest_walk_split c.Γ c.hℓ W₀ hW0_len hw
    rw [vertexDist_symm c.Γ c.ℓ y_s b₁_y] at hys_b1
    have hnn1 := vertexDist_nonneg c.Γ c.hℓ b₁_y w
    have hnn2 := vertexDist_nonneg c.Γ c.hℓ w y_s
    have hwb1 : vertexDist c.Γ c.ℓ b₁_y w ≤ 2 * c.K := by linarith [hsp.2.2]
    exact ⟨by linarith [hsp.2.2], by linarith [(hB1b_p b₁_y hb₁_y).1, hdist_ge_g b₁_y w]⟩
  have hWM_p : ∀ w ∈ W_M.support, vertexDist c.Γ c.ℓ w y_e ≤ 2 * c.K ∧
      160 * c.R - 2 * c.K ≤ g w := fun w hw => by
    have hsp := shortest_walk_split c.Γ c.hℓ W_M hWM_len hw
    have hnn1 := vertexDist_nonneg c.Γ c.hℓ y_e w
    have hnn2 := vertexDist_nonneg c.Γ c.hℓ w b₃_y
    have hwy : vertexDist c.Γ c.ℓ w y_e ≤ 2 * c.K := by
      rw [vertexDist_symm c.Γ c.ℓ w y_e]; linarith [hsp.2.2]
    have hwb3 : vertexDist c.Γ c.ℓ w b₃_y ≤ 2 * c.K := by linarith [hsp.2.2]
    exact ⟨hwy, by linarith [(hB3b_p b₃_y hb₃_y).1, hdist_ge_g w b₃_y]⟩
  -- Step 6: Invoke `k4_case2_route_induction`!
  exact c.k4_case2_route_induction F₀ B1b K₂ Pxm B3b E₁₂ E₂₃
    u₀ xm v₀ vmu₀ vmv₀ b₁_y b₃_y y_s y_e Hw_u₀ Hw_v₀ P₁₃ W₀ W_M
    hu₀_B1b hvmu₀_B1b hb₁_y hB1b_conn hxm_K₂ hK₂_conn hxm_Px hPx_conn
    hv₀_B3b hvmv₀_B3b hb₃_y hB3b_conn hE12_ne hE12_conn hE23_ne hE23_conn
    hE12_d1 hE12_d2 hE23_d2 hE23_d3 hE12_a1 hE12_a2 hE23_a2 hE23_a3
    hu₀_g hv₀_g (fun w hw => (hB1b_p w hw).1) (fun w hw => (hB3b_p w hw).1)
    (fun w hw => hH'_sub (hK₂_H' hw)) hsep_B1_K2 hsep_B1b_B3b hsep_K2_B3
    (fun w hw => ⟨(hPx_p w hw).1, (hPx_g w hw).1, (hPx_g w hw).2⟩)
    (fun w hw => ⟨(hE12_p w hw).2.1, (hE12_p w hw).2.2.1, (hE12_p w hw).2.2.2⟩)
    (fun w hw => ⟨(hE23_p w hw).2.1, (hE23_p w hw).2.2.1, (hE23_p w hw).2.2.2⟩)
    hHwu_pre hHwu_near hHwv_pre hHwv_near
    (Finset.mem_filter.mp hys_M₁).1 (Finset.mem_filter.mp hye_M₃).1
    hys_b1 hye_b3 (hM₁_g y_s hys_M₁) (hM₃_g y_e hye_M₃) hP13_U₂
    (fun i hi hip b₁ hb₁ => by
      by_contra hle; push Not at hle
      exact hP13_noM₁ i hi hip (Finset.mem_filter.mpr ⟨hP13_U₂ _ (walkVertex_mem_support P₁₃ i hi), b₁, hb₁, hle⟩))
    (fun i hi hilt b₃ hb₃ => by
      by_contra hle; push Not at hle
      exact hP13_noM₃ i hi hilt (Finset.mem_filter.mpr ⟨hP13_U₂ _ (walkVertex_mem_support P₁₃ i hi), b₃, hb₃, hle⟩))
    hW0_p hWM_p hSubcase2A

/-- Extract the ball-truncated component `H ⊆ A₂ ∩ {f ≤ 1000 * R}` containing `p_start`
and a far vertex `h_far ∈ H` with `999 * R < f h_far`. -/
private theorem exists_truncated_comp_H (c : K4Ctx) :
    ∃ (H : Finset (Fin c.n)) (h_far : Fin c.n),
      H ⊆ c.A₂ ∧ (c.Γ.induce {w | w ∈ H}).Connected ∧
      (∀ w ∈ H, vertexDist c.Γ c.ℓ c.p_start w ≤ 1000 * c.R) ∧
      c.p_start ∈ H ∧ h_far ∈ H ∧ 999 * c.R < vertexDist c.Γ c.ℓ c.p_start h_far := by
  classical
  have hR := c.R_eq_K
  let f (w : Fin c.n) : ℝ := vertexDist c.Γ c.ℓ c.p_start w
  have hf_lip : ∀ a b : Fin c.n, c.Γ.Adj a b → |f a - f b| ≤ 2 * c.r := by
    intro a b hab
    have h1 := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a) (c.hconn a b)
    have h2 := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start b) (c.hconn b a)
    rw [vertexDist_symm c.Γ c.ℓ b a] at h2
    have hed := (vertexDist_le_adj c.Γ c.hℓ hab).trans (c.hedge a b hab)
    rw [abs_le]; constructor <;> dsimp only [f] <;> linarith
  have hp_start_S : c.p_start ∈ c.A₂.filter (fun w => f w ≤ 1000 * c.R) :=
    Finset.mem_filter.mpr ⟨c.hp_start, by simp [f, vertexDist_self c.Γ c.hℓ]; linarith [c.R_pos]⟩
  let H : Finset (Fin c.n) := subsetComp c.Γ (c.A₂.filter fun w => f w ≤ 1000 * c.R) c.p_start
  obtain ⟨pA₂, hpA₂_sub⟩ := exists_walk_in_connected (subsetComp_connected c.Γ c.hx₂) c.hp_start c.hp_end
  let Jset : Finset ℕ := (Finset.range (pA₂.length + 1)).filter fun t =>
    ∃ ht : t ≤ pA₂.length, 1000 * c.R < f (walkVertex pA₂ t ht)
  have hJne : Jset.Nonempty := ⟨pA₂.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), le_rfl, by rw [walkVertex_length]; dsimp only [f]; linarith [c.far_in_R, c.R_pos]⟩⟩
  let j := Jset.min' hJne
  obtain ⟨hj_le, hj_gt⟩ := (Finset.mem_filter.mp (Finset.min'_mem Jset hJne)).2
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hveq : walkVertex pA₂ j hj_le = c.p_start :=
      (walkVertex_congr pA₂ hj_le (Nat.zero_le _) hj0).trans (walkVertex_zero pA₂)
    rw [hveq] at hj_gt
    simp only [f, vertexDist_self c.Γ c.hℓ] at hj_gt
    linarith [c.R_pos]
  obtain ⟨rpre, _, hrpre_sub, _⟩ := walk_subwalk_len pA₂ (Nat.zero_le (j - 1)) (by omega)
  have hrpre_in : ∀ w ∈ rpre.support, w ∈ c.A₂.filter (fun z => f z ≤ 1000 * c.R) := by
    intro w hw
    obtain ⟨t, ht, _, ht2, rfl⟩ := hrpre_sub w hw
    refine Finset.mem_filter.mpr ⟨hpA₂_sub _ (walkVertex_mem_support pA₂ t ht), ?_⟩
    by_contra hgt; push Not at hgt
    have hmem : t ∈ Jset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hgt⟩
    have := Finset.min'_le Jset t hmem
    omega
  have hmemH : walkVertex pA₂ (j - 1) (by omega) ∈ H :=
    walk_mem_subsetComp c.Γ (rpre.copy (walkVertex_zero pA₂) rfl) (mem_subsetComp_self c.Γ hp_start_S)
      (fun w hw => hrpre_in w (by simpa [SimpleGraph.Walk.support_copy] using hw))
  have hadj := walkVertex_adj pA₂ (j - 1) (by omega)
  rw [walkVertex_congr pA₂ (i := j - 1 + 1) (j := j) (by omega) hj_le (by omega)] at hadj
  have hdiff := hf_lip _ _ hadj
  have hstep : f (walkVertex pA₂ j hj_le) - f (walkVertex pA₂ (j - 1) (by omega)) ≤ 2 * c.r :=
    (le_abs_self _).trans (by rwa [abs_sub_comm])
  have hgt_far : 999 * c.R < vertexDist c.Γ c.ℓ c.p_start (walkVertex pA₂ (j - 1) (by omega)) := by
    dsimp only [f] at hstep hj_gt
    linarith [c.eMax_lt_K, c.K_pos]
  exact ⟨H, walkVertex pA₂ (j - 1) (by omega),
    fun w hw => (Finset.mem_filter.mp (subsetComp_subset c.Γ _ c.p_start hw)).1,
    subsetComp_connected c.Γ hp_start_S,
    fun w hw => (Finset.mem_filter.mp (subsetComp_subset c.Γ _ c.p_start hw)).2,
    mem_subsetComp_self c.Γ hp_start_S, hmemH, hgt_far⟩

/-- Combine Case 1 and Case 2: any `K4Ctx` yields a `K`-fat `K_4`-minor! -/
theorem hasKFatK4Minor (c : K4Ctx) : HasKFatCliqueMinor c.Γ c.ℓ 4 c.K := by
  classical
  have hR := c.R_eq_K
  let f (w : Fin c.n) : ℝ := vertexDist c.Γ c.ℓ c.p_start w
  have hf_lip : ∀ a b : Fin c.n, c.Γ.Adj a b → |f a - f b| ≤ 2 * c.r := by
    intro a b hab
    have h1 := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start a) (c.hconn a b)
    have h2 := vertexDist_triangle c.Γ c.hℓ (c.hconn c.p_start b) (c.hconn b a)
    rw [vertexDist_symm c.Γ c.ℓ b a] at h2
    have hed := (vertexDist_le_adj c.Γ c.hℓ hab).trans (c.hedge a b hab)
    rw [abs_le]; constructor <;> dsimp only [f] <;> linarith
  obtain ⟨H, h_far, hH_sub, hH_conn, hH_f, hp_start_H, hfar_H, hfar_gt⟩ := c.exists_truncated_comp_H
  by_cases hc1 : (∃ a₀ ∈ H, c.IsType1 a₀ ∧ f a₀ ≤ 250 * c.R) ∧
      (∃ b₀ ∈ H, c.IsType1 b₀ ∧ 450 * c.R ≤ f b₀ ∧ f b₀ ≤ 700 * c.R)
  · obtain ⟨⟨a₀, ha₀, ha₀1, ha₀f⟩, ⟨b₀, hb₀, hb₀1, hb₀f, _⟩⟩ := hc1
    exact c.k4_case1_hasKFatMinor H hH_sub hH_conn hH_f ha₀ hb₀ ha₀1 hb₀1 ha₀f hb₀f
  · have hband_t2 : ∃ F₀ : ℝ, 0 ≤ F₀ ∧ F₀ + 200 * c.R < 999 * c.R ∧
        ∀ w ∈ H, F₀ ≤ f w → f w ≤ F₀ + 200 * c.R → ¬ c.IsType1 w := by
      rw [not_and_or] at hc1
      rcases hc1 with hno1 | hno2
      · push Not at hno1
        refine ⟨0, le_rfl, by linarith [c.R_pos], fun w hw _ hhi ht1 => ?_⟩
        linarith [hno1 w hw ht1, c.R_pos]
      · push Not at hno2
        refine ⟨450 * c.R, by linarith [c.R_pos], by linarith [c.R_pos], fun w hw hlo hhi ht1 => ?_⟩
        linarith [hno2 w hw ht1 hlo, c.R_pos]
    obtain ⟨F₀, hF₀_nn, hF₀_hi, hall_t2⟩ := hband_t2
    obtain ⟨pH, hpH_sub⟩ := exists_walk_in_connected hH_conn hp_start_H hfar_H
    obtain ⟨u₀, v₀, p', hp'_p, ⟨hu₀_lo, hu₀_hi⟩, ⟨hv₀_lo, hv₀_hi⟩⟩ :=
      walk_extract_band (by linarith [c.hr] : (0 : ℝ) ≤ 2 * c.r) hf_lip
        (lo := F₀) (hi := F₀ + 200 * c.R) (by linarith [c.eMax_lt_K]) pH hpH_sub
        (by simp [f, vertexDist_self c.Γ c.hℓ]; exact hF₀_nn) (by linarith)
    let Band : Finset (Fin c.n) := H.filter fun w => F₀ ≤ f w ∧ f w ≤ F₀ + 200 * c.R
    have hu₀_Band : u₀ ∈ Band := Finset.mem_filter.mpr ⟨(hp'_p u₀ (by simp)).1, hu₀_lo, by linarith [c.eMax_lt_K]⟩
    have hv₀_H' : v₀ ∈ subsetComp c.Γ Band u₀ :=
      walk_mem_subsetComp c.Γ p' (mem_subsetComp_self c.Γ hu₀_Band)
        (fun w hw => Finset.mem_filter.mpr (hp'_p w hw))
    have hH'_sub_Band : ∀ w ∈ subsetComp c.Γ Band u₀, w ∈ H ∧ F₀ ≤ f w ∧ f w ≤ F₀ + 200 * c.R :=
      fun w hw => Finset.mem_filter.mp (subsetComp_subset c.Γ Band u₀ hw)
    exact c.k4_case2_hasKFatMinor F₀ (subsetComp c.Γ Band u₀)
      (fun w hw => hH_sub (hH'_sub_Band w hw).1)
      (subsetComp_connected c.Γ hu₀_Band)
      (fun w hw => hall_t2 w (hH'_sub_Band w hw).1 (hH'_sub_Band w hw).2.1 (hH'_sub_Band w hw).2.2)
      (fun w hw => ⟨by linarith [(hH'_sub_Band w hw).2.1], by linarith [(hH'_sub_Band w hw).2.2]⟩)
      (mem_subsetComp_self c.Γ hu₀_Band) hv₀_H'
      (by linarith [c.eMax_lt_K]) (by linarith [c.eMax_lt_K])

end K4Ctx

/-! ### 4.4 Weak Diameter `≤ 60000000 * r` for `(3 * r)`-Fat-`K_4`-Minor-Free Graphs -/

theorem kFatK4MinorFree_twoRound_diam_le {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (hconn : Γ.Connected) {r : ℝ} (hr : 0 < r)
    (hedge : ∀ a b : Fin n, Γ.Adj a b → (ℓ a + ℓ b) / 2 ≤ 2 * r)
    (hfree : IsKFatCliqueMinorFree Γ ℓ 4 (3 * r))
    (s₁ : Fin n) {A₂ : Finset (Fin n)} (hspec : TwoRoundSpec Γ ℓ s₁ r A₂)
    {u v : Fin n} (hu : u ∈ A₂) (hv : v ∈ A₂) :
    vertexDist Γ ℓ u v ≤ 60000000 * r := by
  by_contra hgt
  push Not at hgt
  obtain ⟨k, s₂, hs₂, m, x₂, hx₂, hA₂⟩ := hspec
  rw [hA₂] at hu hv
  let ctx : K4Ctx :=
    { n := n, Γ := Γ, ℓ := ℓ, hℓ := hℓ, hconn := hconn, r := r, hr := hr, hedge := hedge,
      s₁ := s₁, k := k, s₂ := s₂, hs₂ := hs₂, m := m, x₂ := x₂, hx₂ := hx₂,
      p_start := u, p_end := v, hp_start := hu, hp_end := hv, hfar := hgt }
  exact hfree ctx.hasKFatK4Minor

/-! ## Section 5: Main Exported `K_4` Sparse-Cover Theorems (`σ = 60000000`, `τ = 4`) -/

/-- **Theorem 2A (`kFatK4MinorFree_sparseCover`)**:
if every light connected induced component of `(Γ, ℓ)` (where `ℓ ≤ 2 * (Δ / 60000000)`) is
`(3 * (Δ / 60000000))`-fat-`K_4`-minor-free, then `(Γ, ℓ)` admits a weak-diameter
`(60000000, 4)`-sparse cover at scale `Δ > 0` (matching `PaddedTaRounding.HasSparseCover` verbatim). -/
theorem kFatK4MinorFree_sparseCover {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {Δ : ℝ} (hΔ : 0 < Δ)
    (hfat : ∀ (k : ℕ) (ι : Fin k ↪ Fin n),
      (∀ i : Fin k, ℓ (ι i) ≤ 2 * (Δ / 60000000)) →
      IsKFatCliqueMinorFree (Γ.comap ι) (ℓ ∘ ι) 4 (3 * (Δ / 60000000))) :
    ∃ (m : ℕ) (C : Fin m → Finset (Fin n)),
      (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
      (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
        Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / 60000000 → u ∈ C i) ∧
      (∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ C i)).card ≤ 4) := by
  refine sparseCover_of_light_components Γ hℓ hΔ.le (by norm_num : (0 : ℝ) < 60000000)
    (by omega : 1 ≤ 4) ?_
  dsimp only
  intro C x₀ hx₀ hC_eq k ι hι_mem hι_surj
  set r : ℝ := Δ / 60000000
  have hr : 0 < r := by positivity
  have hlight : ∀ i : Fin k, ℓ (ι i) ≤ 2 * r := fun i =>
    (Finset.mem_filter.mp (subsetComp_subset Γ _ x₀ (hC_eq ▸ hι_mem i))).2
  have hconnC : (Γ.comap ι).Connected := by
    have hcomp_conn : (Γ.induce {w : Fin n | w ∈ C}).Connected := hC_eq ▸ subsetComp_connected Γ hx₀
    obtain ⟨i₀, hi₀⟩ := hι_surj x₀ (hC_eq ▸ mem_subsetComp_self Γ hx₀)
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨i₀⟩
    obtain ⟨p⟩ := hcomp_conn ⟨ι a, hι_mem a⟩ ⟨ι b, hι_mem b⟩
    have hpull : ∀ {x y : {w : Fin n // w ∈ C}}
        (q : (Γ.induce {w : Fin n | w ∈ C}).Walk x y)
        (a' b' : Fin k), ι a' = x.1 → ι b' = y.1 → (Γ.comap ι).Reachable a' b' := by
      intro x y q
      induction q with
      | nil =>
        intro a' b' ha hb
        have : a' = b' := ι.injective (ha.trans hb.symm)
        subst this; exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ _ hstep _ ih =>
        intro a' b' ha hb
        obtain ⟨c', hc'⟩ := hι_surj x₂.1 x₂.2
        have hadj : (Γ.comap ι).Adj a' c' := by
          change Γ.Adj (ι a') (ι c')
          rw [ha, hc']; exact hstep
        exact hadj.reachable.trans (ih c' b' hc' hb)
    exact hpull p a b rfl rfl
  obtain ⟨i₀, _⟩ := hι_surj x₀ (hC_eq ▸ mem_subsetComp_self Γ hx₀)
  obtain ⟨m, F, hF_spec, hF_cov, hF_ov⟩ :=
    twoRoundStrips_cover_and_overlap (Γ.comap ι) (fun i => hℓ (ι i)) hconnC i₀ hr
  have hfreeC := hfat k ι hlight
  have hedgeC : ∀ a b : Fin k, (Γ.comap ι).Adj a b → (ℓ (ι a) + ℓ (ι b)) / 2 ≤ 2 * r := by
    intro a b _; linarith [hlight a, hlight b]
  refine ⟨m, F, ?_, ?_, hF_ov⟩
  · intro i u hu v hv
    have hd := kFatK4MinorFree_twoRound_diam_le (Γ.comap ι) (fun j => hℓ (ι j)) hconnC hr hedgeC
      hfreeC i₀ (hF_spec i) hu hv
    refine ⟨hconnC u v, ?_⟩
    have hD : 60000000 * r = Δ := by simp [r]; ring
    change vertexDist (Γ.comap ι) (ℓ ∘ ι) u v ≤ 60000000 * r at hd
    linarith
  · intro v
    obtain ⟨i, hi⟩ := hF_cov v
    exact ⟨i, fun u _ hd => hi u hd⟩

/-- **Theorem 2B (`k4SubdivInducedMinorFree_sparseCover`)**:
every `K_4^{(1)}`-induced-minor-free graph `Γ` admits a weak-diameter `(60000000, 4)`-sparse cover
for every vertex-length function `ℓ ≥ 0` and scale `Δ > 0` (matching
`PaddedTaRounding.HasSparseCover` verbatim). -/
theorem k4SubdivInducedMinorFree_sparseCover {n : ℕ} (Γ : SimpleGraph (Fin n))
    (hfree : IsKSubdivInducedMinorFree 4 Γ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (m : ℕ) (C : Fin m → Finset (Fin n)),
      (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
      (∀ v : Fin n, ∃ i : Fin m, ∀ u : Fin n,
        Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / 60000000 → u ∈ C i) ∧
      (∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ C i)).card ≤ 4) := by
  refine kFatK4MinorFree_sparseCover Γ hℓ hΔ fun k ι hlight => ?_
  refine isKSubdivInducedMinorFree_to_kFatFree hfree ι hℓ fun u v _ => ?_
  have hr : 0 < Δ / 60000000 := by positivity
  linarith [hlight u, hlight v]

end Formalgo.Algorithms.DirectedSpectralCuts.Math
