import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.FracCoverToSepDecomp
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalMinorFree

set_option linter.all false

/-!
# Induced-Minor Closure (`H ⪯ K_h^{(1)}`, `G^5`, Ball-Intersection) & Random `d*`-Sphere Minor Lemma

Self-contained, zero-axiom formalization of the graph-theoretic core of `doc_f5d08f4e118e`
(Theorem 4.1(1) + Lemma 2.1(1)–(2)):

1. **Transitivity & Universal `K_h^{(1)}` Domination (`IsInducedMinorOf.trans`,
   `isInducedMinorFree_to_kSubdiv`)**:
   Every finite simple graph `H` on `Fin h` is an induced minor of `K_h^{(1)}` (`subdiv1Clique h`),
   hence every `H`-induced-minor-free graph is `K_h^{(1)}`-induced-minor-free.
2. **Unified Ball-Touch Graph Closure (`ballTouchGraph_isKSubdivInducedMinorFree`)**:
   Thickening any subset of vertices by connected balls preserves `K_h^{(1)}`-IM-freeness.
   As immediate corollaries:
   - `oddPower5_isKSubdivInducedMinorFree`: `G` `K_h^{(1)}`-IM-free `⇒` `G^5` `K_h^{(1)}`-IM-free.
   - `ballIntGraph_isKSubdivInducedMinorFree` (Lemma 2.1): for any `ℓ ≥ 0` and `ρ₀ > 0`, the
     unweighted ball-intersection graph `G_{ρ₀}` on `{v : ℓ v ≤ ρ₀}` is `K_h^{(1)}`-IM-free,
     with `B_{d_ℓ}(x, ρ₀ / 2) ⊆ N_{G_{ρ₀}}[x]` and `G_{ρ₀}.Adj x y ⇒ d_ℓ(x, y) ≤ 2 * ρ₀`.
3. **Random `d*`-Sphere Minor Lemma (`gamma_sphere_minor_bound`, Theorem 4.1(1))**:
   For every `K_h^{(1)}`-induced-minor-free graph `G` (`2 ≤ h`), integer `r ≥ 2`, and probability
   distribution `π` on `Fin n`,
   `∑ u, π u * ∑ v ∈ graphBall G u (2 * r), π v`
   `≤ 3 * 10^10 * r^2 * h^2 * max_w ∑ v ∈ graphBall G w (r + 1), π v`,
   proved via finite product-space independent vertex sampling, Bernoulli's inequality,
   `isKhMinorFree_sum_deg_le`, and direct hub-and-corridor `K_h^{(1)}` extraction.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Induced-Minor Transitivity & `H ⪯_{im} K_h^{(1)}` -/

section InducedMinorClosure

/-- Public version of constructing `IsInducedMinorOf (subdiv1Clique h) Γ` from branch sets
`B : Fin h → Finset (Fin n)` and corridor sets `E : Subdiv1Pair h → Finset (Fin n)`. -/
theorem isInducedMinorOf_subdiv1Clique_mk {h n : ℕ} {Γ : SimpleGraph (Fin n)}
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
      | inl j => simpa [parts, hx, hy] using (hBE_disj j p).symm
      | inr q =>
        have hpq : p ≠ q := fun heq => hne (by rw [hx, hy, heq])
        simpa [parts, hx, hy] using hEE_disj p q hpq
  · intro x
    cases h0 : (subdiv1Equiv h).symm x with
    | inl i =>
      dsimp only [parts]; rw [h0]; exact hB_conn i
    | inr p =>
      dsimp only [parts]; rw [h0]; exact hE_conn p
  · intro x y hxy
    have hne : (subdiv1Equiv h).symm x ≠ (subdiv1Equiv h).symm y :=
      fun heq => hxy ((subdiv1Equiv h).symm.injective heq)
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm x) ((subdiv1Equiv h).symm y) ↔ _
    cases hx : (subdiv1Equiv h).symm x with
    | inl i =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl j =>
        have hij : i ≠ j := fun heq => hne (by rw [hx, hy, heq])
        dsimp only [parts]; rw [hx, hy]
        simp only [subdiv1CliqueRaw, Sum.elim_inl, false_iff, not_exists, not_and]
        exact hBB_nadj i j hij
      | inr p =>
        dsimp only [parts]; rw [hx, hy]
        simpa [subdiv1CliqueRaw] using (hBE_adj i p).symm
    | inr p =>
      cases hy : (subdiv1Equiv h).symm y with
      | inl j =>
        dsimp only [parts]; rw [hx, hy]
        have hsym : (∃ u ∈ E p, ∃ v ∈ B j, Γ.Adj u v) ↔ (∃ u ∈ B j, ∃ v ∈ E p, Γ.Adj u v) :=
          ⟨fun ⟨u, hu, v, hv, hadj⟩ => ⟨v, hv, u, hu, hadj.symm⟩,
           fun ⟨u, hu, v, hv, hadj⟩ => ⟨v, hv, u, hu, hadj.symm⟩⟩
        simpa [subdiv1CliqueRaw, hsym] using (hBE_adj j p).symm
      | inr q =>
        have hpq : p ≠ q := fun heq => hne (by rw [hx, hy, heq])
        dsimp only [parts]; rw [hx, hy]
        simp only [subdiv1CliqueRaw, Sum.elim_inr, false_iff, not_exists, not_and]
        exact hEE_nadj p q hpq

/-- Transitivity of induced minors: `H₁ ⪯_{im} H₂` and `H₂ ⪯_{im} Γ` implies `H₁ ⪯_{im} Γ`. -/
theorem IsInducedMinorOf.trans {k₁ k₂ n : ℕ}
    {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)} {Γ : SimpleGraph (Fin n)}
    (h12 : IsInducedMinorOf H₁ H₂) (h23 : IsInducedMinorOf H₂ Γ) :
    IsInducedMinorOf H₁ Γ := by
  classical
  obtain ⟨A, hA_ne, hA_disj, hA_conn, hA_adj⟩ := h12
  obtain ⟨B, hB_ne, hB_disj, hB_conn, hB_adj⟩ := h23
  let C : Fin k₁ → Finset (Fin n) := fun x => (A x).biUnion B
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := hA_ne x
    obtain ⟨v, hv⟩ := hB_ne y
    exact ⟨v, Finset.mem_biUnion.mpr ⟨y, hy, hv⟩⟩
  · intro x₁ x₂ hx
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨y₁, hy₁, hvy₁⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨y₂, hy₂, hvy₂⟩ := Finset.mem_biUnion.mp hv2
    have hy_eq : y₁ = y₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj y₁ y₂ hne) hvy₁ hvy₂
    subst hy_eq
    exact Finset.disjoint_left.mp (hA_disj x₁ x₂ hx) hy₁ hy₂
  · intro x
    obtain ⟨y₀, hy₀⟩ := hA_ne x
    obtain ⟨v₀, hv₀⟩ := hB_ne y₀
    -- Helper: vertices inside the same `B y` (`y ∈ A x`) are reachable in `Γ[C x]`.
    have hsame_bag : ∀ (y : Fin k₂) (hy : y ∈ A x), ∀ u v : Fin n,
        (hu : u ∈ B y) → (hv : v ∈ B y) →
        (Γ.induce {w : Fin n | w ∈ C x}).Reachable
          ⟨u, Finset.mem_biUnion.mpr ⟨y, hy, hu⟩⟩
          ⟨v, Finset.mem_biUnion.mpr ⟨y, hy, hv⟩⟩ := by
      intro y hy u v hu hv
      obtain ⟨p⟩ := (hB_conn y) ⟨u, hu⟩ ⟨v, hv⟩
      have hlift : ∀ {s t : {w : Fin n // w ∈ B y}}
          (q : (Γ.induce {w : Fin n | w ∈ B y}).Walk s t),
          (Γ.induce {w : Fin n | w ∈ C x}).Reachable
            ⟨s.1, Finset.mem_biUnion.mpr ⟨y, hy, s.2⟩⟩
            ⟨t.1, Finset.mem_biUnion.mpr ⟨y, hy, t.2⟩⟩ := by
        intro s t q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons s₁ s₂ _ hstep _ ih =>
          have hstep' : (Γ.induce {w : Fin n | w ∈ C x}).Adj
              ⟨s₁.1, Finset.mem_biUnion.mpr ⟨y, hy, s₁.2⟩⟩
              ⟨s₂.1, Finset.mem_biUnion.mpr ⟨y, hy, s₂.2⟩⟩ := hstep
          exact hstep'.reachable.trans ih
      exact hlift p
    -- Lift any walk in `H₂[A x]` between `y₁, y₂ ∈ A x` to reachability in `Γ[C x]`.
    have hlift_walk : ∀ {s t : {y : Fin k₂ // y ∈ A x}}
        (q : (H₂.induce {y : Fin k₂ | y ∈ A x}).Walk s t),
        ∀ (u v : Fin n) (hu : u ∈ B s.1) (hv : v ∈ B t.1),
        (Γ.induce {w : Fin n | w ∈ C x}).Reachable
          ⟨u, Finset.mem_biUnion.mpr ⟨s.1, s.2, hu⟩⟩
          ⟨v, Finset.mem_biUnion.mpr ⟨t.1, t.2, hv⟩⟩ := by
      intro s t q
      induction q with
      | @nil s₀ =>
        intro u v hu hv
        exact hsame_bag s₀.1 s₀.2 u v hu hv
      | @cons s₁ s₂ t' hstep q' ih =>
        intro u v hu hv
        have hs12 : H₂.Adj s₁.1 s₂.1 := hstep
        obtain ⟨a, ha, b, hb, hab⟩ := (hB_adj s₁.1 s₂.1 hs12.ne).mp hs12
        have hr1 := hsame_bag s₁.1 s₁.2 u a hu ha
        have hr2 : (Γ.induce {w : Fin n | w ∈ C x}).Adj
            ⟨a, Finset.mem_biUnion.mpr ⟨s₁.1, s₁.2, ha⟩⟩
            ⟨b, Finset.mem_biUnion.mpr ⟨s₂.1, s₂.2, hb⟩⟩ := hab
        have hr3 := ih b v hb hv
        exact hr1.trans (hr2.reachable.trans hr3)
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_)
      ⟨⟨v₀, Finset.mem_biUnion.mpr ⟨y₀, hy₀, hv₀⟩⟩⟩
    obtain ⟨ya, hya, haya⟩ := Finset.mem_biUnion.mp a.2
    obtain ⟨yb, hyb, hbyb⟩ := Finset.mem_biUnion.mp b.2
    obtain ⟨p⟩ := (hA_conn x) ⟨ya, hya⟩ ⟨yb, hyb⟩
    exact hlift_walk p a.1 b.1 haya hbyb
  · intro x₁ x₂ hx
    rw [hA_adj x₁ x₂ hx]
    constructor
    · rintro ⟨y₁, hy₁, y₂, hy₂, hyadj⟩
      obtain ⟨u, hu, v, hv, huv⟩ := (hB_adj y₁ y₂ hyadj.ne).mp hyadj
      exact ⟨u, Finset.mem_biUnion.mpr ⟨y₁, hy₁, hu⟩,
             v, Finset.mem_biUnion.mpr ⟨y₂, hy₂, hv⟩, huv⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      obtain ⟨y₁, hy₁, huy₁⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨y₂, hy₂, hvy₂⟩ := Finset.mem_biUnion.mp hv
      have hyne : y₁ ≠ y₂ := fun heq =>
        Finset.disjoint_left.mp (hA_disj x₁ x₂ hx) hy₁ (heq ▸ hy₂)
      exact ⟨y₁, hy₁, y₂, hy₂, (hB_adj y₁ y₂ hyne).mpr ⟨u, huy₁, v, hvy₂, huv⟩⟩

/-- Every simple graph `H` on `Fin h` is an induced minor of the 1-subdivision `K_h^{(1)}`. -/
theorem H_isInducedMinorOf_subdiv1Clique {h : ℕ} (H : SimpleGraph (Fin h)) :
    IsInducedMinorOf H (subdiv1Clique h) := by
  classical
  let e := subdiv1Equiv h
  let B : Fin h → Finset (Fin (subdiv1Card h)) := fun i =>
    insert (e (Sum.inl i))
      ((Finset.univ.filter fun p : Subdiv1Pair h => p.1.1 = i ∧ H.Adj p.1.1 p.1.2).image
        fun p => e (Sum.inr p))
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨e (Sum.inl i), Finset.mem_insert_self _ _⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_insert.mp hvi with rfl | hvi'
    · rcases Finset.mem_insert.mp hvj with h1 | hvj'
      · have := e.injective h1; injection this with h'; exact hij h'
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hvj'
        have := e.injective hp; cases this
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvi'
      rcases Finset.mem_insert.mp hvj with h1 | hvj'
      · have := e.injective h1; cases this
      · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hvj'
        have hpq : q = p := by
          have := e.injective hqp; injection this
        subst hpq
        have h1 := (Finset.mem_filter.mp hp).2.1
        have h2 := (Finset.mem_filter.mp hq).2.1
        exact hij (h1.symm.trans h2)
  · intro i
    have hcenter : e (Sum.inl i) ∈ B i := Finset.mem_insert_self _ _
    have hreach_center : ∀ a : {v : Fin (subdiv1Card h) // v ∈ B i},
        ((subdiv1Clique h).induce {v | v ∈ B i}).Reachable ⟨e (Sum.inl i), hcenter⟩ a := by
      intro a
      rcases Finset.mem_insert.mp a.2 with ha | ha
      · have : a = ⟨e (Sum.inl i), hcenter⟩ := Subtype.ext ha
        rw [this]; exact SimpleGraph.Reachable.refl _
      · obtain ⟨p, hp, hap⟩ := Finset.mem_image.mp ha
        have hpi : p.1.1 = i := (Finset.mem_filter.mp hp).2.1
        have hadj : (subdiv1Clique h).Adj (e (Sum.inl i)) a.1 := by
          rw [← hap]
          change (subdiv1CliqueRaw h).Adj (e.symm (e (Sum.inl i))) (e.symm (e (Sum.inr p)))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact Or.inl hpi.symm
        exact (show ((subdiv1Clique h).induce {v | v ∈ B i}).Adj
          ⟨e (Sum.inl i), hcenter⟩ a from hadj).reachable
    refine @SimpleGraph.Connected.mk _ _ (fun a b =>
      (hreach_center a).symm.trans (hreach_center b)) ⟨⟨e (Sum.inl i), hcenter⟩⟩
  · intro i j hij
    constructor
    · intro hadj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · let p : Subdiv1Pair h := ⟨(i, j), hlt⟩
        refine ⟨e (Sum.inr p), ?_, e (Sum.inl j), Finset.mem_insert_self _ _, ?_⟩
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hadj⟩, rfl⟩)
        · change (subdiv1CliqueRaw h).Adj (e.symm (e (Sum.inr p))) (e.symm (e (Sum.inl j)))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact Or.inr rfl
      · let p : Subdiv1Pair h := ⟨(j, i), hgt⟩
        refine ⟨e (Sum.inl i), Finset.mem_insert_self _ _, e (Sum.inr p), ?_, ?_⟩
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, rfl, hadj.symm⟩, rfl⟩)
        · change (subdiv1CliqueRaw h).Adj (e.symm (e (Sum.inl i))) (e.symm (e (Sum.inr p)))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact Or.inr rfl
    · rintro ⟨u, hu, v, hv, huv⟩
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · change (subdiv1CliqueRaw h).Adj (e.symm (e (Sum.inl i))) (e.symm (e (Sum.inl j))) at huv
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at huv
        exact False.elim huv
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv'
        change (subdiv1CliqueRaw h).Adj (e.symm (e (Sum.inl i))) (e.symm (e (Sum.inr p))) at huv
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at huv
        have hp1 : p.1.1 = j := (Finset.mem_filter.mp hp).2.1
        have hp_adj : H.Adj p.1.1 p.1.2 := (Finset.mem_filter.mp hp).2.2
        rcases huv with h1 | h2
        · exact absurd (h1.trans hp1) hij
        · rw [h2, ← hp1]; exact hp_adj.symm
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu'
        change (subdiv1CliqueRaw h).Adj (e.symm (e (Sum.inr p))) (e.symm (e (Sum.inl j))) at huv
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at huv
        have hp1 : p.1.1 = i := (Finset.mem_filter.mp hp).2.1
        have hp_adj : H.Adj p.1.1 p.1.2 := (Finset.mem_filter.mp hp).2.2
        rcases huv with h1 | h2
        · exact absurd (hp1.symm.trans h1.symm) hij
        · rw [← hp1, h2]; exact hp_adj
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv'
        change (subdiv1CliqueRaw h).Adj (e.symm (e (Sum.inr p))) (e.symm (e (Sum.inr q))) at huv
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at huv
        exact False.elim huv

/-- Every `H`-induced-minor-free graph (`H` on `Fin h`) is `K_h^{(1)}`-induced-minor-free. -/
theorem isInducedMinorFree_to_kSubdiv {h n : ℕ} {H : SimpleGraph (Fin h)}
    {Γ : SimpleGraph (Fin n)} (hfree : IsInducedMinorFree H Γ) :
    IsKSubdivInducedMinorFree h Γ := fun hsub =>
  hfree ((H_isInducedMinorOf_subdiv1Clique H).trans hsub)

/-- Any `H`-induced-minor-free graph on `n ≥ 1` vertices must satisfy `2 ≤ h`. -/
theorem two_le_of_isInducedMinorFree {h n : ℕ} (hn : 1 ≤ n)
    {H : SimpleGraph (Fin h)} {Γ : SimpleGraph (Fin n)} (hfree : IsInducedMinorFree H Γ) :
    2 ≤ h := by
  by_contra hlt
  have hle : h ≤ 1 := by omega
  apply hfree
  by_cases h0 : h = 0
  · subst h0
    exact ⟨Fin.elim0, fun x => Fin.elim0 x, fun x => Fin.elim0 x,
      fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  · have h1 : h = 1 := by omega
    subst h1
    let v0 : Fin n := ⟨0, by omega⟩
    refine ⟨fun _ => {v0}, fun _ => ⟨v0, Finset.mem_singleton_self _⟩,
      fun x y hxy => absurd (Subsingleton.elim x y) hxy, ?_,
      fun x y hxy => absurd (Subsingleton.elim x y) hxy⟩
    intro _
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨v0, Finset.mem_singleton_self _⟩⟩
    have ha : a.1 = v0 := Finset.mem_singleton.mp a.2
    have hb : b.1 = v0 := Finset.mem_singleton.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab; exact SimpleGraph.Reachable.refl _

end InducedMinorClosure

/-! ## Section 2: Unified Ball-Touch Graph Closure, `G^5`, and Ball-Intersection Graph `G_{ρ₀}` -/

section BallTouchAndPowers

/-- Minimal bridge extraction on a walk from `A` to `B` when `A` and `B` are disjoint and
non-adjacent in `Γ`. -/
private theorem sm_extract_minimal_bridge {n : ℕ} {Γ : SimpleGraph (Fin n)}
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
  have hwalk_conn : ∀ {s t : Fin n} (q : Γ.Walk s t),
      (Γ.induce {v : Fin n | v ∈ q.support.toFinset}).Connected := by
    intro s t q
    have hs : s ∈ q.support.toFinset := List.mem_toFinset.mpr q.start_mem_support
    have hlift : ∀ {u w : Fin n} (r : Γ.Walk u w),
        (∀ z ∈ r.support, z ∈ q.support.toFinset) →
        ∀ (hu : u ∈ q.support.toFinset) (hw : w ∈ q.support.toFinset),
          (Γ.induce {v : Fin n | v ∈ q.support.toFinset}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
      intro u w r
      induction r with
      | nil => intro _ hu hw; exact SimpleGraph.Reachable.refl _
      | @cons a b _ hab r' ih =>
        intro hsub ha hw
        have hb : b ∈ q.support.toFinset :=
          hsub b (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem a r'.start_mem_support)
        have hadj : (Γ.induce {v : Fin n | v ∈ q.support.toFinset}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
        exact hadj.reachable.trans (ih (fun z hz => hsub z (by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz)) hb hw)
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨s, hs⟩⟩
    have ha := hlift (q.takeUntil a.1 (List.mem_toFinset.mp a.2))
      (fun z hz => List.mem_toFinset.mpr (q.support_takeUntil_subset_support _ hz)) hs a.2
    have hb := hlift (q.takeUntil b.1 (List.mem_toFinset.mp b.2))
      (fun z hz => List.mem_toFinset.mpr (q.support_takeUntil_subset_support _ hz)) hs b.2
    exact ha.symm.trans hb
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
      | @cons _ b _ hxb p' =>
        have hlen' : p'.length ≤ k := by simp at hlen; omega
        by_cases hbA : b ∈ A
        · obtain ⟨a, a', q, haA, ha'A, haa', hq_sub, hq_noA⟩ := ih p' hlen' hbA hyB
          exact ⟨a, a', q, haA, ha'A, haa',
            fun z hz => by
              rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x (hq_sub z hz),
            hq_noA⟩
        · by_cases hhitA : ∃ z ∈ p'.support, z ∈ A
          · obtain ⟨z, hz_supp, hzA⟩ := hhitA
            have hdrop_len : (p'.dropUntil z hz_supp).length ≤ k :=
              (p'.length_dropUntil_le_length hz_supp).trans hlen'
            obtain ⟨a, a', q, haA, ha'A, haa', hq_sub, hq_noA⟩ :=
              ih (p'.dropUntil z hz_supp) hdrop_len hzA hyB
            exact ⟨a, a', q, haA, ha'A, haa',
              fun w hw => by
                rw [SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem x
                  (p'.support_dropUntil_subset_support hz_supp (hq_sub w hw)),
              hq_noA⟩
          · push Not at hhitA
            exact ⟨x, b, p', hxA, hbA, hxb,
              fun z hz => by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x hz,
              hhitA⟩
  have hfirstB : ∀ k : ℕ, ∀ {x y : Fin n} (q : Γ.Walk x y), q.length ≤ k → x ∉ B → y ∈ B →
      ∃ (b' b : Fin n) (r : Γ.Walk x b'),
        b ∈ B ∧ b' ∉ B ∧ Γ.Adj b' b ∧
        (∀ z ∈ r.support, z ∈ q.support) ∧
        (∀ z ∈ r.support, z ∉ B) := by
    intro k
    induction k with
    | zero =>
      intro x y q hlen hxB hyB
      cases q with
      | nil => exact absurd hyB hxB
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro x y q hlen hxB hyB
      cases q with
      | nil => exact absurd hyB hxB
      | @cons _ c _ hxc q' =>
        have hlen' : q'.length ≤ k := by simp at hlen; omega
        by_cases hcB : c ∈ B
        · exact ⟨x, c, .nil, hcB, hxB, hxc,
            fun z hz => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
              subst hz; exact (SimpleGraph.Walk.cons hxc q').start_mem_support,
            fun z hz => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
              subst hz; exact hxB⟩
        · obtain ⟨b', b, r, hbB, hb'B, hbb', hr_sub, hr_noB⟩ := ih q' hlen' hcB hyB
          refine ⟨b', b, SimpleGraph.Walk.cons hxc r, hbB, hb'B, hbb', ?_, ?_⟩
          · intro z hz
            rw [SimpleGraph.Walk.support_cons] at hz ⊢
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hr_sub z hz')
          · intro z hz
            rw [SimpleGraph.Walk.support_cons] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hxB
            · exact hr_noB z hz'
  intro x y p hxA hyB
  obtain ⟨a, a', q, haA, ha'A, haa', hq_sub, hq_noA⟩ := hlastA p.length p le_rfl hxA hyB
  have ha'B : a' ∉ B := fun h => hnadj a haA a' h haa'
  obtain ⟨b', b, r, hbB, hb'B, hbb', hr_sub, hr_noB⟩ := hfirstB q.length q le_rfl ha'B hyB
  refine ⟨r.support.toFinset, ⟨a', List.mem_toFinset.mpr r.start_mem_support⟩, ?_, ?_, ?_,
    hwalk_conn r,
    ⟨a, haA, a', List.mem_toFinset.mpr r.start_mem_support, haa'⟩,
    ⟨b, hbB, b', List.mem_toFinset.mpr r.end_mem_support, hbb'.symm⟩⟩
  · intro z hz
    exact List.mem_toFinset.mpr (hq_sub z (hr_sub z (List.mem_toFinset.mp hz)))
  · rw [Finset.disjoint_left]
    intro z hz; exact hq_noA z (hr_sub z (List.mem_toFinset.mp hz))
  · rw [Finset.disjoint_left]
    intro z hz; exact hr_noB z (List.mem_toFinset.mp hz)

/-- Canonical equivalence `Fin S₀.card ≃ {x : Fin n // x ∈ S₀}`. -/
noncomputable def finsetCardEquiv {n : ℕ} (S₀ : Finset (Fin n)) :
    Fin S₀.card ≃ {x : Fin n // x ∈ S₀} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm

/-- Ball-touch graph on a subset `S₀ ⊆ Fin n` with respect to a family of balls `Ball`:
two distinct vertices `x, y ∈ S₀` are adjacent iff `Ball x` and `Ball y` intersect or share
a `Γ`-edge. -/
noncomputable def ballTouchGraph {n : ℕ} (Γ : SimpleGraph (Fin n)) (S₀ : Finset (Fin n))
    (Ball : Fin n → Finset (Fin n)) : SimpleGraph (Fin S₀.card) where
  Adj i j := i ≠ j ∧
    ∃ a ∈ Ball (finsetCardEquiv S₀ i).1, ∃ b ∈ Ball (finsetCardEquiv S₀ j).1,
      a = b ∨ Γ.Adj a b
  symm := ⟨fun _ _ ⟨hne, a, ha, b, hb, hab⟩ =>
    ⟨hne.symm, b, hb, a, ha, hab.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Unified Ball-Touch Graph Closure**:
if `Γ` is `K_h^{(1)}`-induced-minor-free and `Ball x` is a nonempty connected subset of `Γ` for
every `x ∈ S₀`, then `ballTouchGraph Γ S₀ Ball` is also `K_h^{(1)}`-induced-minor-free. -/
theorem ballTouchGraph_isKSubdivInducedMinorFree {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hfree : IsKSubdivInducedMinorFree h Γ) (S₀ : Finset (Fin n))
    (Ball : Fin n → Finset (Fin n))
    (hBall_ne : ∀ x ∈ S₀, (Ball x).Nonempty)
    (hBall_conn : ∀ x ∈ S₀, (Γ.induce {v : Fin n | v ∈ Ball x}).Connected) :
    IsKSubdivInducedMinorFree h (ballTouchGraph Γ S₀ Ball) := by
  classical
  let e : Fin S₀.card ≃ {x : Fin n // x ∈ S₀} := finsetCardEquiv S₀
  let G' := ballTouchGraph Γ S₀ Ball
  intro ⟨M, hM_ne, hM_disj, hM_conn, hM_adj⟩
  apply hfree
  -- Unpack `M` into original branch sets `A_raw i` and subdivision branch sets `W_raw p`.
  let A_raw : Fin h → Finset (Fin S₀.card) := fun i => M (subdiv1Equiv h (Sum.inl i))
  let W_raw : Subdiv1Pair h → Finset (Fin S₀.card) := fun p => M (subdiv1Equiv h (Sum.inr p))
  -- Thickening helper `lift X := X.biUnion (fun i => Ball (e i).1)`.
  let lift : Finset (Fin S₀.card) → Finset (Fin n) := fun X => X.biUnion fun i => Ball (e i).1
  have hlift_ne : ∀ X : Finset (Fin S₀.card), X.Nonempty → (lift X).Nonempty := by
    intro X ⟨i, hi⟩
    obtain ⟨v, hv⟩ := hBall_ne (e i).1 (e i).2
    exact ⟨v, Finset.mem_biUnion.mpr ⟨i, hi, hv⟩⟩
  have hlift_conn : ∀ X : Finset (Fin S₀.card), (G'.induce {i | i ∈ X}).Connected →
      (Γ.induce {v : Fin n | v ∈ lift X}).Connected := by
    intro X hXc
    have hXne : X.Nonempty := by
      obtain ⟨⟨i, hi⟩⟩ := hXc.nonempty; exact ⟨i, hi⟩
    obtain ⟨v₀, hv₀⟩ := hlift_ne X hXne
    have hsame_ball : ∀ (i : Fin S₀.card) (hi : i ∈ X), ∀ u v : Fin n,
        (hu : u ∈ Ball (e i).1) → (hv : v ∈ Ball (e i).1) →
        (Γ.induce {w : Fin n | w ∈ lift X}).Reachable
          ⟨u, Finset.mem_biUnion.mpr ⟨i, hi, hu⟩⟩
          ⟨v, Finset.mem_biUnion.mpr ⟨i, hi, hv⟩⟩ := by
      intro i hi u v hu hv
      obtain ⟨p⟩ := (hBall_conn (e i).1 (e i).2) ⟨u, hu⟩ ⟨v, hv⟩
      have hlift_p : ∀ {s t : {w : Fin n // w ∈ Ball (e i).1}}
          (q : (Γ.induce {w : Fin n | w ∈ Ball (e i).1}).Walk s t),
          (Γ.induce {w : Fin n | w ∈ lift X}).Reachable
            ⟨s.1, Finset.mem_biUnion.mpr ⟨i, hi, s.2⟩⟩
            ⟨t.1, Finset.mem_biUnion.mpr ⟨i, hi, t.2⟩⟩ := by
        intro s t q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons s₁ s₂ _ hstep _ ih =>
          have hstep' : (Γ.induce {w : Fin n | w ∈ lift X}).Adj
              ⟨s₁.1, Finset.mem_biUnion.mpr ⟨i, hi, s₁.2⟩⟩
              ⟨s₂.1, Finset.mem_biUnion.mpr ⟨i, hi, s₂.2⟩⟩ := hstep
          exact hstep'.reachable.trans ih
      exact hlift_p p
    have hlift_walk : ∀ {s t : {i : Fin S₀.card // i ∈ X}}
        (q : (G'.induce {i | i ∈ X}).Walk s t),
        ∀ (u v : Fin n) (hu : u ∈ Ball (e s.1).1) (hv : v ∈ Ball (e t.1).1),
        (Γ.induce {w : Fin n | w ∈ lift X}).Reachable
          ⟨u, Finset.mem_biUnion.mpr ⟨s.1, s.2, hu⟩⟩
          ⟨v, Finset.mem_biUnion.mpr ⟨t.1, t.2, hv⟩⟩ := by
      intro s t q
      induction q with
      | @nil s₀ => intro u v hu hv; exact hsame_ball s₀.1 s₀.2 u v hu hv
      | @cons s₁ s₂ _ hstep _ ih =>
        intro u v hu hv
        have hstep_adj : G'.Adj s₁.1 s₂.1 := hstep
        obtain ⟨_, a, ha, b, hb, hab⟩ := hstep_adj
        have hr1 := hsame_ball s₁.1 s₁.2 u a hu ha
        have hr3 := ih b v hb hv
        rcases hab with rfl | hab'
        · exact hr1.trans hr3
        · have hr2 : (Γ.induce {w : Fin n | w ∈ lift X}).Adj
              ⟨a, Finset.mem_biUnion.mpr ⟨s₁.1, s₁.2, ha⟩⟩
              ⟨b, Finset.mem_biUnion.mpr ⟨s₂.1, s₂.2, hb⟩⟩ := hab'
          exact hr1.trans (hr2.reachable.trans hr3)
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨v₀, hv₀⟩⟩
    obtain ⟨ia, hia, haia⟩ := Finset.mem_biUnion.mp a.2
    obtain ⟨ib, hib, hbib⟩ := Finset.mem_biUnion.mp b.2
    obtain ⟨p⟩ := hXc ⟨ia, hia⟩ ⟨ib, hib⟩
    exact hlift_walk p a.1 b.1 haia hbib
  -- Non-adjacent disjoint branch sets in `G'` lift to disjoint AND non-adjacent sets in `Γ`!
  have hlift_sep : ∀ X Y : Finset (Fin S₀.card), Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G'.Adj x y) →
      Disjoint (lift X) (lift Y) ∧ ∀ u ∈ lift X, ∀ v ∈ lift Y, ¬ Γ.Adj u v := by
    intro X Y hXY hnadj
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro u huX huY
      obtain ⟨x, hxX, hux⟩ := Finset.mem_biUnion.mp huX
      obtain ⟨y, hyY, huy⟩ := Finset.mem_biUnion.mp huY
      have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hXY hxX (heq ▸ hyY)
      exact hnadj x hxX y hyY ⟨hxy, u, hux, u, huy, Or.inl rfl⟩
    · intro u huX v hvY huv
      obtain ⟨x, hxX, hux⟩ := Finset.mem_biUnion.mp huX
      obtain ⟨y, hyY, hvy⟩ := Finset.mem_biUnion.mp hvY
      have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hXY hxX (heq ▸ hyY)
      exact hnadj x hxX y hyY ⟨hxy, u, hux, v, hvy, Or.inr huv⟩
  -- Check original bags `B_hat i := lift (A_raw i)`.
  let B_hat : Fin h → Finset (Fin n) := fun i => lift (A_raw i)
  let W_hat : Subdiv1Pair h → Finset (Fin n) := fun p => lift (W_raw p)
  have hBB_sep : ∀ i j : Fin h, i ≠ j →
      Disjoint (B_hat i) (B_hat j) ∧ ∀ u ∈ B_hat i, ∀ v ∈ B_hat j, ¬ Γ.Adj u v := by
    intro i j hij
    have hne : subdiv1Equiv h (Sum.inl i) ≠ subdiv1Equiv h (Sum.inl j) :=
      fun heq => hij (by have := (subdiv1Equiv h).injective heq; injection this)
    refine hlift_sep (A_raw i) (A_raw j) (hM_disj _ _ hne) ?_
    intro x hx y hy hxy
    have := (hM_adj _ _ hne).mpr ⟨x, hx, y, hy, hxy⟩
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inl i)))
      ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inl j))) at this
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact this
  have hWW_sep : ∀ p q : Subdiv1Pair h, p ≠ q →
      Disjoint (W_hat p) (W_hat q) ∧ ∀ u ∈ W_hat p, ∀ v ∈ W_hat q, ¬ Γ.Adj u v := by
    intro p q hpq
    have hne : subdiv1Equiv h (Sum.inr p) ≠ subdiv1Equiv h (Sum.inr q) :=
      fun heq => hpq (by have := (subdiv1Equiv h).injective heq; injection this)
    refine hlift_sep (W_raw p) (W_raw q) (hM_disj _ _ hne) ?_
    intro x hx y hy hxy
    have := (hM_adj _ _ hne).mpr ⟨x, hx, y, hy, hxy⟩
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inr p)))
      ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inr q))) at this
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact this
  have hBW_sep : ∀ i : Fin h, ∀ p : Subdiv1Pair h, i ≠ p.1.1 → i ≠ p.1.2 →
      Disjoint (B_hat i) (W_hat p) ∧ ∀ u ∈ B_hat i, ∀ v ∈ W_hat p, ¬ Γ.Adj u v := by
    intro i p h1 h2
    have hne : subdiv1Equiv h (Sum.inl i) ≠ subdiv1Equiv h (Sum.inr p) :=
      fun heq => by have := (subdiv1Equiv h).injective heq; cases this
    refine hlift_sep (A_raw i) (W_raw p) (hM_disj _ _ hne) ?_
    intro x hx y hy hxy
    have := (hM_adj _ _ hne).mpr ⟨x, hx, y, hy, hxy⟩
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inl i)))
      ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inr p))) at this
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    rcases this with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  -- Trim each `W_hat p` to a minimal bridge `E_trim p ⊆ W_hat p \ (B_hat p.1.1 ∪ B_hat p.1.2)`.
  have hexists_trim : ∀ p : Subdiv1Pair h,
      ∃ S : Finset (Fin n),
        S.Nonempty ∧ S ⊆ W_hat p ∧
        Disjoint S (B_hat p.1.1) ∧ Disjoint S (B_hat p.1.2) ∧
        (Γ.induce {v : Fin n | v ∈ S}).Connected ∧
        (∃ u ∈ B_hat p.1.1, ∃ v ∈ S, Γ.Adj u v) ∧
        (∃ u ∈ B_hat p.1.2, ∃ v ∈ S, Γ.Adj u v) := by
    intro p
    -- Find touchpoints `a1 ∈ B_hat p.1.1, w1 ∈ W_hat p` (equal or adjacent), same for `p.1.2`.
    have htouch : ∀ i : Fin h, (i = p.1.1 ∨ i = p.1.2) →
        ∃ a ∈ B_hat i, ∃ w ∈ W_hat p, a = w ∨ Γ.Adj a w := by
      intro i hi
      have hne : subdiv1Equiv h (Sum.inl i) ≠ subdiv1Equiv h (Sum.inr p) :=
        fun heq => by have := (subdiv1Equiv h).injective heq; cases this
      have hadj_raw : (subdiv1Clique h).Adj (subdiv1Equiv h (Sum.inl i))
          (subdiv1Equiv h (Sum.inr p)) := by
        change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inl i)))
          ((subdiv1Equiv h).symm (subdiv1Equiv h (Sum.inr p)))
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hi
      obtain ⟨x, hx, y, hy, ⟨_, a, ha, b, hb, hab⟩⟩ := (hM_adj _ _ hne).mp hadj_raw
      exact ⟨a, Finset.mem_biUnion.mpr ⟨x, hx, ha⟩, b, Finset.mem_biUnion.mpr ⟨y, hy, hb⟩, hab⟩
    obtain ⟨a1, ha1, w1, hw1, h1⟩ := htouch p.1.1 (Or.inl rfl)
    obtain ⟨a2, ha2, w2, hw2, h2⟩ := htouch p.1.2 (Or.inr rfl)
    have hWconn : (Γ.induce {v : Fin n | v ∈ W_hat p}).Connected :=
      hlift_conn (W_raw p) (hM_conn (subdiv1Equiv h (Sum.inr p)))
    obtain ⟨q_ind⟩ := hWconn ⟨w1, hw1⟩ ⟨w2, hw2⟩
    let q : Γ.Walk w1 w2 := q_ind.map (SimpleGraph.Embedding.induce _).toHom
    have hq_sub : ∀ z ∈ q.support, z ∈ W_hat p := by
      let S_W : Set (Fin n) := {v : Fin n | v ∈ W_hat p}
      have hmap : ∀ {s t : S_W} (r : (Γ.induce S_W).Walk s t) (z : Fin n),
          z ∈ (r.map (SimpleGraph.Embedding.induce S_W).toHom).support → z ∈ W_hat p := by
        intro s t r
        induction r with
        | @nil s₀ =>
          intro z hz
          simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hz
          subst hz; exact s₀.2
        | @cons a b _ hab r' ih =>
          intro z hz
          rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons] at hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact a.2
          · exact ih z hz'
      exact fun z hz => hmap q_ind z hz
    -- Build walk `q2 : Γ.Walk a1 a2` supported inside `B_hat p.1.1 ∪ B_hat p.1.2 ∪ W_hat p`.
    have hex_q2 : ∃ q2 : Γ.Walk a1 a2,
        ∀ z ∈ q2.support, z ∈ B_hat p.1.1 ∨ z ∈ B_hat p.1.2 ∨ z ∈ W_hat p := by
      have hwalk_append_mem : ∀ {x y z : Fin n} (p1 : Γ.Walk x y) (p2 : Γ.Walk y z) (u : Fin n),
          u ∈ (p1.append p2).support → u ∈ p1.support ∨ u ∈ p2.support := by
        intro x y z p1
        induction p1 with
        | nil => intro p2 u hu; exact Or.inr hu
        | @cons a b _ hab p1' ih =>
          intro p2 u hu
          rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons] at hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inl (SimpleGraph.Walk.start_mem_support _)
          · rcases ih p2 u hu' with h | h
            · exact Or.inl (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a h)
            · exact Or.inr h
      rcases h1 with rfl | hadj1 <;> rcases h2 with rfl | hadj2
      · exact ⟨q, fun z hz => Or.inr (Or.inr (hq_sub z hz))⟩
      · refine ⟨q.append (SimpleGraph.Walk.cons hadj2.symm .nil), fun z hz => ?_⟩
        rcases hwalk_append_mem q _ z hz with hz1 | hz2
        · exact Or.inr (Or.inr (hq_sub z hz1))
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz2
          rcases hz2 with rfl | rfl
          · exact Or.inr (Or.inr hw2)
          · exact Or.inr (Or.inl ha2)
      · refine ⟨SimpleGraph.Walk.cons hadj1 q, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_cons] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl ha1
        · exact Or.inr (Or.inr (hq_sub z hz'))
      · refine ⟨(SimpleGraph.Walk.cons hadj1 q).append (SimpleGraph.Walk.cons hadj2.symm .nil),
          fun z hz => ?_⟩
        rcases hwalk_append_mem _ _ z hz with hz1 | hz2
        · rw [SimpleGraph.Walk.support_cons] at hz1
          rcases List.mem_cons.mp hz1 with rfl | hz'
          · exact Or.inl ha1
          · exact Or.inr (Or.inr (hq_sub z hz'))
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz2
          rcases hz2 with rfl | rfl
          · exact Or.inr (Or.inr hw2)
          · exact Or.inr (Or.inl ha2)
    obtain ⟨q2, hq2_sub⟩ := hex_q2
    have hsep12 := hBB_sep p.1.1 p.1.2 (ne_of_lt p.2)
    obtain ⟨S, hSne, hSsub, hSd1, hSd2, hSconn, hSadj1, hSadj2⟩ :=
      sm_extract_minimal_bridge hsep12.1 hsep12.2 q2 ha1 ha2
    have hSW : S ⊆ W_hat p := by
      intro z hz
      have hmem := hq2_sub z (List.mem_toFinset.mp (hSsub hz))
      rcases hmem with h1' | h2' | h3'
      · exact absurd h1' (Finset.disjoint_left.mp hSd1 hz)
      · exact absurd h2' (Finset.disjoint_left.mp hSd2 hz)
      · exact h3'
    exact ⟨S, hSne, hSW, hSd1, hSd2, hSconn, hSadj1, hSadj2⟩
  choose E_trim hE_ne hE_sub hE_d1 hE_d2 hE_conn hE_a1 hE_a2 using hexists_trim
  refine isInducedMinorOf_subdiv1Clique_mk B_hat E_trim
    (fun i => hlift_ne (A_raw i) (hM_ne _)) hE_ne
    (fun i => hlift_conn (A_raw i) (hM_conn _)) hE_conn
    (fun i j hij => (hBB_sep i j hij).1)
    (fun p q hpq => (hWW_sep p q hpq).1.mono (hE_sub p) (hE_sub q))
    (fun i p => by
      by_cases h1 : i = p.1.1
      · subst h1; exact (hE_d1 p).symm
      · by_cases h2 : i = p.1.2
        · subst h2; exact (hE_d2 p).symm
        · exact (hBW_sep i p h1 h2).1.mono_right (hE_sub p))
    (fun i j hij => (hBB_sep i j hij).2)
    (fun p q hpq u hu v hv => (hWW_sep p q hpq).2 u (hE_sub p hu) v (hE_sub q hv))
    (fun i p => by
      constructor
      · rintro ⟨u, hu, v, hv, huv⟩
        by_contra hnot; push Not at hnot
        exact (hBW_sep i p hnot.1 hnot.2).2 u hu v (hE_sub p hv) huv
      · rintro (rfl | rfl)
        · exact hE_a1 p
        · exact hE_a2 p)

/-- Graph `k`-th power `G^k` on `Fin n`: `u ≠ v` are adjacent iff
`G.Reachable u v ∧ G.dist u v ≤ k`. -/
noncomputable def graphPow {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ k
  symm := ⟨fun _ _ ⟨hne, hr, hd⟩ =>
    ⟨hne.symm, hr.symm, by rwa [SimpleGraph.dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `graphBall G x r` is nonempty and connected in `G`. -/
lemma graphBall_connected {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (r : ℕ) :
    (G.induce {v : Fin n | v ∈ graphBall G x r}).Connected := by
  classical
  have hx : x ∈ graphBall G x r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x, by simp⟩
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨x, hx⟩⟩
  have hreach_x : ∀ y : {v : Fin n // v ∈ graphBall G x r},
      (G.induce {v : Fin n | v ∈ graphBall G x r}).Reachable ⟨x, hx⟩ y := by
    intro y
    have hy := (Finset.mem_filter.mp y.2).2
    obtain ⟨p, hp⟩ := hy.1.exists_walk_length_eq_dist
    have hlift : ∀ {u w : Fin n} (q : G.Walk u w),
        (∀ z ∈ q.support, z ∈ graphBall G x r) →
        ∀ (hu : u ∈ graphBall G x r) (hw : w ∈ graphBall G x r),
          (G.induce {v : Fin n | v ∈ graphBall G x r}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
      intro u w q
      induction q with
      | nil => intro _ hu hw; exact SimpleGraph.Reachable.refl _
      | @cons s t _ hst q' ih =>
        intro hsub hs hw
        have ht : t ∈ graphBall G x r :=
          hsub t (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem s q'.start_mem_support)
        have hadj : (G.induce {v : Fin n | v ∈ graphBall G x r}).Adj ⟨s, hs⟩ ⟨t, ht⟩ := hst
        exact hadj.reachable.trans (ih (fun z hz => hsub z (by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem s hz)) ht hw)
    refine hlift p (fun z hz => ?_) hx y.2
    let htake := p.takeUntil z hz
    have hlen_le : htake.length ≤ r :=
      (p.length_takeUntil_le_length hz).trans (hp.le.trans hy.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨htake⟩,
      (SimpleGraph.dist_le htake).trans hlen_le⟩
  exact (hreach_x a).symm.trans (hreach_x b)

/-- **5th Power Closure**: if `G` is `K_h^{(1)}`-induced-minor-free, then `G^5` is also
`K_h^{(1)}`-induced-minor-free. -/
theorem oddPower5_isKSubdivInducedMinorFree {h n : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : IsKSubdivInducedMinorFree h G) :
    IsKSubdivInducedMinorFree h (graphPow G 5) := by
  classical
  have hbt := ballTouchGraph_isKSubdivInducedMinorFree hfree (Finset.univ : Finset (Fin n))
    (fun x => graphBall G x 2)
    (fun x _ =>
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x, by simp⟩⟩)
    (fun x _ => graphBall_connected G x 2)
  -- Show `graphPow G 5` is isomorphic to `ballTouchGraph G Finset.univ (fun x => graphBall G x 2)`.
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃
      {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} :=
    finsetCardEquiv (Finset.univ : Finset (Fin n))
  let ι : Fin n ↪ Fin (Finset.univ : Finset (Fin n)).card :=
    ⟨fun x => e.symm ⟨x, Finset.mem_univ x⟩, fun x y hxy => by
      have := e.symm.injective hxy; exact congrArg Subtype.val this⟩
  have hcomap : graphPow G 5 =
      (ballTouchGraph G Finset.univ (fun x => graphBall G x 2)).comap ι := by
    ext x y
    simp only [SimpleGraph.comap_adj, graphPow, ballTouchGraph, ι, Function.Embedding.coeFn_mk]
    have hex : (finsetCardEquiv (Finset.univ : Finset (Fin n))
        (e.symm ⟨x, Finset.mem_univ x⟩)).1 = x := by
      change (e (e.symm ⟨x, Finset.mem_univ x⟩)).1 = x; rw [Equiv.apply_symm_apply]
    have hey : (finsetCardEquiv (Finset.univ : Finset (Fin n))
        (e.symm ⟨y, Finset.mem_univ y⟩)).1 = y := by
      change (e (e.symm ⟨y, Finset.mem_univ y⟩)).1 = y; rw [Equiv.apply_symm_apply]
    have hne_iff : e.symm ⟨x, Finset.mem_univ x⟩ ≠ e.symm ⟨y, Finset.mem_univ y⟩ ↔ x ≠ y := by
      constructor
      · intro h hxy; subst hxy; exact h rfl
      · intro h heq; exact h (congrArg Subtype.val (e.symm.injective heq))
    rw [hne_iff, hex, hey]
    constructor
    · rintro ⟨hne, hreach, hdist⟩
      refine ⟨hne, ?_⟩
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      have hlen : p.length ≤ 5 := hp.le.trans hdist
      -- Walk `p` has length `≤ 5`: take vertices at indices `min 2 p.length` and `min 3 p.length`.
      have hex_ab : ∀ {u v : Fin n} (q : G.Walk u v), q.length ≤ 5 →
          ∃ a ∈ graphBall G u 2, ∃ b ∈ graphBall G v 2, a = b ∨ G.Adj a b := by
        intro u v q hq
        have hmem_ball : ∀ {s t : Fin n} (w : G.Walk s t), w.length ≤ 2 → t ∈ graphBall G s 2 :=
          fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w⟩, (SimpleGraph.dist_le w).trans hw⟩
        cases q with
        | nil => exact ⟨u, hmem_ball .nil (by simp), u, hmem_ball .nil (by simp), Or.inl rfl⟩
        | @cons _ v1 _ h01 q1 =>
          cases q1 with
          | nil =>
            exact ⟨u, hmem_ball .nil (by simp), v, hmem_ball .nil (by simp), Or.inr h01⟩
          | @cons _ v2 _ h12 q2 =>
            cases q2 with
            | nil =>
              exact ⟨v1, hmem_ball (SimpleGraph.Walk.cons h01 .nil) (by simp),
                v1, hmem_ball (SimpleGraph.Walk.cons h12.symm .nil) (by simp), Or.inl rfl⟩
            | @cons _ v3 _ h23 q3 =>
              cases q3 with
              | nil =>
                exact ⟨v1, hmem_ball (SimpleGraph.Walk.cons h01 .nil) (by simp),
                  v2, hmem_ball (SimpleGraph.Walk.cons h23.symm .nil) (by simp), Or.inr h12⟩
              | @cons _ v4 _ h34 q4 =>
                cases q4 with
                | nil =>
                  exact ⟨v2,
                    hmem_ball (SimpleGraph.Walk.cons h01
                      (SimpleGraph.Walk.cons h12 .nil)) (by simp),
                    v2,
                    hmem_ball (SimpleGraph.Walk.cons h34.symm
                      (SimpleGraph.Walk.cons h23.symm .nil)) (by simp),
                    Or.inl rfl⟩
                | @cons _ v5 _ h45 q5 =>
                  cases q5 with
                  | nil =>
                    exact ⟨v2,
                      hmem_ball (SimpleGraph.Walk.cons h01
                        (SimpleGraph.Walk.cons h12 .nil)) (by simp),
                      v3,
                      hmem_ball (SimpleGraph.Walk.cons h45.symm
                        (SimpleGraph.Walk.cons h34.symm .nil)) (by simp),
                      Or.inr h23⟩
                  | cons _ _ => simp at hq; omega
      exact hex_ab p hlen
    · rintro ⟨hne, a, ha, b, hb, hab⟩
      have hxa := (Finset.mem_filter.mp ha).2
      have hyb := (Finset.mem_filter.mp hb).2
      have hab' := dist_le_one_of_eq_or_adj hab
      refine ⟨hne, hxa.1.trans (hab'.1.trans hyb.1.symm), ?_⟩
      have ht1 := graph_dist_triangle hxa.1 (hab'.1.trans hyb.1.symm)
      have ht2 := graph_dist_triangle hab'.1 hyb.1.symm
      have hby : G.dist b y ≤ 2 := by rw [SimpleGraph.dist_comm]; exact hyb.2
      omega
  rw [hcomap]
  exact hbt.comap ι

/-- Closed metric ball in `(Fin n, vertexDist Γ ℓ)` of radius `r`. -/
noncomputable def metricBall {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (x : Fin n) (r : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun z => Γ.Reachable x z ∧ vertexDist Γ ℓ x z ≤ r

/-- Light vertices `S₀ := {v : ℓ v ≤ ρ₀}` for Lemma 2.1. -/
noncomputable def lightVerts {n : ℕ} (ℓ : Fin n → ℝ) (ρ₀ : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ℓ v ≤ ρ₀

/-- Ball-intersection graph `G_{ρ₀}` on `lightVerts ℓ ρ₀` (Lemma 2.1). -/
noncomputable def ballIntGraph {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (ρ₀ : ℝ) :
    SimpleGraph (Fin (lightVerts ℓ ρ₀).card) :=
  ballTouchGraph Γ (lightVerts ℓ ρ₀) (fun x => metricBall Γ ℓ x (ρ₀ / 2))

/-- `metricBall Γ ℓ x r` (`0 ≤ r`, `0 ≤ ℓ`) is connected in `Γ`. -/
lemma metricBall_connected {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (x : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    (Γ.induce {v : Fin n | v ∈ metricBall Γ ℓ x r}).Connected := by
  classical
  have hx : x ∈ metricBall Γ ℓ x r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x,
      by rw [vertexDist_self Γ hℓ x]; exact hr⟩
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨x, hx⟩⟩
  have hreach_x : ∀ y : {v : Fin n // v ∈ metricBall Γ ℓ x r},
      (Γ.induce {v : Fin n | v ∈ metricBall Γ ℓ x r}).Reachable ⟨x, hx⟩ y := by
    intro y
    have hy := (Finset.mem_filter.mp y.2).2
    obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ hy.1
    have hlift : ∀ {u w : Fin n} (q : Γ.Walk u w),
        (∀ z ∈ q.support, z ∈ metricBall Γ ℓ x r) →
        ∀ (hu : u ∈ metricBall Γ ℓ x r) (hw : w ∈ metricBall Γ ℓ x r),
          (Γ.induce {v : Fin n | v ∈ metricBall Γ ℓ x r}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
      intro u w q
      induction q with
      | nil => intro _ hu hw; exact SimpleGraph.Reachable.refl _
      | @cons s t _ hst q' ih =>
        intro hsub hs hw
        have ht : t ∈ metricBall Γ ℓ x r :=
          hsub t (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem s q'.start_mem_support)
        have hadj : (Γ.induce {v : Fin n | v ∈ metricBall Γ ℓ x r}).Adj ⟨s, hs⟩ ⟨t, ht⟩ := hst
        exact hadj.reachable.trans (ih (fun z hz => hsub z (by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem s hz)) ht hw)
    refine hlift p.1 (fun z hz => ?_) hx y.2
    let htake := p.1.takeUntil z hz
    have hspec := p.1.take_spec hz
    have hlen_add : vertexPathLen ℓ htake + vertexPathLen ℓ (p.1.dropUntil z hz) =
        vertexPathLen ℓ p.1 := by
      rw [← vertexPathLen_append, hspec]
    have hnn := vertexPathLen_nonneg hℓ (p.1.dropUntil z hz)
    have hdist_le : vertexDist Γ ℓ x z ≤ r := by
      have h1 := vertexDist_le_walkLen Γ hℓ htake
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨htake⟩, hdist_le⟩
  exact (hreach_x a).symm.trans (hreach_x b)

/-- **Lemma 2.1(1)**: `ballIntGraph Γ ℓ ρ₀` preserves `K_h^{(1)}`-induced-minor-freeness. -/
theorem ballIntGraph_isKSubdivInducedMinorFree {h n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hfree : IsKSubdivInducedMinorFree h Γ) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    IsKSubdivInducedMinorFree h (ballIntGraph Γ ℓ ρ₀) := by
  classical
  exact ballTouchGraph_isKSubdivInducedMinorFree hfree (lightVerts ℓ ρ₀)
    (fun x => metricBall Γ ℓ x (ρ₀ / 2))
    (fun x _ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x,
      by rw [vertexDist_self Γ hℓ x]; positivity⟩⟩)
    (fun x _ => metricBall_connected Γ hℓ x (by positivity))

/-- Every walk between distinct vertices `s ≠ t` has `vertexPathLen ℓ p ≥ (ℓ s + ℓ t) / 2`. -/
lemma half_endpts_le_vertexDist_of_reachable {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {s t : Fin n} (hreach : Γ.Reachable s t) (hst : s ≠ t) :
    (ℓ s + ℓ t) / 2 ≤ vertexDist Γ ℓ s t := by
  have hwalk : ∀ {a b : Fin n} (p : Γ.Walk a b), a ≠ b → (ℓ a + ℓ b) / 2 ≤ vertexPathLen ℓ p := by
    intro a b p
    induction p with
    | nil => intro h; exact absurd rfl h
    | @cons x y z hxy q ih =>
      intro _
      cases q with
      | nil => simp [vertexPathLen]
      | @cons _ w _ hyw q' =>
        rw [show vertexPathLen ℓ (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyw q')) =
          (ℓ x + ℓ y) / 2 + vertexPathLen ℓ (SimpleGraph.Walk.cons hyw q') from rfl]
        by_cases hyz : y = z
        · subst hyz
          have hnn := vertexPathLen_nonneg hℓ (SimpleGraph.Walk.cons hyw q')
          linarith [hℓ x, hℓ y]
        · have h1 := ih hyz
          linarith [hℓ x, hℓ y]
  obtain ⟨p, hp⟩ := exists_shortest_path_of_reachable hℓ hreach
  rw [← hp]
  exact hwalk p.1 hst

/-- **Lemma 2.1(2a)**: if `x ∈ lightVerts ℓ ρ₀` and `vertexDist Γ ℓ x u ≤ ρ₀ / 2`, then
`u ∈ lightVerts ℓ ρ₀` and `u` is equal or adjacent to `x` in `ballIntGraph Γ ℓ ρ₀`. -/
lemma ballIntGraph_mem_and_adj_of_dist_le {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {ρ₀ : ℝ}
    {x u : Fin n} (hx : x ∈ lightVerts ℓ ρ₀)
    (hreach : Γ.Reachable x u) (hd : vertexDist Γ ℓ x u ≤ ρ₀ / 2) :
    ∃ hu : u ∈ lightVerts ℓ ρ₀,
      (finsetCardEquiv (lightVerts ℓ ρ₀)).symm ⟨u, hu⟩ =
          (finsetCardEquiv (lightVerts ℓ ρ₀)).symm ⟨x, hx⟩ ∨
        (ballIntGraph Γ ℓ ρ₀).Adj
          ((finsetCardEquiv (lightVerts ℓ ρ₀)).symm ⟨x, hx⟩)
          ((finsetCardEquiv (lightVerts ℓ ρ₀)).symm ⟨u, hu⟩) := by
  classical
  have hu : u ∈ lightVerts ℓ ρ₀ := by
    by_cases hxu : x = u
    · subst hxu; exact hx
    · have h1 := half_endpts_le_vertexDist_of_reachable hℓ hreach hxu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hℓ x]⟩
  refine ⟨hu, ?_⟩
  let e := finsetCardEquiv (lightVerts ℓ ρ₀)
  by_cases hxu : u = x
  · left; subst hxu; rfl
  · right
    change e.symm ⟨x, hx⟩ ≠ e.symm ⟨u, hu⟩ ∧ _
    refine ⟨fun heq => hxu (congrArg Subtype.val (e.symm.injective heq)).symm, ?_⟩
    have hex : (e (e.symm ⟨x, hx⟩)).1 = x := by rw [Equiv.apply_symm_apply]
    have heu : (e (e.symm ⟨u, hu⟩)).1 = u := by rw [Equiv.apply_symm_apply]
    refine ⟨u, ?_, u, ?_, Or.inl rfl⟩
    · rw [hex]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach, hd⟩
    · rw [heu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u,
        by rw [vertexDist_self Γ hℓ u]; linarith [vertexDist_nonneg Γ hℓ x u]⟩

/-- **Lemma 2.1(2b)**: every edge of `ballIntGraph Γ ℓ ρ₀` connects vertices reachable in `Γ`
at `vertexDist Γ ℓ` distance `≤ 2 * ρ₀`. -/
lemma ballIntGraph_dist_le_of_adj {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {ρ₀ : ℝ}
    {i j : Fin (lightVerts ℓ ρ₀).card} (hadj : (ballIntGraph Γ ℓ ρ₀).Adj i j) :
    Γ.Reachable (finsetCardEquiv (lightVerts ℓ ρ₀) i).1 (finsetCardEquiv (lightVerts ℓ ρ₀) j).1 ∧
      vertexDist Γ ℓ (finsetCardEquiv (lightVerts ℓ ρ₀) i).1
        (finsetCardEquiv (lightVerts ℓ ρ₀) j).1 ≤ 2 * ρ₀ := by
  classical
  let e := finsetCardEquiv (lightVerts ℓ ρ₀)
  obtain ⟨_, a, ha, b, hb, hab⟩ := hadj
  have hxa := (Finset.mem_filter.mp ha).2
  have hyb := (Finset.mem_filter.mp hb).2
  have hℓa : ℓ a ≤ ρ₀ := by
    by_cases h : (e i).1 = a
    · rw [← h]; exact (Finset.mem_filter.mp (e i).2).2
    · have h1 := half_endpts_le_vertexDist_of_reachable hℓ hxa.1 h
      linarith [hℓ (e i).1, hxa.2]
  have hℓb : ℓ b ≤ ρ₀ := by
    by_cases h : (e j).1 = b
    · rw [← h]; exact (Finset.mem_filter.mp (e j).2).2
    · have h1 := half_endpts_le_vertexDist_of_reachable hℓ hyb.1 h
      linarith [hℓ (e j).1, hyb.2]
  have hab_dist : Γ.Reachable a b ∧ vertexDist Γ ℓ a b ≤ ρ₀ := by
    rcases hab with rfl | hab'
    · exact ⟨SimpleGraph.Reachable.refl a,
        by rw [vertexDist_self Γ hℓ a]; linarith [hℓ a]⟩
    · exact ⟨hab'.reachable, (vertexDist_le_adj Γ hℓ hab').trans (by linarith)⟩
  refine ⟨hxa.1.trans (hab_dist.1.trans hyb.1.symm), ?_⟩
  have ht1 := vertexDist_triangle Γ hℓ hxa.1 (hab_dist.1.trans hyb.1.symm)
  have ht2 := vertexDist_triangle Γ hℓ hab_dist.1 hyb.1.symm
  rw [vertexDist_symm Γ ℓ b (e j).1] at ht2
  linarith [hxa.2, hyb.2, hab_dist.2]

end BallTouchAndPowers

/-! ## Section 3: Random `d*`-Sphere Minor Lemma (Theorem 4.1(1)) -/

section SphereMinorGamma

/-- Bernoulli's inequality on a finite product: if `∀ x ∈ U, 0 ≤ q x ∧ q x ≤ 1`, then
`1 - ∑ x ∈ U, q x ≤ ∏ x ∈ U, (1 - q x)`. -/
private lemma one_sub_sum_le_prod_one_sub {α : Type*}
    (U : Finset α) (q : α → ℝ) (hq0 : ∀ x ∈ U, 0 ≤ q x) (hq1 : ∀ x ∈ U, q x ≤ 1) :
    1 - ∑ x ∈ U, q x ≤ ∏ x ∈ U, (1 - q x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ q a := hq0 a (Finset.mem_insert_self a s)
    have ha1 : q a ≤ 1 := hq1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, 0 ≤ q x := fun x hx => hq0 x (Finset.mem_insert_of_mem hx)
    have hs1 : ∀ x ∈ s, q x ≤ 1 := fun x hx => hq1 x (Finset.mem_insert_of_mem hx)
    have hih := ih hs0 hs1
    have hsum_nn : 0 ≤ ∑ x ∈ s, q x := Finset.sum_nonneg hs0
    nlinarith

/-- Product weight on `Fin n → Bool`: independent coin flips with probabilities `q x ∈ [0, 1]`. -/
private def boolProdWeight {n : ℕ} (q : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ x : Fin n, if b x then q x else 1 - q x

private lemma boolProdWeight_nonneg {n : ℕ} {q : Fin n → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) (b : Fin n → Bool) :
    0 ≤ boolProdWeight q b :=
  Finset.prod_nonneg fun x _ => by cases b x <;> simp [hq0 x, sub_nonneg.mpr (hq1 x)]

private lemma boolProdWeight_sum_restricted {n : ℕ} (q : Fin n → ℝ)
    (T F : Finset (Fin n)) (hTF : Disjoint T F) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
        (∀ x ∈ T, b x = true) ∧ (∀ x ∈ F, b x = false)), boolProdWeight q b) =
      (∏ x ∈ T, q x) * (∏ x ∈ F, (1 - q x)) := by
  classical
  let allowed : Fin n → Finset Bool := fun x =>
    if x ∈ T then {true} else if x ∈ F then {false} else {true, false}
  have hfilt : Finset.univ.filter (fun b : Fin n → Bool =>
      (∀ x ∈ T, b x = true) ∧ (∀ x ∈ F, b x = false)) = Fintype.piFinset allowed := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro ⟨hT, hF⟩ x
      dsimp only [allowed]
      split_ifs with hxT hxF
      · simp [hT x hxT]
      · simp [hF x hxF]
      · cases b x <;> simp
    · intro hall
      refine ⟨fun x hxT => ?_, fun x hxF => ?_⟩
      · have h := hall x
        simp only [allowed, if_pos hxT, Finset.mem_singleton] at h
        exact h
      · have hxT : x ∉ T := fun h => Finset.disjoint_left.mp hTF h hxF
        have h := hall x
        simp only [allowed, if_neg hxT, if_pos hxF, Finset.mem_singleton] at h
        exact h
  rw [hfilt]
  have hfac : ∑ b ∈ Fintype.piFinset allowed, ∏ x : Fin n, (if b x then q x else 1 - q x) =
      ∏ x : Fin n, ∑ c ∈ allowed x, (if c then q x else 1 - q x) := by
    rw [Finset.prod_univ_sum]
  rw [show (∑ b ∈ Fintype.piFinset allowed, boolProdWeight q b) =
      ∏ x : Fin n, ∑ c ∈ allowed x, (if c then q x else 1 - q x) from hfac]
  have hterm : ∀ x : Fin n, ∑ c ∈ allowed x, (if c then q x else 1 - q x) =
      if x ∈ T then q x else if x ∈ F then 1 - q x else 1 := by
    intro x
    dsimp only [allowed]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Fin n => x ∈ T)]
  have hpT : ∏ x ∈ Finset.univ.filter (fun x : Fin n => x ∈ T),
      (if x ∈ T then q x else if x ∈ F then 1 - q x else 1) = ∏ x ∈ T, q x := by
    have hf : Finset.univ.filter (fun x : Fin n => x ∈ T) = T := by ext x; simp
    rw [hf]
    exact Finset.prod_congr rfl fun x hx => by rw [if_pos hx]
  have hpRest : ∏ x ∈ Finset.univ.filter (fun x : Fin n => x ∉ T),
      (if x ∈ T then q x else if x ∈ F then 1 - q x else 1) = ∏ x ∈ F, (1 - q x) := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun x : Fin n => x ∈ F)]
    have hfF : (Finset.univ.filter (fun x : Fin n => x ∉ T)).filter (fun x : Fin n => x ∈ F) =
        F := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun hxF => ⟨fun hxT => Finset.disjoint_left.mp hTF hxT hxF, hxF⟩⟩
    rw [hfF]
    have hp1 : ∏ x ∈ F, (if x ∈ T then q x else if x ∈ F then 1 - q x else 1) =
        ∏ x ∈ F, (1 - q x) :=
      Finset.prod_congr rfl fun x hxF => by
        have hxT : x ∉ T := fun h => Finset.disjoint_left.mp hTF h hxF
        rw [if_neg hxT, if_pos hxF]
    have hp2 : ∏ x ∈ (Finset.univ.filter (fun x : Fin n => x ∉ T)).filter (fun x : Fin n => x ∉ F),
        (if x ∈ T then q x else if x ∈ F then 1 - q x else 1) = 1 :=
      Finset.prod_eq_one fun x hx => by
        have h := Finset.mem_filter.mp hx
        have h1 := (Finset.mem_filter.mp h.1).2
        rw [if_neg h1, if_neg h.2]
    rw [hp1, hp2, mul_one]
  rw [hpT, hpRest]

/-- Exact vertex-index distance along a shortest walk of length `d`:
on a walk `p : G.Walk u v` with `p.length = G.dist u v`, the vertex `p.getVert i` (`i ≤ p.length`)
has `G.dist u (p.getVert i) = i` and `G.dist (p.getVert i) v = p.length - i`. -/
private lemma shortest_walk_getVert_dist {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (p : G.Walk u v) (hshort : p.length = G.dist u v)
    (i : ℕ) (hi : i ≤ p.length) :
    G.Reachable u (p.getVert i) ∧ G.dist u (p.getVert i) = i ∧
    G.Reachable (p.getVert i) v ∧ G.dist (p.getVert i) v = p.length - i := by
  have hsplit : ∀ {a b : Fin n} (q : G.Walk a b) (k : ℕ), k ≤ q.length →
      (∃ q1 : G.Walk a (q.getVert k), q1.length = k) ∧
      (∃ q2 : G.Walk (q.getVert k) b, q2.length = q.length - k) := by
    intro a b q
    induction q with
    | nil =>
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      exact ⟨⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
    | @cons x y z hxy q' ih =>
      intro k hk
      cases k with
      | zero =>
        exact ⟨⟨.nil, rfl⟩, ⟨SimpleGraph.Walk.cons hxy q', by simp⟩⟩
      | succ k =>
        have hk' : k ≤ q'.length := by simp at hk; omega
        obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := ih k hk'
        refine ⟨⟨SimpleGraph.Walk.cons hxy q1, by simp [hq1]⟩, ⟨q2, ?_⟩⟩
        simp [hq2]
  obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := hsplit p i hi
  have hr1 : G.Reachable u (p.getVert i) := ⟨q1⟩
  have hr2 : G.Reachable (p.getVert i) v := ⟨q2⟩
  have hd1_le : G.dist u (p.getVert i) ≤ i := (SimpleGraph.dist_le q1).trans hq1.le
  have hd2_le : G.dist (p.getVert i) v ≤ p.length - i := (SimpleGraph.dist_le q2).trans hq2.le
  have htri := graph_dist_triangle hr1 hr2
  refine ⟨hr1, by omega, hr2, by omega⟩

set_option maxHeartbeats 800000 in
-- Probabilistic sampling over `Fin n → Bool` + hub/corridor `K_h^{(1)}` induced-minor lift.
/-- **Theorem 4.1(1) (Random `d*`-Sphere Minor Lemma)**:
for every `K_h^{(1)}`-induced-minor-free graph `G` on `Fin n` (`1 ≤ n`, `2 ≤ h`), every `r ≥ 2`,
and every probability distribution `π` on `Fin n`,
`∑ u, π u * ∑ v ∈ graphBall G u (2 * r), π v`
`≤ 3 * 10^10 * r^2 * h^2 * max_w ∑ v ∈ graphBall G w (r + 1), π v`. -/
theorem gamma_sphere_minor_bound {n h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    {G : SimpleGraph (Fin n)} (hfree : IsKSubdivInducedMinorFree h G)
    {r : ℕ} (hr : 2 ≤ r) {π : Fin n → ℝ}
    (hπ_nn : ∀ u, 0 ≤ π u) (hπ_sum : ∑ u : Fin n, π u = 1) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let M1 : ℝ := Finset.univ.sup' hne (fun w => ∑ v ∈ graphBall G w (r + 1), π v)
    (∑ u : Fin n, π u * (∑ v ∈ graphBall G u (2 * r), π v)) ≤
      (3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2 * M1 := by
  classical
  intro hne M1
  -- Positivity of `M1`: `∑ w, π w = 1`, so some `w` has `π w > 0` and `w ∈ graphBall G w (r + 1)`.
  have hM1_ge : ∀ w : Fin n, ∑ v ∈ graphBall G w (r + 1), π v ≤ M1 := fun w =>
    Finset.le_sup' (fun w => ∑ v ∈ graphBall G w (r + 1), π v) (Finset.mem_univ w)
  have hM1_pos : 0 < M1 := by
    have hex : ∃ w : Fin n, 0 < π w := by
      by_contra hall; push Not at hall
      have hle : ∑ w : Fin n, π w ≤ 0 := Finset.sum_nonpos fun w _ => hall w
      linarith
    obtain ⟨w, hw⟩ := hex
    have hmem : w ∈ graphBall G w (r + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl w, by simp⟩
    have h1 : π w ≤ ∑ v ∈ graphBall G w (r + 1), π v :=
      Finset.single_le_sum (fun v _ => hπ_nn v) hmem
    exact lt_of_lt_of_le hw (h1.trans (hM1_ge w))
  -- Normalize `p0 u := π u / M1`, `L := ∑ u, p0 u = 1 / M1 > 0`.
  let p0 : Fin n → ℝ := fun u => π u / M1
  have hp0_nn : ∀ u, 0 ≤ p0 u := fun u => div_nonneg (hπ_nn u) (le_of_lt hM1_pos)
  have hp0_ball_le1 : ∀ w : Fin n, ∑ v ∈ graphBall G w (r + 1), p0 v ≤ 1 := fun w => by
    dsimp only [p0]; rw [← Finset.sum_div]; exact (div_le_one hM1_pos).mpr (hM1_ge w)
  let L : ℝ := ∑ u : Fin n, p0 u
  have hL_eq : L = 1 / M1 := by dsimp only [L, p0]; rw [← Finset.sum_div, hπ_sum]
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  -- Define `Q := (∑ u, π u * π(B(u, 2r))) / M1`.
  let Q : ℝ := (∑ u : Fin n, π u * (∑ v ∈ graphBall G u (2 * r), π v)) / M1
  let Dmax : ℝ := 48000 * (200 * (h : ℝ)) ^ 2
  -- It suffices to show `Q ≤ 1 + 4 * (r - 1) * (2 * r + 1) * Dmax`.
  suffices hQ_le : Q ≤ 1 + 4 * ((r : ℝ) - 1) * (2 * (r : ℝ) + 1) * Dmax by
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hconst : 1 + 4 * ((r : ℝ) - 1) * (2 * (r : ℝ) + 1) * Dmax ≤
        (3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
      dsimp only [Dmax]
      have h1 : 4 * ((r : ℝ) - 1) * (2 * (r : ℝ) + 1) ≤ 10 * (r : ℝ) ^ 2 := by nlinarith
      have hr2 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      have hh2 : (4 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
      have h2 : 1 ≤ (r : ℝ) ^ 2 * (h : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hQ_le' : Q ≤ (3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2 := hQ_le.trans hconst
    exact (div_le_iff₀ hM1_pos).mp hQ_le'
  -- Proof by contradiction: assume `Q > 1 + 4 * (r - 1) * (2 * r + 1) * Dmax`.
  by_contra hQ_gt
  push Not at hQ_gt
  have hQ_gt1 : 1 < Q := by
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hprod_nn : 0 ≤ 4 * ((r : ℝ) - 1) * (2 * (r : ℝ) + 1) * Dmax := by
      have hD_nn : 0 ≤ Dmax := by dsimp only [Dmax]; positivity
      have h1 : 0 ≤ 4 * ((r : ℝ) - 1) * (2 * (r : ℝ) + 1) := by nlinarith
      exact mul_nonneg h1 hD_nn
    linarith
  -- Express `Q * L = ∑ u, ∑ v ∈ graphBall G u (2 * r), p0 u * p0 v`.
  have hQL_eq : Q * L = ∑ u : Fin n, ∑ v ∈ graphBall G u (2 * r), p0 u * p0 v := by
    dsimp only [Q, p0]
    rw [hL_eq]
    have h1 : (∑ u : Fin n, π u * ∑ v ∈ graphBall G u (2 * r), π v) / M1 * (1 / M1) =
        (∑ u : Fin n, π u * ∑ v ∈ graphBall G u (2 * r), π v) / (M1 * M1) := by ring
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => by ring
  -- Split `graphBall G u (2 * r)` into `graphBall G u (r + 1)` and shells `d ∈ [r + 2, 2 * r]`.
  let sphere (d : ℕ) (u : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun v => G.Reachable u v ∧ G.dist u v = d
  have hball_le_split : ∀ u : Fin n,
      (∑ v ∈ graphBall G u (2 * r), p0 u * p0 v) ≤
        (∑ v ∈ graphBall G u (r + 1), p0 u * p0 v) +
        ∑ d ∈ Finset.Icc (r + 2) (2 * r), ∑ v ∈ sphere d u, p0 u * p0 v := by
    intro u
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc (r + 2) (2 * r)) : Set ℕ)
        (fun d => sphere d u) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.2.symm.trans (Finset.mem_filter.mp hv2).2.2)
    have hdisj_in : Disjoint (graphBall G u (r + 1))
        ((Finset.Icc (r + 2) (2 * r)).biUnion fun d => sphere d u) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp hv2
      have h1 := (Finset.mem_filter.mp hv1).2.2
      have h2 := (Finset.mem_filter.mp hvd).2.2
      have h3 := (Finset.mem_Icc.mp hd).1
      omega
    have hsub : graphBall G u (2 * r) ⊆
        graphBall G u (r + 1) ∪ (Finset.Icc (r + 2) (2 * r)).biUnion (fun d => sphere d u) := by
      intro v hv
      have ⟨hrv, hdv⟩ := (Finset.mem_filter.mp hv).2
      by_cases hle : G.dist u v ≤ r + 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨G.dist u v, Finset.mem_Icc.mpr ⟨by omega, hdv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv, rfl⟩⟩)
    calc ∑ v ∈ graphBall G u (2 * r), p0 u * p0 v
        ≤ ∑ v ∈ graphBall G u (r + 1) ∪ (Finset.Icc (r + 2) (2 * r)).biUnion (fun d => sphere d u),
            p0 u * p0 v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => mul_nonneg (hp0_nn u) (hp0_nn v)
      _ = (∑ v ∈ graphBall G u (r + 1), p0 u * p0 v) +
            ∑ v ∈ (Finset.Icc (r + 2) (2 * r)).biUnion (fun d => sphere d u), p0 u * p0 v :=
          Finset.sum_union hdisj_in
      _ = (∑ v ∈ graphBall G u (r + 1), p0 u * p0 v) +
            ∑ d ∈ Finset.Icc (r + 2) (2 * r), ∑ v ∈ sphere d u, p0 u * p0 v := by
          rw [Finset.sum_biUnion hdisj]
  have hinner_le : ∑ u : Fin n, ∑ v ∈ graphBall G u (r + 1), p0 u * p0 v ≤ L := by
    calc ∑ u : Fin n, ∑ v ∈ graphBall G u (r + 1), p0 u * p0 v
        = ∑ u : Fin n, p0 u * ∑ v ∈ graphBall G u (r + 1), p0 v :=
          Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u : Fin n, p0 u * 1 :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hp0_ball_le1 u) (hp0_nn u)
      _ = L := by simp [L]
  have hshells_ge : (Q - 1) * L ≤
      ∑ d ∈ Finset.Icc (r + 2) (2 * r), ∑ u : Fin n, ∑ v ∈ sphere d u, p0 u * p0 v := by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hball_le_split u
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
    linarith
  -- Pigeonhole `dstar ∈ [r + 2, 2 * r]`.
  have hIcc_ne : (Finset.Icc (r + 2) (2 * r)).Nonempty :=
    ⟨r + 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨dstar, hdstar_mem, hdstar_max⟩ :=
    Finset.exists_max_image (Finset.Icc (r + 2) (2 * r))
      (fun d => ∑ u : Fin n, ∑ v ∈ sphere d u, p0 u * p0 v) hIcc_ne
  have hdstar_lo : r + 2 ≤ dstar := (Finset.mem_Icc.mp hdstar_mem).1
  have hdstar_hi : dstar ≤ 2 * r := (Finset.mem_Icc.mp hdstar_mem).2
  have hIcc_card : ((Finset.Icc (r + 2) (2 * r)).card : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.card_Icc]
    have : 2 * r + 1 - (r + 2) = r - 1 := by omega
    rw [this, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hdstar_ge : (Q - 1) * L ≤
      ((r : ℝ) - 1) * (∑ u : Fin n, ∑ v ∈ sphere dstar u, p0 u * p0 v) := by
    calc (Q - 1) * L
        ≤ ∑ d ∈ Finset.Icc (r + 2) (2 * r), ∑ u : Fin n, ∑ v ∈ sphere d u, p0 u * p0 v := hshells_ge
      _ ≤ ∑ _d ∈ Finset.Icc (r + 2) (2 * r), ∑ u : Fin n, ∑ v ∈ sphere dstar u, p0 u * p0 v :=
          Finset.sum_le_sum fun d hd => hdstar_max d hd
      _ = ((r : ℝ) - 1) * (∑ u : Fin n, ∑ v ∈ sphere dstar u, p0 u * p0 v) := by
          rw [Finset.sum_const, nsmul_eq_mul, hIcc_card]
  -- Pick canonical symmetric shortest paths `symPath u v` for all pairs at distance `dstar`.
  have hex_path : ∀ u v : Fin n, G.Reachable u v ∧ G.dist u v = dstar →
      ∃ p : G.Walk u v, p.length = dstar := fun u v ⟨hr, hd⟩ => by
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact ⟨p, hp.trans hd⟩
  -- Symmetric choice: pick via `Classical.choose` on `u < v`, reverse on `v < u`.
  let rawPath (u v : Fin n) (h : G.Reachable u v ∧ G.dist u v = dstar) : G.Walk u v :=
    Classical.choose (hex_path u v h)
  have hrawPath_len : ∀ u v h, (rawPath u v h).length = dstar := fun u v h =>
    Classical.choose_spec (hex_path u v h)
  let symPath (u v : Fin n) (h : G.Reachable u v ∧ G.dist u v = dstar) : G.Walk u v :=
    if hlt : u < v then rawPath u v h
    else (rawPath v u ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩).reverse
  have hsymPath_len : ∀ {u v} {h}, (symPath u v h).length = dstar := by
    intro u v h; dsimp only [symPath]; split_ifs
    · exact hrawPath_len u v h
    · rw [SimpleGraph.Walk.length_reverse]
      exact hrawPath_len v u ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩
  have hsymPath_rev : ∀ u v (h : G.Reachable u v ∧ G.dist u v = dstar),
      (symPath v u ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩).support =
        (symPath u v h).support.reverse := by
    intro u v h
    have huv : u ≠ v := by
      rintro rfl; simp at h; omega
    dsimp only [symPath]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [dif_neg (not_lt.mpr (le_of_lt hlt)), dif_pos hlt, SimpleGraph.Walk.support_reverse]
    · rw [dif_pos hgt, dif_neg (not_lt.mpr (le_of_lt hgt)), SimpleGraph.Walk.support_reverse,
        List.reverse_reverse]
  have hsymPath_getVert : ∀ u v (h : G.Reachable u v ∧ G.dist u v = dstar) (i : ℕ), i ≤ dstar →
      (symPath v u ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩).getVert i =
        (symPath u v h).getVert (dstar - i) := by
    intro u v h i hi
    have hvu : G.Reachable v u ∧ G.dist v u = dstar :=
      ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩
    have hp1 := SimpleGraph.Walk.getVert_eq_support_getElem
      (p := symPath v u hvu) (n := i) (by rw [hsymPath_len (h := hvu)]; exact hi)
    have hp2 := SimpleGraph.Walk.getVert_eq_support_getElem
      (p := symPath u v h) (n := dstar - i) (by rw [hsymPath_len (h := h)]; omega)
    rw [hp1, hp2]
    have hrev := hsymPath_rev u v h
    have hlen : (symPath u v h).support.length = dstar + 1 := by
      rw [SimpleGraph.Walk.length_support, hsymPath_len (h := h)]
    have hidx : (symPath u v h).support.length - 1 - i = dstar - i := by omega
    calc (symPath v u hvu).support[i]'(by
            rw [SimpleGraph.Walk.length_support, hsymPath_len (h := hvu)]; omega)
        = (symPath u v h).support.reverse[i]'(by rw [List.length_reverse, hlen]; omega) := by
          simp [hrev]
      _ = (symPath u v h).support[(symPath u v h).support.length - 1 - i]'(by rw [hlen]; omega) :=
          List.getElem_reverse (by rw [List.length_reverse, hlen]; omega)
      _ = (symPath u v h).support[dstar - i]'(by rw [hlen]; omega) := by
          congr 1
  -- Independent vertex sampling with `q x := p0 x / (2 * (dstar + 1))`.
  let q : Fin n → ℝ := fun x => p0 x / (2 * ((dstar : ℝ) + 1))
  have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (hp0_nn x) (by positivity)
  have hq_ball : ∀ w : Fin n, ∑ z ∈ graphBall G w (r + 1), q z ≤ 1 / (2 * ((dstar : ℝ) + 1)) := by
    intro w; dsimp only [q]; rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hp0_ball_le1 w) (by positivity)
  have hq1 : ∀ x, q x ≤ 1 := fun x => by
    have hmem : x ∈ graphBall G x (r + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x, by simp⟩
    have h1 : q x ≤ ∑ z ∈ graphBall G x (r + 1), q z :=
      Finset.single_le_sum (fun z _ => hq0 z) hmem
    have h2 : 1 / (2 * ((dstar : ℝ) + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    exact h1.trans ((hq_ball x).trans h2)
  -- For any `b : Fin n → Bool`, define edge predicate `isEdge b u v`.
  let forbidSet (u v : Fin n) (h : G.Reachable u v ∧ G.dist u v = dstar) : Finset (Fin n) :=
    (((symPath u v h).support.toFinset).biUnion fun x => graphBall G x (r + 1)) \ {u, v}
  have hforbid_symm : ∀ u v (h : G.Reachable u v ∧ G.dist u v = dstar),
      forbidSet v u ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩ = forbidSet u v h := by
    intro u v h
    have hsupp : (symPath v u ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩).support.toFinset
        = (symPath u v h).support.toFinset := by
      rw [hsymPath_rev u v h]; ext x; simp
    have hpair : ({v, u} : Finset (Fin n)) = {u, v} := Finset.pair_comm v u
    dsimp only [forbidSet]; rw [hsupp, hpair]
  let isEdge (b : Fin n → Bool) (u v : Fin n) : Prop :=
    ∃ h : G.Reachable u v ∧ G.dist u v = dstar,
      b u = true ∧ b v = true ∧ ∀ z ∈ forbidSet u v h, b z = false
  -- Compute expected vertex count and expected directed edge count over `b : Fin n → Bool`.
  have hE_verts : ∑ b : Fin n → Bool, boolProdWeight q b *
      ((Finset.univ.filter fun u : Fin n => b u = true).card : ℝ) =
        L / (2 * ((dstar : ℝ) + 1)) := by
    have hcard : ∀ b : Fin n → Bool,
        ((Finset.univ.filter fun u : Fin n => b u = true).card : ℝ) =
          ∑ u : Fin n, if b u = true then (1 : ℝ) else 0 := by
      intro b; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsingle : ∀ u : Fin n,
        ∑ b : Fin n → Bool, boolProdWeight q b * (if b u = true then (1 : ℝ) else 0) = q u := by
      intro u
      have heq : ∑ b : Fin n → Bool, boolProdWeight q b * (if b u = true then (1 : ℝ) else 0) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
            (∀ x ∈ ({u} : Finset (Fin n)), b x = true) ∧ (∀ x ∈ (∅ : Finset (Fin n)), b x = false)),
            boolProdWeight q b := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => by simp
      rw [heq, boolProdWeight_sum_restricted q {u} ∅ (Finset.disjoint_empty_right _)]
      simp
    simp_rw [hsingle]
    dsimp only [q, L]; rw [← Finset.sum_div]
  have hE_edges_ge : ∀ u : Fin n, ∀ v ∈ sphere dstar u,
      q u * q v / 2 ≤
        ∑ b : Fin n → Bool, boolProdWeight q b * (if isEdge b u v then (1 : ℝ) else 0) := by
    intro u v hv
    have huv_spec : G.Reachable u v ∧ G.dist u v = dstar := (Finset.mem_filter.mp hv).2
    have huv_ne : u ≠ v := by rintro rfl; simp at huv_spec; omega
    let U := forbidSet u v huv_spec
    have hdisj : Disjoint ({u, v} : Finset (Fin n)) U := Finset.disjoint_sdiff
    have hsum_U : ∑ z ∈ U, q z ≤ 1 / 2 := by
      have hsupp_card : ((symPath u v huv_spec).support.toFinset.card : ℝ) ≤ (dstar : ℝ) + 1 := by
        have h1 : (symPath u v huv_spec).support.toFinset.card ≤
            (symPath u v huv_spec).support.length :=
          List.toFinset_card_le _
        rw [SimpleGraph.Walk.length_support, hsymPath_len (h := huv_spec)] at h1
        exact_mod_cast h1
      have hsub_U : U ⊆
          ((symPath u v huv_spec).support.toFinset).biUnion fun x => graphBall G x (r + 1) :=
        Finset.sdiff_subset
      have hbiUnion_le : ∑ z ∈ ((symPath u v huv_spec).support.toFinset).biUnion
            (fun x => graphBall G x (r + 1)), q z ≤
          ∑ x ∈ (symPath u v huv_spec).support.toFinset, ∑ z ∈ graphBall G x (r + 1), q z := by
        -- Induction on finite set using `sum_union_inter`!
        generalize (symPath u v huv_spec).support.toFinset = S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hx]
          have hiu := Finset.sum_union_inter (s₁ := graphBall G x (r + 1))
            (s₂ := s.biUnion fun y => graphBall G y (r + 1)) (f := q)
          have hnn : 0 ≤ ∑ z ∈ graphBall G x (r + 1) ∩ s.biUnion (fun y => graphBall G y (r + 1)),
              q z := Finset.sum_nonneg fun z _ => hq0 z
          linarith
      calc ∑ z ∈ U, q z
          ≤ ∑ z ∈ ((symPath u v huv_spec).support.toFinset).biUnion
              (fun x => graphBall G x (r + 1)), q z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_U fun z _ _ => hq0 z
        _ ≤ ∑ x ∈ (symPath u v huv_spec).support.toFinset, ∑ z ∈ graphBall G x (r + 1), q z :=
            hbiUnion_le
        _ ≤ ∑ _x ∈ (symPath u v huv_spec).support.toFinset, (1 / (2 * ((dstar : ℝ) + 1))) :=
            Finset.sum_le_sum fun x _ => hq_ball x
        _ = ((symPath u v huv_spec).support.toFinset.card : ℝ) * (1 / (2 * ((dstar : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((dstar : ℝ) + 1) * (1 / (2 * ((dstar : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hsupp_card (by positivity)
        _ = 1 / 2 := by field_simp [show (dstar : ℝ) + 1 ≠ 0 by positivity]
    have hprod_ge : 1 / 2 ≤ ∏ z ∈ U, (1 - q z) := by
      have hb := one_sub_sum_le_prod_one_sub U q (fun z _ => hq0 z) (fun z _ => hq1 z)
      linarith
    have heq_prob : ∑ b : Fin n → Bool, boolProdWeight q b * (if isEdge b u v then (1 : ℝ) else 0) =
        q u * q v * ∏ z ∈ U, (1 - q z) := by
      have h1 : ∑ b : Fin n → Bool, boolProdWeight q b * (if isEdge b u v then (1 : ℝ) else 0) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
            (∀ x ∈ ({u, v} : Finset (Fin n)), b x = true) ∧ (∀ x ∈ U, b x = false)),
            boolProdWeight q b := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hiff : isEdge b u v ↔
            (∀ x ∈ ({u, v} : Finset (Fin n)), b x = true) ∧ (∀ x ∈ U, b x = false) := by
          constructor
          · rintro ⟨_, hbu, hbv, hz⟩
            refine ⟨fun x hx => ?_, hz⟩
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hbu
            · rw [Finset.mem_singleton.mp hx']; exact hbv
          · rintro ⟨huv', hz⟩
            exact ⟨huv_spec, huv' u (Finset.mem_insert_self _ _),
              huv' v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hz⟩
        by_cases h : isEdge b u v
        · rw [if_pos h, if_pos (hiff.mp h), mul_one]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
      rw [h1, boolProdWeight_sum_restricted q {u, v} U hdisj, Finset.prod_pair huv_ne]
    rw [heq_prob]
    nlinarith [mul_nonneg (hq0 u) (hq0 v)]
  -- Compare expected directed edges vs `Dmax * E[|S|]`.
  have hE_strict : Dmax * (∑ b : Fin n → Bool, boolProdWeight q b *
        ((Finset.univ.filter fun u : Fin n => b u = true).card : ℝ)) <
      ∑ b : Fin n → Bool, boolProdWeight q b *
        (∑ u : Fin n, ∑ v : Fin n, if isEdge b u v then (1 : ℝ) else 0) := by
    have hE_tot_ge :
        (Q - 1) / (4 * ((r : ℝ) - 1) * ((dstar : ℝ) + 1)) * (L / (2 * ((dstar : ℝ) + 1))) ≤
        ∑ b : Fin n → Bool, boolProdWeight q b *
          (∑ u : Fin n, ∑ v : Fin n, if isEdge b u v then (1 : ℝ) else 0) := by
      have hswap : ∑ b : Fin n → Bool, boolProdWeight q b *
            (∑ u : Fin n, ∑ v : Fin n, if isEdge b u v then (1 : ℝ) else 0) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ b : Fin n → Bool,
            boolProdWeight q b * (if isEdge b u v then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hswap]
      have hge1 : ∑ u : Fin n, ∑ v ∈ sphere dstar u, q u * q v / 2 ≤
          ∑ u : Fin n, ∑ v : Fin n, ∑ b : Fin n → Bool,
            boolProdWeight q b * (if isEdge b u v then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun u _ => ?_
        calc ∑ v ∈ sphere dstar u, q u * q v / 2
            ≤ ∑ v ∈ sphere dstar u, ∑ b : Fin n → Bool,
                boolProdWeight q b * (if isEdge b u v then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun v hv => hE_edges_ge u v hv
          _ ≤ ∑ v : Fin n, ∑ b : Fin n → Bool,
                boolProdWeight q b * (if isEdge b u v then (1 : ℝ) else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun v =>
                Finset.sum_nonneg fun b _ => mul_nonneg (boolProdWeight_nonneg hq0 hq1 b)
                  (by split_ifs <;> norm_num)
      have hge2 :
          (Q - 1) / (4 * ((r : ℝ) - 1) * ((dstar : ℝ) + 1)) * (L / (2 * ((dstar : ℝ) + 1))) ≤
          ∑ u : Fin n, ∑ v ∈ sphere dstar u, q u * q v / 2 := by
        have hq_pull : ∑ u : Fin n, ∑ v ∈ sphere dstar u, q u * q v / 2 =
            (∑ u : Fin n, ∑ v ∈ sphere dstar u, p0 u * p0 v) / (8 * ((dstar : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => by
            dsimp only [q]
            field_simp [show (dstar : ℝ) + 1 ≠ 0 by positivity]
            ring
        rw [hq_pull]
        have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
        have h1 : (Q - 1) * L / ((r : ℝ) - 1) ≤ ∑ u : Fin n, ∑ v ∈ sphere dstar u, p0 u * p0 v :=
          (div_le_iff₀ hr1_pos).mpr (by linarith)
        have h2 := div_le_div_of_nonneg_right h1
          (by positivity : (0 : ℝ) ≤ 8 * ((dstar : ℝ) + 1) ^ 2)
        have heq :
            (Q - 1) / (4 * ((r : ℝ) - 1) * ((dstar : ℝ) + 1)) * (L / (2 * ((dstar : ℝ) + 1))) =
            (Q - 1) * L / ((r : ℝ) - 1) / (8 * ((dstar : ℝ) + 1) ^ 2) := by
          field_simp [ne_of_gt hr1_pos, show (dstar : ℝ) + 1 ≠ 0 by positivity]
          ring
        linarith
      exact hge2.trans hge1
    rw [hE_verts]
    have hD_lt : Dmax < (Q - 1) / (4 * ((r : ℝ) - 1) * ((dstar : ℝ) + 1)) := by
      have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hdR : (dstar : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hdstar_hi
      have hd_le : (dstar : ℝ) + 1 ≤ 2 * (r : ℝ) + 1 := by linarith
      have hD_nn : 0 ≤ Dmax := by dsimp only [Dmax]; positivity
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hLfac_pos : 0 < L / (2 * ((dstar : ℝ) + 1)) := by positivity
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hD_lt hLfac_pos) hE_tot_ge
  -- Therefore some deterministic `b0 : Fin n → Bool` violates `isKhMinorFree_sum_deg_le`!
  have hex_b0 : ∃ b0 : Fin n → Bool,
      Dmax * ((Finset.univ.filter fun u : Fin n => b0 u = true).card : ℝ) <
        ∑ u : Fin n, ∑ v : Fin n, if isEdge b0 u v then (1 : ℝ) else 0 := by
    by_contra hall; push Not at hall
    have hle : ∑ b : Fin n → Bool, boolProdWeight q b *
          (∑ u : Fin n, ∑ v : Fin n, if isEdge b u v then (1 : ℝ) else 0) ≤
        Dmax * (∑ b : Fin n → Bool, boolProdWeight q b *
          ((Finset.univ.filter fun u : Fin n => b u = true).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hall b) (boolProdWeight_nonneg hq0 hq1 b)
      linarith
    linarith
  obtain ⟨b0, hb0_gt⟩ := hex_b0
  -- Build the simple graph `H0` on `S0 := {u : b0 u = true}` with adjacency `isEdge b0`.
  let S0 : Finset (Fin n) := Finset.univ.filter fun u => b0 u = true
  let eS : Fin S0.card ≃ {u : Fin n // u ∈ S0} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S0)).symm
  let H0 : SimpleGraph (Fin S0.card) :=
    { Adj := fun i j => isEdge b0 (eS i).1 (eS j).1
      symm := ⟨fun i j ⟨h, hbi, hbj, hfz⟩ =>
        ⟨⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩, hbj, hbi,
          fun z hz => hfz z (by rwa [← hforbid_symm (eS i).1 (eS j).1 h])⟩⟩
      loopless := ⟨fun i ⟨h, _⟩ => by simp at h; omega⟩ }
  -- Verify `∑ i, deg H0 i = ∑ u, ∑ v, if isEdge b0 u v then 1 else 0 > Dmax * S0.card`.
  have hH0_deg_eq : (∑ i : Fin S0.card, (deg H0 i : ℝ)) =
      ∑ u : Fin n, ∑ v : Fin n, if isEdge b0 u v then (1 : ℝ) else 0 := by
    have h1 : ∀ i : Fin S0.card, (deg H0 i : ℝ) =
        ∑ j : Fin S0.card, if isEdge b0 (eS i).1 (eS j).1 then (1 : ℝ) else 0 := by
      intro i
      unfold deg
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1
      ext j; simp [H0]
    simp_rw [h1]
    have hbi : ∀ f : Fin n → ℝ, ∑ i : Fin S0.card, f (eS i).1 = ∑ u ∈ S0, f u := fun f => by
      rw [← Finset.sum_coe_sort S0]
      exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    have h2 : ∑ i : Fin S0.card, ∑ j : Fin S0.card,
          (if isEdge b0 (eS i).1 (eS j).1 then (1 : ℝ) else 0) =
        ∑ u ∈ S0, ∑ v ∈ S0, (if isEdge b0 u v then (1 : ℝ) else 0) := by
      calc ∑ i : Fin S0.card, ∑ j : Fin S0.card,
              (if isEdge b0 (eS i).1 (eS j).1 then (1 : ℝ) else 0)
          = ∑ i : Fin S0.card, ∑ v ∈ S0, (if isEdge b0 (eS i).1 v then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ => hbi (fun v => if isEdge b0 (eS i).1 v then 1 else 0)
        _ = ∑ u ∈ S0, ∑ v ∈ S0, (if isEdge b0 u v then (1 : ℝ) else 0) :=
            hbi (fun u => ∑ v ∈ S0, if isEdge b0 u v then 1 else 0)
    rw [h2]
    have hout : ∀ u v : Fin n, (u ∉ S0 ∨ v ∉ S0) → ¬ isEdge b0 u v := by
      intro u v hor h
      rcases h with ⟨_, hbu, hbv, _⟩
      rcases hor with hu | hv
      · exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu⟩)
      · exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩)
    calc ∑ u ∈ S0, ∑ v ∈ S0, (if isEdge b0 u v then (1 : ℝ) else 0)
        = ∑ u ∈ S0, ∑ v : Fin n, (if isEdge b0 u v then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ =>
            Finset.sum_subset (Finset.subset_univ S0) fun v _ hv => if_neg (hout u v (Or.inr hv))
      _ = ∑ u : Fin n, ∑ v : Fin n, (if isEdge b0 u v then (1 : ℝ) else 0) :=
          Finset.sum_subset (Finset.subset_univ S0) fun u _ hu =>
            Finset.sum_eq_zero fun v _ => if_neg (hout u v (Or.inl hu))
  -- Hence `H0` is NOT `K_h`-minor-free (by `isKhMinorFree_sum_deg_le`)!
  have hH0_minor : IsGraphMinor (SimpleGraph.completeGraph (Fin h)) H0 := by
    by_contra hfree0
    have hle := isKhMinorFree_sum_deg_le (by omega : 1 ≤ h) hfree0
    rw [hH0_deg_eq] at hle
    dsimp only [Dmax, S0] at hb0_gt
    linarith
  -- Extract a `K_h`-minor model of `H0` and lift it to a `K_h^{(1)}`-induced-minor model of `G`!
  obtain ⟨branch, hbr_disj, hbr_conn, hbr_adj⟩ := hH0_minor
  -- Helper: canonical hub and corridor sets for `H0`.
  let m_half : ℕ := dstar / 2
  have hm_ge2 : 2 ≤ m_half := by dsimp only [m_half]; omega
  have hm_le_r : m_half ≤ r := by dsimp only [m_half]; omega
  have hdm_le_r : dstar - m_half ≤ r := by dsimp only [m_half]; omega
  have h2m_le : 2 * m_half ≤ dstar := Nat.mul_div_le dstar 2
  -- For any `H0`-adjacent `(i, j)`, `seg i j` is the prefix `{x_0, ..., x_{m_half - 1}}`.
  let seg (i j : Fin S0.card) (hij : H0.Adj i j) : Finset (Fin n) :=
    (Finset.range m_half).image fun t => (symPath (eS i).1 (eS j).1 hij.1).getVert t
  -- And `corr i j` is the middle `{x_{m_half}, x_{dstar - m_half}}` of `symPath`.
  let corr (i j : Fin S0.card) (hij : H0.Adj i j) : Finset (Fin n) :=
    {(symPath (eS i).1 (eS j).1 hij.1).getVert m_half,
     (symPath (eS i).1 (eS j).1 hij.1).getVert (dstar - m_half)}
  -- Symmetry of `corr i j`: `corr j i = corr i j`!
  have hcorr_symm : ∀ (i j : Fin S0.card) (hij : H0.Adj i j),
      corr j i hij.symm = corr i j hij := by
    intro i j hij
    dsimp only [corr]
    have h1 := hsymPath_getVert (eS i).1 (eS j).1 hij.1 m_half (by omega)
    have h2 := hsymPath_getVert (eS i).1 (eS j).1 hij.1 (dstar - m_half) (by omega)
    have hsub : dstar - (dstar - m_half) = m_half := by omega
    rw [hsub] at h2
    rw [h1, h2, Finset.pair_comm]
  -- Key property of any vertex `x` on `symPath (eS i).1 (eS j).1`:
  -- every vertex of `S0` within `G`-distance `≤ r + 1` of `x` is either `(eS i).1` or `(eS j).1`!
  have hball_only_endpts : ∀ (i j : Fin S0.card) (hij : H0.Adj i j) (t : ℕ) (ht : t ≤ dstar)
      (k : Fin S0.card),
      let x := (symPath (eS i).1 (eS j).1 hij.1).getVert t
      G.Reachable x (eS k).1 → G.dist x (eS k).1 ≤ r + 1 → k = i ∨ k = j := by
    intro i j hij t ht k x hrx hdx
    by_contra hnot; push Not at hnot
    have hk_ne_i : (eS k).1 ≠ (eS i).1 := fun h => hnot.1 (eS.injective (Subtype.ext h))
    have hk_ne_j : (eS k).1 ≠ (eS j).1 := fun h => hnot.2 (eS.injective (Subtype.ext h))
    have hx_supp : x ∈ (symPath (eS i).1 (eS j).1 hij.1).support.toFinset :=
      List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support _ _)
    have hk_forbid : (eS k).1 ∈ forbidSet (eS i).1 (eS j).1 hij.1 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx_supp,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx, hdx⟩⟩, ?_⟩
      simp [hk_ne_i, hk_ne_j]
    have hbk_false : b0 (eS k).1 = false := hij.2.2.2 (eS k).1 hk_forbid
    have hbk_true : b0 (eS k).1 = true := (Finset.mem_filter.mp (eS k).2).2
    rw [hbk_true] at hbk_false; cases hbk_false
  -- Every vertex of `branch c` (`c : Fin h`) is non-isolated in `H0` (since `2 ≤ h`)!
  have hnoniso : ∀ (c : Fin h) (i : Fin S0.card), i ∈ branch c → ∃ j : Fin S0.card, H0.Adj i j := by
    intro c i hi
    -- Pick `c' ≠ c` (exists since `2 ≤ h`), get an edge from `branch c` to `branch c'`.
    have hex_c' : ∃ c' : Fin h, c' ≠ c := by
      by_cases hc0 : c = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => by
          rw [hc0] at h; have := congrArg Fin.val h; simp at this⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hc0⟩
    obtain ⟨c', hc'ne⟩ := hex_c'
    obtain ⟨a, ha, b, hb, hab⟩ :=
      hbr_adj (show (SimpleGraph.completeGraph (Fin h)).Adj c c' from hc'ne.symm)
    obtain ⟨p⟩ := (hbr_conn c) ⟨i, hi⟩ ⟨a, ha⟩
    cases p with
    | nil => exact ⟨b, hab⟩
    | @cons _ i2 _ hstep _ => exact ⟨i2.1, hstep⟩
  -- Hub of a vertex `i` in `H0`: union of `seg i j` over all `H0`-neighbors `j` of `i`.
  let hub (i : Fin S0.card) : Finset (Fin n) :=
    (Finset.univ.filter fun j : Fin S0.card => H0.Adj i j).biUnion fun j =>
      if h : H0.Adj i j then seg i j h else ∅
  have hhub_mem_iff : ∀ (i : Fin S0.card) (a : Fin n),
      a ∈ hub i ↔ ∃ (j : Fin S0.card) (hij : H0.Adj i j), a ∈ seg i j hij := by
    intro i a
    simp only [hub, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hij, ha⟩; rw [dif_pos hij] at ha; exact ⟨j, hij, ha⟩
    · rintro ⟨j, hij, ha⟩; exact ⟨j, hij, by rwa [dif_pos hij]⟩
  -- **THE 4 EXACT PAIRWISE DISJOINTNESS & NON-ADJACENCY LEMMAS (Cases 1–4)!**
  -- Case 1: `hub i` and `hub i'` (`i ≠ i'`) are disjoint and non-adjacent in `G`.
  have hCase1 : ∀ (i i' : Fin S0.card), i ≠ i' →
      ∀ a ∈ hub i, ∀ b ∈ hub i', ¬ (a = b ∨ G.Adj a b) := by
    intro i i' hne a ha b hb hclose
    obtain ⟨j, hij, ha_seg⟩ := (hhub_mem_iff i a).mp ha
    obtain ⟨j', hi'j', hb_seg⟩ := (hhub_mem_iff i' b).mp hb
    obtain ⟨ta, hta, rfl⟩ := Finset.mem_image.mp ha_seg
    obtain ⟨tb, htb, rfl⟩ := Finset.mem_image.mp hb_seg
    have hta_lt : ta < m_half := Finset.mem_range.mp hta
    have htb_lt : tb < m_half := Finset.mem_range.mp htb
    have hda := shortest_walk_getVert_dist (symPath (eS i).1 (eS j).1 hij.1)
      (by rw [hsymPath_len (h := hij.1), hij.1.2]) ta (by rw [hsymPath_len (h := hij.1)]; omega)
    have hdb := shortest_walk_getVert_dist (symPath (eS i').1 (eS j').1 hi'j'.1)
      (by rw [hsymPath_len (h := hi'j'.1), hi'j'.1.2]) tb
      (by rw [hsymPath_len (h := hi'j'.1)]; omega)
    have hab := dist_le_one_of_eq_or_adj hclose
    have hdist_ai' : G.Reachable ((symPath (eS i).1 (eS j).1 hij.1).getVert ta) (eS i').1 ∧
        G.dist ((symPath (eS i).1 (eS j).1 hij.1).getVert ta) (eS i').1 ≤ r + 1 := by
      refine ⟨hab.1.trans hdb.1.symm, ?_⟩
      have ht := graph_dist_triangle hab.1 hdb.1.symm
      have hbi' : G.dist ((symPath (eS i').1 (eS j').1 hi'j'.1).getVert tb) (eS i').1 = tb := by
        rw [SimpleGraph.dist_comm]; exact hdb.2.1
      omega
    have hor := hball_only_endpts i j hij ta (by omega) i' hdist_ai'.1 hdist_ai'.2
    have hi'j : i' = j := hor.resolve_left hne.symm
    subst hi'j
    -- Now `dstar = G.dist (eS i).1 (eS i').1 ≤ ta + 1 + tb ≤ 2 * m_half - 1 < dstar`, absurd!
    have ht1 := graph_dist_triangle hda.1 (hab.1.trans hdb.1.symm)
    have ht2 := graph_dist_triangle hab.1 hdb.1.symm
    have hbi' : G.dist ((symPath (eS i').1 (eS j').1 hi'j'.1).getVert tb) (eS i').1 = tb := by
      rw [SimpleGraph.dist_comm]; exact hdb.2.1
    have hdi := hij.1.2
    omega
  -- Case 2: `hub i` and `corr u v` (`i ≠ u`, `i ≠ v`) are disjoint and non-adjacent in `G`.
  have hCase2 : ∀ (i u v : Fin S0.card) (huv : H0.Adj u v), i ≠ u → i ≠ v →
      ∀ a ∈ hub i, ∀ w ∈ corr u v huv, ¬ (a = w ∨ G.Adj a w) := by
    intro i u v huv hiu hiv a ha w hw hclose
    obtain ⟨j, hij, ha_seg⟩ := (hhub_mem_iff i a).mp ha
    obtain ⟨ta, hta, rfl⟩ := Finset.mem_image.mp ha_seg
    have hta_lt : ta < m_half := Finset.mem_range.mp hta
    have hda := shortest_walk_getVert_dist (symPath (eS i).1 (eS j).1 hij.1)
      (by rw [hsymPath_len (h := hij.1), hij.1.2]) ta (by rw [hsymPath_len (h := hij.1)]; omega)
    have hab := dist_le_one_of_eq_or_adj hclose
    have hdist_wi : G.Reachable w (eS i).1 ∧ G.dist w (eS i).1 ≤ r + 1 := by
      refine ⟨hab.1.symm.trans hda.1.symm, ?_⟩
      have ht := graph_dist_triangle hab.1.symm hda.1.symm
      have hwa : G.dist w ((symPath (eS i).1 (eS j).1 hij.1).getVert ta) ≤ 1 := by
        rw [SimpleGraph.dist_comm]; exact hab.2
      have hai : G.dist ((symPath (eS i).1 (eS j).1 hij.1).getVert ta) (eS i).1 = ta := by
        rw [SimpleGraph.dist_comm]; exact hda.2.1
      omega
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · have hor := hball_only_endpts u v huv m_half (by omega) i hdist_wi.1 hdist_wi.2
      exact hor.elim hiu hiv
    · rw [Finset.mem_singleton.mp hw'] at hdist_wi
      have hor := hball_only_endpts u v huv (dstar - m_half) (by omega) i hdist_wi.1 hdist_wi.2
      exact hor.elim hiu hiv
  -- Case 3: `corr u v` and `corr u' v'` for distinct edges are disjoint and non-adjacent in `G`.
  have hCase3 : ∀ (u v u' v' : Fin S0.card) (huv : H0.Adj u v) (hu'v' : H0.Adj u' v'),
      ¬ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) →
      ∀ w ∈ corr u v huv, ∀ w' ∈ corr u' v' hu'v', ¬ (w = w' ∨ G.Adj w w') := by
    intro u v u' v' huv hu'v' hne_edge w hw w' hw' hclose
    have hab := dist_le_one_of_eq_or_adj hclose
    -- Any `w' ∈ corr u' v'` has `G.dist w' (eS u').1 ≤ r` and `G.dist w' (eS v').1 ≤ r`.
    have hw'_near : (G.Reachable w' (eS u').1 ∧ G.dist w' (eS u').1 ≤ r) ∧
        (G.Reachable w' (eS v').1 ∧ G.dist w' (eS v').1 ≤ r) := by
      rcases Finset.mem_insert.mp hw' with rfl | hw''
      · have hd := shortest_walk_getVert_dist (symPath (eS u').1 (eS v').1 hu'v'.1)
          (by rw [hsymPath_len (h := hu'v'.1), hu'v'.1.2]) m_half
          (by rw [hsymPath_len (h := hu'v'.1)]; omega)
        rw [hsymPath_len (h := hu'v'.1)] at hd
        exact ⟨⟨hd.1.symm, by rw [SimpleGraph.dist_comm]; omega⟩, ⟨hd.2.2.1, by omega⟩⟩
      · rw [Finset.mem_singleton.mp hw'']
        have hd := shortest_walk_getVert_dist (symPath (eS u').1 (eS v').1 hu'v'.1)
          (by rw [hsymPath_len (h := hu'v'.1), hu'v'.1.2]) (dstar - m_half)
          (by rw [hsymPath_len (h := hu'v'.1)]; omega)
        rw [hsymPath_len (h := hu'v'.1)] at hd
        exact ⟨⟨hd.1.symm, by rw [SimpleGraph.dist_comm]; omega⟩, ⟨hd.2.2.1, by omega⟩⟩
    have hw_to_u' : G.Reachable w (eS u').1 ∧ G.dist w (eS u').1 ≤ r + 1 :=
      ⟨hab.1.trans hw'_near.1.1,
        (graph_dist_triangle hab.1 hw'_near.1.1).trans (by omega)⟩
    have hw_to_v' : G.Reachable w (eS v').1 ∧ G.dist w (eS v').1 ≤ r + 1 :=
      ⟨hab.1.trans hw'_near.2.1,
        (graph_dist_triangle hab.1 hw'_near.2.1).trans (by omega)⟩
    have hboth : (u' = u ∨ u' = v) ∧ (v' = u ∨ v' = v) := by
      rcases Finset.mem_insert.mp hw with rfl | hw''
      · exact ⟨hball_only_endpts u v huv m_half (by omega) u' hw_to_u'.1 hw_to_u'.2,
               hball_only_endpts u v huv m_half (by omega) v' hw_to_v'.1 hw_to_v'.2⟩
      · rw [Finset.mem_singleton.mp hw''] at hw_to_u' hw_to_v'
        exact ⟨hball_only_endpts u v huv (dstar - m_half) (by omega) u' hw_to_u'.1 hw_to_u'.2,
               hball_only_endpts u v huv (dstar - m_half) (by omega) v' hw_to_v'.1 hw_to_v'.2⟩
    have hu'ne : u' ≠ v' := hu'v'.ne
    rcases hboth with ⟨rfl | rfl, rfl | rfl⟩
    · exact hu'ne rfl
    · exact hne_edge (Or.inl ⟨rfl, rfl⟩)
    · exact hne_edge (Or.inr ⟨rfl, rfl⟩)
    · exact hu'ne rfl
  -- Case 4: `hub u` and `corr u v` are DISJOINT!
  have hCase4 : ∀ (u v : Fin S0.card) (huv : H0.Adj u v), Disjoint (hub u) (corr u v huv) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro a ha hw
    obtain ⟨j, huj, ha_seg⟩ := (hhub_mem_iff u a).mp ha
    obtain ⟨ta, hta, rfl⟩ := Finset.mem_image.mp ha_seg
    have hta_lt : ta < m_half := Finset.mem_range.mp hta
    have hda := shortest_walk_getVert_dist (symPath (eS u).1 (eS j).1 huj.1)
      (by rw [hsymPath_len (h := huj.1), huj.1.2]) ta (by rw [hsymPath_len (h := huj.1)]; omega)
    rcases Finset.mem_insert.mp hw with heq | hw'
    · have hdw := shortest_walk_getVert_dist (symPath (eS u).1 (eS v).1 huv.1)
        (by rw [hsymPath_len (h := huv.1), huv.1.2]) m_half
        (by rw [hsymPath_len (h := huv.1)]; omega)
      rw [← heq] at hdw
      omega
    · have heq := Finset.mem_singleton.mp hw'
      have hdw := shortest_walk_getVert_dist (symPath (eS u).1 (eS v).1 huv.1)
        (by rw [hsymPath_len (h := huv.1), huv.1.2]) (dstar - m_half)
        (by rw [hsymPath_len (h := huv.1)]; omega)
      rw [← heq] at hdw
      omega
  -- Connectivity & adjacency helpers for `hub` and `corr`:
  have hhub_self : ∀ (i : Fin S0.card), (∃ j, H0.Adj i j) → (eS i).1 ∈ hub i := by
    intro i ⟨j, hij⟩
    refine (hhub_mem_iff i _).mpr
      ⟨j, hij, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact SimpleGraph.Walk.getVert_zero _
  have hhub_conn : ∀ (i : Fin S0.card), (∃ j, H0.Adj i j) →
      (G.induce {v : Fin n | v ∈ hub i}).Connected := by
    intro i hex
    let Hset : Set (Fin n) := {v : Fin n | v ∈ hub i}
    have hi0 : (eS i).1 ∈ Hset := hhub_self i hex
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨(eS i).1, hi0⟩⟩
    have hreach0 : ∀ x : Hset,
        (G.induce Hset).Reachable ⟨(eS i).1, hi0⟩ x := by
      intro x
      obtain ⟨j, hij, hx_seg⟩ := (hhub_mem_iff i x.1).mp x.2
      obtain ⟨t, ht, hxt⟩ := Finset.mem_image.mp hx_seg
      have ht_lt : t < m_half := Finset.mem_range.mp ht
      have hstep : ∀ k : ℕ, k ≤ t →
          ∀ hk : (symPath (eS i).1 (eS j).1 hij.1).getVert k ∈ Hset,
          (G.induce Hset).Reachable ⟨(eS i).1, hi0⟩
            ⟨(symPath (eS i).1 (eS j).1 hij.1).getVert k, hk⟩ := by
        intro k
        induction k with
        | zero =>
          intro _ hk
          have heq : (⟨(eS i).1, hi0⟩ : Hset) =
              ⟨(symPath (eS i).1 (eS j).1 hij.1).getVert 0, hk⟩ :=
            Subtype.ext (SimpleGraph.Walk.getVert_zero _).symm
          rw [heq]
        | succ k ih =>
          intro hk_le hk_mem
          have hk'_mem : (symPath (eS i).1 (eS j).1 hij.1).getVert k ∈ Hset :=
            (hhub_mem_iff i _).mpr ⟨j, hij,
              Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩⟩
          have hadj : (G.induce Hset).Adj
              ⟨(symPath (eS i).1 (eS j).1 hij.1).getVert k, hk'_mem⟩
              ⟨(symPath (eS i).1 (eS j).1 hij.1).getVert (k + 1), hk_mem⟩ :=
            SimpleGraph.Walk.adj_getVert_succ _ (by rw [hsymPath_len (h := hij.1)]; omega)
          exact (ih (by omega) hk'_mem).trans hadj.reachable
      have hxt_mem : (symPath (eS i).1 (eS j).1 hij.1).getVert t ∈ Hset := hxt.symm ▸ x.2
      have hr := hstep t le_rfl hxt_mem
      have heq : (⟨(symPath (eS i).1 (eS j).1 hij.1).getVert t, hxt_mem⟩ : Hset) = x :=
        Subtype.ext hxt
      rwa [heq] at hr
    exact (hreach0 a).symm.trans (hreach0 b)
  have hcorr_conn : ∀ (u v : Fin S0.card) (huv : H0.Adj u v),
      (G.induce {x : Fin n | x ∈ corr u v huv}).Connected := by
    intro u v huv
    let Cset : Set (Fin n) := {x : Fin n | x ∈ corr u v huv}
    let x1 := (symPath (eS u).1 (eS v).1 huv.1).getVert m_half
    let x2 := (symPath (eS u).1 (eS v).1 huv.1).getVert (dstar - m_half)
    have hx1 : x1 ∈ Cset := show x1 ∈ corr u v huv from Finset.mem_insert_self _ _
    have hx2 : x2 ∈ Cset :=
      show x2 ∈ corr u v huv from Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h12 : (G.induce Cset).Reachable ⟨x1, hx1⟩ ⟨x2, hx2⟩ := by
      by_cases heven : dstar - m_half = m_half
      · have heq : (⟨x1, hx1⟩ : Cset) = ⟨x2, hx2⟩ := by
          apply Subtype.ext; dsimp only [x1, x2]; rw [heven]
        rw [heq]
      · have hsucc : dstar - m_half = m_half + 1 := by dsimp only [m_half] at heven ⊢; omega
        have hadj : (G.induce Cset).Adj ⟨x1, hx1⟩ ⟨x2, hx2⟩ := by
          change G.Adj x1 x2
          dsimp only [x1, x2]; rw [hsucc]
          exact SimpleGraph.Walk.adj_getVert_succ _ (by rw [hsymPath_len (h := huv.1)]; omega)
        exact hadj.reachable
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨x1, hx1⟩⟩
    have hax : (G.induce Cset).Reachable ⟨x1, hx1⟩ a := by
      have ha_mem : a.1 ∈ corr u v huv := a.2
      rcases Finset.mem_insert.mp ha_mem with ha | ha
      · rw [show a = ⟨x1, hx1⟩ from Subtype.ext ha]
      · rw [show a = ⟨x2, hx2⟩ from Subtype.ext (Finset.mem_singleton.mp ha)]; exact h12
    have hbx : (G.induce Cset).Reachable ⟨x1, hx1⟩ b := by
      have hb_mem : b.1 ∈ corr u v huv := b.2
      rcases Finset.mem_insert.mp hb_mem with hb | hb
      · rw [show b = ⟨x1, hx1⟩ from Subtype.ext hb]
      · rw [show b = ⟨x2, hx2⟩ from Subtype.ext (Finset.mem_singleton.mp hb)]; exact h12
    exact hax.symm.trans hbx
  have hhub_adj_corr : ∀ (u v : Fin S0.card) (huv : H0.Adj u v),
      ∃ a ∈ hub u, ∃ w ∈ corr u v huv, G.Adj a w := by
    intro u v huv
    refine ⟨(symPath (eS u).1 (eS v).1 huv.1).getVert (m_half - 1),
      (hhub_mem_iff u _).mpr
        ⟨v, huv, Finset.mem_image.mpr ⟨m_half - 1, Finset.mem_range.mpr (by omega), rfl⟩⟩,
      (symPath (eS u).1 (eS v).1 huv.1).getVert m_half,
      Finset.mem_insert_self _ _, ?_⟩
    have hm1 : (m_half - 1) + 1 = m_half := by omega
    rw [← hm1]
    exact SimpleGraph.Walk.adj_getVert_succ _ (by rw [hsymPath_len (h := huv.1)]; omega)
  -- Pick one witness edge `e_ij = (a_p, b_p)` in `H0` for each `p : Subdiv1Pair h`.
  have hex_bridge : ∀ p : Subdiv1Pair h,
      ∃ ab : Fin S0.card × Fin S0.card,
        ab.1 ∈ branch p.1.1 ∧ ab.2 ∈ branch p.1.2 ∧ H0.Adj ab.1 ab.2 := by
    intro p
    obtain ⟨a, ha, b, hb, hab⟩ :=
      hbr_adj (show (SimpleGraph.completeGraph (Fin h)).Adj p.1.1 p.1.2 from ne_of_lt p.2)
    exact ⟨(a, b), ha, hb, hab⟩
  choose brEdge hbrE1 hbrE2 hbrE_adj using hex_bridge
  -- Build the `K_h^{(1)}` branch sets directly in `G`!
  let brFin (c : Fin h) : Finset (Fin S0.card) := Finset.univ.filter fun i => i ∈ branch c
  let B_G (c : Fin h) : Finset (Fin n) :=
    (brFin c).biUnion hub ∪
      ((brFin c ×ˢ brFin c).filter fun uv => H0.Adj uv.1 uv.2).biUnion fun uv =>
        if h : H0.Adj uv.1 uv.2 then corr uv.1 uv.2 h else ∅
  let E_G (p : Subdiv1Pair h) : Finset (Fin n) := corr (brEdge p).1 (brEdge p).2 (hbrE_adj p)
  -- Membership characterization of `B_G c`.
  have hBG_mem : ∀ c x, x ∈ B_G c ↔
      (∃ i ∈ branch c, x ∈ hub i) ∨
      (∃ (u v : Fin S0.card) (huv : H0.Adj u v),
        u ∈ branch c ∧ v ∈ branch c ∧ x ∈ corr u v huv) := by
    intro c x
    simp only [B_G, brFin, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro (⟨i, hi, hxi⟩ | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, hx⟩)
      · exact Or.inl ⟨i, hi, hxi⟩
      · rw [dif_pos huv] at hx; exact Or.inr ⟨u, v, huv, hu, hv, hx⟩
    · rintro (⟨i, hi, hxi⟩ | ⟨u, v, huv, hu, hv, hx⟩)
      · exact Or.inl ⟨i, hi, hxi⟩
      · exact Or.inr ⟨(u, v), ⟨⟨hu, hv⟩, huv⟩, by rwa [dif_pos huv]⟩
  -- Helper: any vertex in `branch c` is disjoint from `branch c'` when `c ≠ c'`.
  have hbr_ne : ∀ {c c' : Fin h} {i j : Fin S0.card},
      c ≠ c' → i ∈ branch c → j ∈ branch c' → i ≠ j :=
    fun hcc hi hj hij => Set.disjoint_left.mp (hbr_disj hcc) hi (hij ▸ hj)
  -- Apply `isInducedMinorOf_subdiv1Clique_mk` to get contradiction with `hfree`!
  apply hfree
  refine isInducedMinorOf_subdiv1Clique_mk B_G E_G ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `B_G c` nonempty
    intro c
    obtain ⟨⟨i, hi⟩⟩ := (hbr_conn c).nonempty
    exact ⟨(eS i).1, (hBG_mem c _).mpr (Or.inl ⟨i, hi, hhub_self i (hnoniso c i hi)⟩)⟩
  · -- `E_G p` nonempty
    intro p; exact ⟨_, Finset.mem_insert_self _ _⟩
  · -- `B_G c` connected in `G`
    intro c
    obtain ⟨⟨i0, hi0⟩⟩ := (hbr_conn c).nonempty
    have hv0 : (eS i0).1 ∈ B_G c :=
      (hBG_mem c _).mpr (Or.inl ⟨i0, hi0, hhub_self i0 (hnoniso c i0 hi0)⟩)
    -- Lift any connected subset `S ⊆ B_G c` to reachability in `G[B_G c]`.
    have hlift_sub : ∀ (S : Finset (Fin n)), (hS : S ⊆ B_G c) →
        (G.induce {v : Fin n | v ∈ S}).Connected →
        ∀ u v : Fin n, (hu : u ∈ S) → (hv : v ∈ S) →
          (G.induce {w : Fin n | w ∈ B_G c}).Reachable ⟨u, hS hu⟩ ⟨v, hS hv⟩ := by
      intro S hS hSc u v hu hv
      obtain ⟨p⟩ := hSc ⟨u, hu⟩ ⟨v, hv⟩
      have hl : ∀ {s t : {w : Fin n // w ∈ S}} (q : (G.induce {w : Fin n | w ∈ S}).Walk s t),
          (G.induce {w : Fin n | w ∈ B_G c}).Reachable ⟨s.1, hS s.2⟩ ⟨t.1, hS t.2⟩ := by
        intro s t q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons s₁ s₂ _ hstep _ ih =>
          have hstep' : (G.induce {w : Fin n | w ∈ B_G c}).Adj ⟨s₁.1, hS s₁.2⟩ ⟨s₂.1, hS s₂.2⟩ :=
            hstep
          exact hstep'.reachable.trans ih
      exact hl p
    have hhub_sub : ∀ i, i ∈ branch c → hub i ⊆ B_G c := fun i hi x hx =>
      (hBG_mem c x).mpr (Or.inl ⟨i, hi, hx⟩)
    have hcorr_sub : ∀ u v (huv : H0.Adj u v), u ∈ branch c → v ∈ branch c → corr u v huv ⊆ B_G c :=
      fun u v huv hu hv x hx => (hBG_mem c x).mpr (Or.inr ⟨u, v, huv, hu, hv, hx⟩)
    -- Reachability between centers `(eS i).1` and `(eS j).1` for `i, j ∈ branch c`.
    have hcenters : ∀ (i j : Fin S0.card) (hi : i ∈ branch c) (hj : j ∈ branch c),
        (G.induce {w : Fin n | w ∈ B_G c}).Reachable
          ⟨(eS i).1, hhub_sub i hi (hhub_self i (hnoniso c i hi))⟩
          ⟨(eS j).1, hhub_sub j hj (hhub_self j (hnoniso c j hj))⟩ := by
      intro i j hi hj
      obtain ⟨p⟩ := (hbr_conn c) ⟨i, hi⟩ ⟨j, hj⟩
      have hwalk : ∀ {s t : {k : Fin S0.card // k ∈ branch c}}
          (q : (H0.induce (branch c)).Walk s t),
          (G.induce {w : Fin n | w ∈ B_G c}).Reachable
            ⟨(eS s.1).1, hhub_sub s.1 s.2 (hhub_self s.1 (hnoniso c s.1 s.2))⟩
            ⟨(eS t.1).1, hhub_sub t.1 t.2 (hhub_self t.1 (hnoniso c t.1 t.2))⟩ := by
        intro s t q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons s₁ s₂ _ hstep _ ih =>
          have h12 : H0.Adj s₁.1 s₂.1 := hstep
          obtain ⟨a1, ha1, w1, hw1, h_a1w1⟩ := hhub_adj_corr s₁.1 s₂.1 h12
          obtain ⟨a2, ha2, w2, hw2, h_a2w2⟩ := hhub_adj_corr s₂.1 s₁.1 h12.symm
          have hw2' : w2 ∈ corr s₁.1 s₂.1 h12 := by rwa [← hcorr_symm s₁.1 s₂.1 h12]
          have hr1 := hlift_sub (hub s₁.1) (hhub_sub s₁.1 s₁.2)
            (hhub_conn s₁.1 (hnoniso c s₁.1 s₁.2))
            (eS s₁.1).1 a1 (hhub_self s₁.1 (hnoniso c s₁.1 s₁.2)) ha1
          have hr2 : (G.induce {w : Fin n | w ∈ B_G c}).Adj
              ⟨a1, hhub_sub s₁.1 s₁.2 ha1⟩ ⟨w1, hcorr_sub s₁.1 s₂.1 h12 s₁.2 s₂.2 hw1⟩ := h_a1w1
          have hr3 := hlift_sub (corr s₁.1 s₂.1 h12) (hcorr_sub s₁.1 s₂.1 h12 s₁.2 s₂.2)
            (hcorr_conn s₁.1 s₂.1 h12) w1 w2 hw1 hw2'
          have hr4 : (G.induce {w : Fin n | w ∈ B_G c}).Adj
              ⟨w2, hcorr_sub s₁.1 s₂.1 h12 s₁.2 s₂.2 hw2'⟩
              ⟨a2, hhub_sub s₂.1 s₂.2 ha2⟩ := h_a2w2.symm
          have hr5 := hlift_sub (hub s₂.1) (hhub_sub s₂.1 s₂.2)
            (hhub_conn s₂.1 (hnoniso c s₂.1 s₂.2))
            a2 (eS s₂.1).1 ha2 (hhub_self s₂.1 (hnoniso c s₂.1 s₂.2))
          exact hr1.trans (hr2.reachable.trans (hr3.trans (hr4.reachable.trans (hr5.trans ih))))
      exact hwalk p
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨(eS i0).1, hv0⟩⟩
    have hreach0 : ∀ x : {w : Fin n // w ∈ B_G c},
        (G.induce {w : Fin n | w ∈ B_G c}).Reachable ⟨(eS i0).1, hv0⟩ x := by
      intro x
      rcases (hBG_mem c x.1).mp x.2 with ⟨i, hi, hxi⟩ | ⟨u, v, huv, hu, hv, hxc⟩
      · exact (hcenters i0 i hi0 hi).trans
          (hlift_sub (hub i) (hhub_sub i hi) (hhub_conn i (hnoniso c i hi))
            (eS i).1 x.1 (hhub_self i (hnoniso c i hi)) hxi)
      · obtain ⟨a1, ha1, w1, hw1, h_a1w1⟩ := hhub_adj_corr u v huv
        have hr1 := hcenters i0 u hi0 hu
        have hr2 := hlift_sub (hub u) (hhub_sub u hu) (hhub_conn u (hnoniso c u hu))
          (eS u).1 a1 (hhub_self u (hnoniso c u hu)) ha1
        have hr3 : (G.induce {w : Fin n | w ∈ B_G c}).Adj
            ⟨a1, hhub_sub u hu ha1⟩ ⟨w1, hcorr_sub u v huv hu hv hw1⟩ := h_a1w1
        have hr4 := hlift_sub (corr u v huv) (hcorr_sub u v huv hu hv) (hcorr_conn u v huv)
          w1 x.1 hw1 hxc
        exact hr1.trans (hr2.trans (hr3.reachable.trans hr4))
    exact (hreach0 a).symm.trans (hreach0 b)
  · -- `E_G p` connected in `G`
    intro p; exact hcorr_conn _ _ (hbrE_adj p)
  · -- `B_G c` and `B_G c'` (`c ≠ c'`) disjoint
    intro c c' hcc
    rw [Finset.disjoint_left]
    intro x hxc hxc'
    rcases (hBG_mem c x).mp hxc with ⟨i, hi, hxi⟩ | ⟨u, v, huv, hu, hv, hxc1⟩ <;>
    rcases (hBG_mem c' x).mp hxc' with ⟨j, hj, hxj⟩ | ⟨u', v', hu'v', hu', hv', hxc2⟩
    · exact hCase1 i j (hbr_ne hcc hi hj) x hxi x hxj (Or.inl rfl)
    · exact hCase2 i u' v' hu'v' (hbr_ne hcc hi hu') (hbr_ne hcc hi hv') x hxi x hxc2 (Or.inl rfl)
    · exact hCase2 j u v huv (hbr_ne hcc.symm hj hu) (hbr_ne hcc.symm hj hv)
        x hxj x hxc1 (Or.inl rfl)
    · exact hCase3 u v u' v' huv hu'v'
        (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · exact hbr_ne hcc hu hu' rfl
            · exact hbr_ne hcc hu hv' rfl) x hxc1 x hxc2 (Or.inl rfl)
  · -- `E_G p` and `E_G q` (`p ≠ q`) disjoint
    intro p q hpq
    rw [Finset.disjoint_left]
    intro x hxp hxq
    have hne_e : ¬ (((brEdge p).1 = (brEdge q).1 ∧ (brEdge p).2 = (brEdge q).2) ∨
        ((brEdge p).1 = (brEdge q).2 ∧ (brEdge p).2 = (brEdge q).1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hp1 : p.1.1 = q.1.1 := by
          by_contra hne; exact hbr_ne hne (hbrE1 p) (hbrE1 q) h1
        have hp2 : p.1.2 = q.1.2 := by
          by_contra hne; exact hbr_ne hne (hbrE2 p) (hbrE2 q) h2
        exact hpq (Subtype.ext (Prod.ext hp1 hp2))
      · have hp1 : p.1.1 = q.1.2 := by
          by_contra hne; exact hbr_ne hne (hbrE1 p) (hbrE2 q) h1
        have hp2 : p.1.2 = q.1.1 := by
          by_contra hne; exact hbr_ne hne (hbrE2 p) (hbrE1 q) h2
        have := p.2; have := q.2; omega
    exact hCase3 _ _ _ _ (hbrE_adj p) (hbrE_adj q) hne_e x hxp x hxq (Or.inl rfl)
  · -- `B_G c` and `E_G p` disjoint
    intro c p
    rw [Finset.disjoint_left]
    intro x hxc hxp
    rcases (hBG_mem c x).mp hxc with ⟨i, hi, hxi⟩ | ⟨u, v, huv, hu, hv, hxc1⟩
    · by_cases h1 : i = (brEdge p).1
      · subst h1; exact Finset.disjoint_left.mp (hCase4 _ _ (hbrE_adj p)) hxi hxp
      · by_cases h2 : i = (brEdge p).2
        · subst h2
          dsimp only [E_G] at hxp
          rw [← hcorr_symm _ _ (hbrE_adj p)] at hxp
          exact Finset.disjoint_left.mp (hCase4 _ _ (hbrE_adj p).symm) hxi hxp
        · exact hCase2 i _ _ (hbrE_adj p) h1 h2 x hxi x hxp (Or.inl rfl)
    · have hne_e : ¬ ((u = (brEdge p).1 ∧ v = (brEdge p).2) ∨
          (u = (brEdge p).2 ∧ v = (brEdge p).1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have hc1 : c = p.1.1 := by by_contra hne; exact hbr_ne hne hu (hbrE1 p) rfl
          have hc2 : c = p.1.2 := by by_contra hne; exact hbr_ne hne hv (hbrE2 p) rfl
          exact ne_of_lt p.2 (hc1.symm.trans hc2)
        · have hc1 : c = p.1.2 := by by_contra hne; exact hbr_ne hne hu (hbrE2 p) rfl
          have hc2 : c = p.1.1 := by by_contra hne; exact hbr_ne hne hv (hbrE1 p) rfl
          exact ne_of_lt p.2 (hc2.symm.trans hc1)
      exact hCase3 u v _ _ huv (hbrE_adj p) hne_e x hxc1 x hxp (Or.inl rfl)
  · -- `B_G c` and `B_G c'` (`c ≠ c'`) non-adjacent
    intro c c' hcc x hxc y hyc' hxy
    rcases (hBG_mem c x).mp hxc with ⟨i, hi, hxi⟩ | ⟨u, v, huv, hu, hv, hxc1⟩ <;>
    rcases (hBG_mem c' y).mp hyc' with ⟨j, hj, hyj⟩ | ⟨u', v', hu'v', hu', hv', hyc2⟩
    · exact hCase1 i j (hbr_ne hcc hi hj) x hxi y hyj (Or.inr hxy)
    · exact hCase2 i u' v' hu'v' (hbr_ne hcc hi hu') (hbr_ne hcc hi hv') x hxi y hyc2 (Or.inr hxy)
    · exact hCase2 j u v huv (hbr_ne hcc.symm hj hu) (hbr_ne hcc.symm hj hv)
        y hyj x hxc1 (Or.inr hxy.symm)
    · exact hCase3 u v u' v' huv hu'v'
        (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · exact hbr_ne hcc hu hu' rfl
            · exact hbr_ne hcc hu hv' rfl) x hxc1 y hyc2 (Or.inr hxy)
  · -- `E_G p` and `E_G q` (`p ≠ q`) non-adjacent
    intro p q hpq x hxp y hyq hxy
    have hne_e : ¬ (((brEdge p).1 = (brEdge q).1 ∧ (brEdge p).2 = (brEdge q).2) ∨
        ((brEdge p).1 = (brEdge q).2 ∧ (brEdge p).2 = (brEdge q).1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hp1 : p.1.1 = q.1.1 := by
          by_contra hne; exact hbr_ne hne (hbrE1 p) (hbrE1 q) h1
        have hp2 : p.1.2 = q.1.2 := by
          by_contra hne; exact hbr_ne hne (hbrE2 p) (hbrE2 q) h2
        exact hpq (Subtype.ext (Prod.ext hp1 hp2))
      · have hp1 : p.1.1 = q.1.2 := by
          by_contra hne; exact hbr_ne hne (hbrE1 p) (hbrE2 q) h1
        have hp2 : p.1.2 = q.1.1 := by
          by_contra hne; exact hbr_ne hne (hbrE2 p) (hbrE1 q) h2
        have := p.2; have := q.2; omega
    exact hCase3 _ _ _ _ (hbrE_adj p) (hbrE_adj q) hne_e x hxp y hyq (Or.inr hxy)
  · -- `B_G c` and `E_G p` adjacent iff `c = p.1.1 ∨ c = p.1.2`
    intro c p
    constructor
    · rintro ⟨x, hxc, y, hyp, hxy⟩
      by_contra hnot; push Not at hnot
      rcases (hBG_mem c x).mp hxc with ⟨i, hi, hxi⟩ | ⟨u, v, huv, hu, hv, hxc1⟩
      · exact hCase2 i _ _ (hbrE_adj p) (hbr_ne hnot.1 hi (hbrE1 p))
          (hbr_ne hnot.2 hi (hbrE2 p)) x hxi y hyp (Or.inr hxy)
      · exact hCase3 u v _ _ huv (hbrE_adj p)
          (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
              · exact hbr_ne hnot.1 hu (hbrE1 p) rfl
              · exact hbr_ne hnot.2 hu (hbrE2 p) rfl) x hxc1 y hyp (Or.inr hxy)
    · rintro (rfl | rfl)
      · obtain ⟨a, ha, w, hw, haw⟩ := hhub_adj_corr (brEdge p).1 (brEdge p).2 (hbrE_adj p)
        exact ⟨a, (hBG_mem p.1.1 a).mpr (Or.inl ⟨(brEdge p).1, hbrE1 p, ha⟩), w, hw, haw⟩
      · obtain ⟨a, ha, w, hw, haw⟩ := hhub_adj_corr (brEdge p).2 (brEdge p).1 (hbrE_adj p).symm
        exact ⟨a, (hBG_mem p.1.2 a).mpr (Or.inl ⟨(brEdge p).2, hbrE2 p, ha⟩),
          w, by dsimp only [E_G]; rwa [← hcorr_symm _ _ (hbrE_adj p)], haw⟩

end SphereMinorGamma

end Formalgo.Algorithms.DirectedSpectralCuts.Math
