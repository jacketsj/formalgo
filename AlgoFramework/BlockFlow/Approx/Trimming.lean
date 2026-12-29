import BlockFlow.Approx.FairPair
import BlockFlow.Approx.FlowFacts

/-!
# Shared definitions for cut-matching on `G[A, γ, s, t]`; the (⋆) bound (task X5)

LRW's trimming (Thm 5.12, App. B) is RETIRED (decision D19, PLAN.md): its sources violate (⋆)
and its proof has a conduit gap (`issues/X5.resolved.md`); the retired statements are in
`briefs/drafts/Trimming_retired.lean.txt`. The original header follows.

# (was) Trimming (LRW Theorem 5.12, Appendix B)

Pure mathematics about ANY `(1+ε)`-fair pair on the auxiliary graph `H = G[A, γ, s, t]` with LRW's
trimming parameters (the algorithm only obtains such a pair from the fair-cut oracle, C-X3, and
sets `B := S ∩ A`). Source: `briefs/sources/LRW25_appendix.tex.txt` §B and
`LRW25_sec5_6.tex.txt` (Thm 5.12, Claim `lem:stronger-beta` in §A).

Notation: `d = deg_{∂P_top ∪ ∂A}|_A`; `G[A]` = capacities kept on edges inside `A` (`indCap`);
`s₀(v) = c_G({v}, R)` for `v ∈ A ∖ R`; parameters `γ = εφ/2`, `sw = s₀ + εφ d`,
`tw = 12φ d|_{A∖R}`, fairness `α = 1 + ε`.

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- Capacities of the induced subgraph `G[A]`. -/
noncomputable def indCap (A : Finset (Fin n)) : Fin m → ℝ := by
  classical
  exact fun e => if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0

/-- A single weighting mixes with congestion `α`. -/
def Mixes (cap : Fin m → ℝ) (d : Fin n → ℝ) (α : ℝ) : Prop :=
  ∀ b : Fin n → ℝ, ZeroSum b → (∀ v, |b v| ≤ d v) → Routable G cap b α

/-- `d = deg_{∂P_top ∪ ∂A}` on `A`, zero outside. -/
noncomputable def dW (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (v : Fin n) : ℝ := by
  classical
  exact if v ∈ A then degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v else 0

/-- `c_G({v}, X)`: capacity between `v` and the set `X`. -/
noncomputable def capTo (X : Finset (Fin n)) (v : Fin n) : ℝ := by
  classical
  exact ∑ e with ((G.tail e = v ∧ G.head e ∈ X ∧ v ∉ X) ∨ (G.head e = v ∧ G.tail e ∈ X ∧ v ∉ X)), c e

/-- Assumption (⋄): sources `c_G({v}, V∖A)` on `A`, sinks at most `deg_{∂P_top}`, congestion `κ`. -/
def Diamond (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (κ : ℝ) : Prop := by
  classical
  exact ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ degIn G c (CrossP G Ptop) v) ∧
    Routable G c (fun v => t v - (if v ∈ A then capTo G c (univ \ A) v else 0)) κ

/-- The output set `B = S ∩ A` of a fair cut on `G[A, γ, s, t]`. -/
def trimB (A : Finset (Fin n)) (S : Finset (Fin (n + 3))) : Finset (Fin n) :=
  A.filter fun v => Fin.castAdd 3 v ∈ S

private lemma x5_degIn_ite {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (F : Fin m → Prop) [DecidablePred F] (v : Fin n) :
    degIn G c F v =
      ∑ e : Fin m,
        if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
        then c e else 0 := by
  rw [degIn]
  simp only [Finset.sum_filter]

private lemma x5_degIn_nonneg {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) (F : Fin m → Prop) [DecidablePred F] (v : Fin n) :
    0 ≤ degIn G c F v := by
  rw [x5_degIn_ite]
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact le_of_lt (hc e)
  · exact le_rfl

private lemma x5_degIn_congr {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (F F' : Fin m → Prop) [DecidablePred F] [DecidablePred F']
    (h : ∀ e, F e ↔ F' e) (v : Fin n) :
    degIn G c F v = degIn G c F' v := by
  classical
  rw [x5_degIn_ite, x5_degIn_ite]
  apply Finset.sum_congr rfl
  intro e _
  have hcnd : (F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
      (G.head e = v ∧ G.tail e ≠ v))) ↔
      (F' e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
        (G.head e = v ∧ G.tail e ≠ v))) := by
    rw [h e]
  by_cases hp : F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
      (G.head e = v ∧ G.tail e ≠ v))
  · rw [if_pos hp, if_pos (hcnd.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (hcnd.mpr hq))]

private lemma x5_degIn_mono {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) {F1 F2 : Fin m → Prop} [DecidablePred F1] [DecidablePred F2]
    (h : ∀ e, F1 e → F2 e) (v : Fin n) :
    degIn G c F1 v ≤ degIn G c F2 v := by
  classical
  rw [x5_degIn_ite, x5_degIn_ite]
  apply Finset.sum_le_sum
  intro e _
  by_cases h1 : F1 e ∧
      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
  · rw [if_pos h1, if_pos ⟨h e h1.1, h1.2⟩]
  · rw [if_neg h1]
    split_ifs
    · exact le_of_lt (hc e)
    · exact le_rfl

private lemma x5_degIn_or_le {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) (F1 F2 : Fin m → Prop) [DecidablePred F1] [DecidablePred F2]
    (v : Fin n) :
    degIn G c (fun e => F1 e ∨ F2 e) v ≤ degIn G c F1 v + degIn G c F2 v := by
  classical
  rw [x5_degIn_ite, x5_degIn_ite, x5_degIn_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have hpos : 0 ≤ c e := le_of_lt (hc e)
  by_cases h1 : F1 e <;> by_cases h2 : F2 e <;>
    by_cases hi : ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)) <;>
    simp [h1, h2, hi] <;> linarith

private lemma x5_sum_degIn_eq_edge {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (F : Fin m → Prop) [DecidablePred F] (S : Finset (Fin n)) :
    ∑ v ∈ S, degIn G c F v =
      ∑ e : Fin m, if F e ∧ G.tail e ≠ G.head e then
        c e * ((if G.tail e ∈ S then (1 : ℝ) else 0) +
          (if G.head e ∈ S then 1 else 0)) else 0 := by
  classical
  calc
    ∑ v ∈ S, degIn G c F v
        = ∑ v ∈ S, ∑ e : Fin m,
            if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
              (G.head e = v ∧ G.tail e ≠ v)) then c e else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [x5_degIn_ite]
    _ = ∑ e : Fin m, ∑ v ∈ S,
            if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
              (G.head e = v ∧ G.tail e ≠ v)) then c e else 0 := Finset.sum_comm
    _ = ∑ e : Fin m, if F e ∧ G.tail e ≠ G.head e then
        c e * ((if G.tail e ∈ S then (1 : ℝ) else 0) +
          (if G.head e ∈ S then 1 else 0)) else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases hF : F e
          · by_cases hne : G.tail e = G.head e
            · have hzero : ∀ v ∈ S, ¬ (F e ∧
                  ((G.tail e = v ∧ G.head e ≠ v) ∨
                    (G.head e = v ∧ G.tail e ≠ v))) := by
                intro v _ hcond
                rcases hcond.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h2 (hne ▸ h1)
                · exact h2 (hne.symm ▸ h1)
              have hsum0 : (∑ v ∈ S,
                    if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                      (G.head e = v ∧ G.tail e ≠ v)) then c e else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro v hv
                rw [if_neg (hzero v hv)]
              rw [hsum0]
              simp [hF, hne]
            · have hnd : G.tail e ≠ G.head e := hne
              have htailne : G.head e ≠ G.tail e := Ne.symm hne
              have hterm : ∀ v,
                  (if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                    (G.head e = v ∧ G.tail e ≠ v)) then c e else 0) =
                  (if v = G.tail e then c e else 0) +
                    (if v = G.head e then c e else 0) := by
                intro v
                by_cases h1 : v = G.tail e <;> by_cases h2 : v = G.head e
                · exfalso
                  exact hne (h1.symm.trans h2)
                · have hcnd : F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                      (G.head e = v ∧ G.tail e ≠ v)) := by
                    refine ⟨hF, Or.inl ⟨h1.symm, ?_⟩⟩
                    intro hh; exact h2 hh.symm
                  rw [if_pos hcnd, if_pos h1, if_neg h2]
                  ring
                · have hcnd : F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                      (G.head e = v ∧ G.tail e ≠ v)) := by
                    refine ⟨hF, Or.inr ⟨h2.symm, ?_⟩⟩
                    intro hh; exact h1 hh.symm
                  rw [if_pos hcnd, if_neg h1, if_pos h2]
                  ring
                · have htne : G.tail e ≠ v := fun hh => h1 hh.symm
                  have hhne : G.head e ≠ v := fun hh => h2 hh.symm
                  have hcnd : ¬ (F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                      (G.head e = v ∧ G.tail e ≠ v))) := by
                    rintro ⟨_, h⟩
                    rcases h with ⟨h', _⟩ | ⟨h', _⟩
                    · exact htne h'
                    · exact hhne h'
                  rw [if_neg hcnd, if_neg h1, if_neg h2]
                  ring
              have hsum_eq : (∑ v ∈ S,
                    if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                      (G.head e = v ∧ G.tail e ≠ v)) then c e else 0) =
                  (if G.tail e ∈ S then c e else 0) +
                    (if G.head e ∈ S then c e else 0) := by
                calc
                  ∑ v ∈ S, (if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                        (G.head e = v ∧ G.tail e ≠ v)) then c e else 0)
                      = ∑ v ∈ S, ((if v = G.tail e then c e else 0) +
                          (if v = G.head e then c e else 0)) := by
                        apply Finset.sum_congr rfl
                        intro v _
                        exact hterm v
                  _ = (∑ v ∈ S, if v = G.tail e then c e else 0) +
                        (∑ v ∈ S, if v = G.head e then c e else 0) :=
                      Finset.sum_add_distrib
                  _ = (if G.tail e ∈ S then c e else 0) +
                        (if G.head e ∈ S then c e else 0) := by
                        rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
              rw [if_pos ⟨hF, hnd⟩, hsum_eq]
              by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
                simp [ht, hh] <;> ring
          · have hsum0 : (∑ v ∈ S,
                  if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨
                    (G.head e = v ∧ G.tail e ≠ v)) then c e else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro v _
              rw [if_neg]
              exact fun h => hF h.1
            rw [hsum0]
            simp [hF]

private lemma x5_sum_degIn_crossS_le {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) (A S : Finset (Fin n)) (hSA : S ⊆ A) :
    ∑ v ∈ S, degIn G c (fun e => G.Crosses A e) v ≤ G.boundary c S := by
  classical
  rw [x5_sum_degIn_eq_edge]
  unfold Digraph.boundary
  apply Finset.sum_le_sum
  intro e _
  by_cases hA : G.Crosses A e
  · have hne : G.tail e ≠ G.head e := by
      rcases hA with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · intro h; exact hh (h ▸ ht)
      · intro h; exact ht (h ▸ hh)
    have hcoef : (if G.tail e ∈ S then (1 : ℝ) else 0) +
        (if G.head e ∈ S then 1 else 0) =
        if G.Crosses S e then 1 else 0 := by
      rcases hA with ⟨htA, hhA⟩ | ⟨htA, hhA⟩
      · have hnotS : G.head e ∉ S := fun h => hhA (hSA h)
        have hcross : G.Crosses S e ↔ G.tail e ∈ S := by
          constructor
          · intro h; rcases h with ⟨ht, _⟩ | ⟨_, hh⟩
            · exact ht
            · exact absurd hh hnotS
          · intro ht; exact Or.inl ⟨ht, hnotS⟩
        by_cases htS : G.tail e ∈ S <;> simp [htS, hnotS, hcross]
      · have hnotS : G.tail e ∉ S := fun h => htA (hSA h)
        have hcross : G.Crosses S e ↔ G.head e ∈ S := by
          constructor
          · intro h; rcases h with ⟨ht, _⟩ | ⟨_, hh⟩
            · exact absurd ht hnotS
            · exact hh
          · intro hh; exact Or.inr ⟨hnotS, hh⟩
        by_cases hhS : G.head e ∈ S <;> simp [hhS, hnotS, hcross]
    rw [if_pos ⟨hA, hne⟩, hcoef]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  · rw [if_neg (fun h => hA h.1)]
    split_ifs
    · exact le_of_lt (hc e)
    · exact le_rfl

private lemma x5_sum_degIn_crossP_le_boundary {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L)
    (C : Finset (Fin n)) (hC : C ∈ cutFamily P L) :
    ∑ v ∈ C, degIn G c (CrossP G (P (L - 1))) v ≤ G.boundary c C := by
  classical
  unfold cutFamily at hC
  rcases Finset.mem_image.mp hC with ⟨⟨i, v0⟩, hmem, hCeq⟩
  rw [Finset.mem_product] at hmem
  have hi : i < L := Finset.mem_range.mp hmem.1
  rw [← hCeq]
  let C0 := refCluster P L i v0
  have hle : ∑ u ∈ C0, degIn G c (CrossP G (P (L - 1))) u ≤
      ∑ u ∈ C0, degIn G c (CrossR G P L i) u := by
    apply Finset.sum_le_sum
    intro u _
    apply x5_degIn_mono G c hc
    intro e he
    exact ⟨L - 1, by simp only [Finset.mem_Ico]; omega, he⟩
  exact le_trans hle (le_of_eq (sum_degR_cluster G c P L i v0))

private lemma x5_capTo_eq_ite {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (X : Finset (Fin n)) (v : Fin n) :
    capTo G c X v =
      ∑ e : Fin m,
        if ((G.tail e = v ∧ G.head e ∈ X ∧ v ∉ X) ∨
          (G.head e = v ∧ G.tail e ∈ X ∧ v ∉ X)) then c e else 0 := by
  classical
  unfold capTo
  simp only [Finset.sum_filter]

private lemma x5_sum_capTo_univ_sdiff {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (A S : Finset (Fin n)) (hSA : S ⊆ A) :
    ∑ v ∈ S, capTo G c (univ \ A) v =
      ∑ e : Fin m,
        if ((G.tail e ∈ S ∧ G.head e ∉ A) ∨ (G.head e ∈ S ∧ G.tail e ∉ A))
        then c e else 0 := by
  classical
  have hmem : ∀ x : Fin n, x ∈ (univ \ A : Finset (Fin n)) ↔ x ∉ A := by
    intro x; simp
  have hcap : ∀ v ∈ S, capTo G c (univ \ A) v =
      ∑ e : Fin m,
        if ((G.tail e = v ∧ G.head e ∉ A) ∨ (G.head e = v ∧ G.tail e ∉ A))
        then c e else 0 := by
    intro v hv
    have hvA : v ∈ A := hSA hv
    have hvnot : v ∉ (univ \ A : Finset (Fin n)) := fun h => (hmem v).mp h hvA
    rw [x5_capTo_eq_ite]
    apply Finset.sum_congr rfl
    intro e _
    have hcond : ((G.tail e = v ∧ G.head e ∈ univ \ A ∧ v ∉ univ \ A) ∨
          (G.head e = v ∧ G.tail e ∈ univ \ A ∧ v ∉ univ \ A)) ↔
        ((G.tail e = v ∧ G.head e ∉ A) ∨ (G.head e = v ∧ G.tail e ∉ A)) := by
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
        · exact Or.inl ⟨h1, (hmem _).mp h2⟩
        · exact Or.inr ⟨h1, (hmem _).mp h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, (hmem _).mpr h2, hvnot⟩
        · exact Or.inr ⟨h1, (hmem _).mpr h2, hvnot⟩
    by_cases hcnd : ((G.tail e = v ∧ G.head e ∉ A) ∨
        (G.head e = v ∧ G.tail e ∉ A))
    · rw [if_pos (hcond.mpr hcnd), if_pos hcnd]
    · rw [if_neg (fun h => hcnd (hcond.mp h)), if_neg hcnd]
  rw [Finset.sum_congr rfl hcap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases htS : G.tail e ∈ S <;> by_cases hhS : G.head e ∈ S
  · have htA : G.tail e ∈ A := hSA htS
    have hhA : G.head e ∈ A := hSA hhS
    have hsum0 : (∑ v ∈ S,
        if ((G.tail e = v ∧ G.head e ∉ A) ∨
          (G.head e = v ∧ G.tail e ∉ A)) then c e else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h hhA
      · exact h htA
    rw [hsum0]
    simp [htS, hhS, htA, hhA]
  · have htA : G.tail e ∈ A := hSA htS
    have hnotA : ¬ G.tail e ∉ A := not_not.mpr htA
    by_cases hhA : G.head e ∉ A
    · have hcond : ∀ v ∈ S,
          (((G.tail e = v ∧ G.head e ∉ A) ∨
            (G.head e = v ∧ G.tail e ∉ A)) ↔ v = G.tail e) := by
        intro v hv
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h1.symm
          · exact absurd (h1 ▸ hv) hhS
        · intro hvt
          exact Or.inl ⟨hvt.symm, hhA⟩
      have hsum : (∑ v ∈ S,
          if ((G.tail e = v ∧ G.head e ∉ A) ∨
            (G.head e = v ∧ G.tail e ∉ A)) then c e else 0) =
          ∑ v ∈ S, if v = G.tail e then c e else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hvt : v = G.tail e
        · rw [if_pos ((hcond v hv).mpr hvt), if_pos hvt]
        · rw [if_neg (fun h => hvt ((hcond v hv).mp h)), if_neg hvt]
      rw [hsum, Finset.sum_ite_eq']
      simp [htS, hhS, hhA]
    · have hsum0 : (∑ v ∈ S,
          if ((G.tail e = v ∧ G.head e ∉ A) ∨
            (G.head e = v ∧ G.tail e ∉ A)) then c e else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact hhA h
        · exact hnotA h
      rw [hsum0]
      simp [htS, hhS, hhA]
  · have hhA : G.head e ∈ A := hSA hhS
    have hnotA : ¬ G.head e ∉ A := not_not.mpr hhA
    by_cases htA : G.tail e ∉ A
    · have hcond : ∀ v ∈ S,
          (((G.tail e = v ∧ G.head e ∉ A) ∨
            (G.head e = v ∧ G.tail e ∉ A)) ↔ v = G.head e) := by
        intro v hv
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact absurd (h1 ▸ hv) htS
          · exact h1.symm
        · intro hvhead
          exact Or.inr ⟨hvhead.symm, htA⟩
      have hsum : (∑ v ∈ S,
          if ((G.tail e = v ∧ G.head e ∉ A) ∨
            (G.head e = v ∧ G.tail e ∉ A)) then c e else 0) =
          ∑ v ∈ S, if v = G.head e then c e else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hvh : v = G.head e
        · rw [if_pos ((hcond v hv).mpr hvh), if_pos hvh]
        · rw [if_neg (fun h => hvh ((hcond v hv).mp h)), if_neg hvh]
      rw [hsum, Finset.sum_ite_eq']
      simp [htS, hhS, htA]
    · have hsum0 : (∑ v ∈ S,
          if ((G.tail e = v ∧ G.head e ∉ A) ∨
            (G.head e = v ∧ G.tail e ∉ A)) then c e else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact hnotA h
        · exact htA h
      rw [hsum0]
      simp [htS, hhS, htA]
  · have hsum0 : (∑ v ∈ S,
        if ((G.tail e = v ∧ G.head e ∉ A) ∨
          (G.head e = v ∧ G.tail e ∉ A)) then c e else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [if_neg]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact htS (h1 ▸ hv)
      · exact hhS (h1 ▸ hv)
    rw [hsum0]
    simp [htS, hhS]
private lemma x5_sum_degIn_crossS_eq_capTo {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (A S : Finset (Fin n)) (hSA : S ⊆ A) :
    ∑ v ∈ S, degIn G c (fun e => G.Crosses A e) v =
      ∑ v ∈ S, capTo G c (univ \ A) v := by
  classical
  rw [x5_sum_degIn_eq_edge, x5_sum_capTo_univ_sdiff G c A S hSA]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hA : G.Crosses A e
  · have hne : G.tail e ≠ G.head e := by
      rcases hA with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · intro h; exact hh (h ▸ ht)
      · intro h; exact ht (h ▸ hh)
    have hAkeep : G.Crosses A e := hA
    rcases hA with ⟨htA, hhA⟩ | ⟨htA, hhA⟩
    · have hhS : G.head e ∉ S := fun h => hhA (hSA h)
      by_cases htS : G.tail e ∈ S
      · have hcond : (G.tail e ∈ S ∧ G.head e ∉ A) ∨
            (G.head e ∈ S ∧ G.tail e ∉ A) := Or.inl ⟨htS, hhA⟩
        rw [if_pos ⟨hAkeep, hne⟩, if_pos hcond]
        simp [htS, hhS]
      · have hcond : ¬ ((G.tail e ∈ S ∧ G.head e ∉ A) ∨
            (G.head e ∈ S ∧ G.tail e ∉ A)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact htS h
          · exact hhS h
        rw [if_pos ⟨hAkeep, hne⟩, if_neg hcond]
        simp [htS, hhS]
    · have htS : G.tail e ∉ S := fun h => htA (hSA h)
      by_cases hhS : G.head e ∈ S
      · have hcond : (G.tail e ∈ S ∧ G.head e ∉ A) ∨
            (G.head e ∈ S ∧ G.tail e ∉ A) := Or.inr ⟨hhS, htA⟩
        rw [if_pos ⟨hAkeep, hne⟩, if_pos hcond]
        simp [htS, hhS]
      · have hcond : ¬ ((G.tail e ∈ S ∧ G.head e ∉ A) ∨
            (G.head e ∈ S ∧ G.tail e ∉ A)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact htS h
          · exact hhS h
        rw [if_pos ⟨hAkeep, hne⟩, if_neg hcond]
        simp [htS, hhS]
  · have hcond : ¬ ((G.tail e ∈ S ∧ G.head e ∉ A) ∨
        (G.head e ∈ S ∧ G.tail e ∉ A)) := by
      rintro (⟨htS, hhA⟩ | ⟨hhS, htA⟩)
      · exact hA (Or.inl ⟨hSA htS, hhA⟩)
      · exact hA (Or.inr ⟨htA, hSA hhS⟩)
    rw [if_neg (fun h => hA h.1), if_neg hcond]

private lemma x5_dW_sum_le {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L)
    (A C : Finset (Fin n)) (hC : C ∈ cutFamily P L) :
    ∑ v ∈ C ∩ A, dW G c (P (L - 1)) A v ≤
      G.boundary c C + ∑ v ∈ C ∩ A, capTo G c (univ \ A) v := by
  classical
  let S := C ∩ A
  have hSA : S ⊆ A := Finset.inter_subset_right
  have hcongr : ∀ v ∈ S, dW G c (P (L - 1)) A v =
      degIn G c (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) v := by
    intro v hv
    have hvA : v ∈ A := hSA hv
    unfold dW
    rw [if_pos hvA]
    exact x5_degIn_congr G c
      (fun e => CrossP G (P (L - 1)) e ∨ CrossS G A e)
      (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e)
      (by intro e; rfl) v
  calc
    ∑ v ∈ S, dW G c (P (L - 1)) A v
        = ∑ v ∈ S, degIn G c (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) v :=
          Finset.sum_congr rfl hcongr
    _ ≤ ∑ v ∈ S, (degIn G c (CrossP G (P (L - 1))) v +
          degIn G c (fun e => G.Crosses A e) v) := by
          apply Finset.sum_le_sum
          intro v _
          exact x5_degIn_or_le G c hc _ _ v
    _ = (∑ v ∈ S, degIn G c (CrossP G (P (L - 1))) v) +
          (∑ v ∈ S, degIn G c (fun e => G.Crosses A e) v) := Finset.sum_add_distrib
    _ = (∑ v ∈ S, degIn G c (CrossP G (P (L - 1))) v) +
          (∑ v ∈ S, capTo G c (univ \ A) v) := by
          rw [x5_sum_degIn_crossS_eq_capTo G c A S hSA]
    _ ≤ G.boundary c C + ∑ v ∈ S, capTo G c (univ \ A) v := by
          have hsub : ∑ v ∈ S, degIn G c (CrossP G (P (L - 1))) v ≤
                ∑ v ∈ C, degIn G c (CrossP G (P (L - 1))) v := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro v hv
                exact (Finset.mem_inter.mp hv).1
              · intro v _ _
                exact x5_degIn_nonneg G c hc _ v
          exact add_le_add (le_trans hsub
            (x5_sum_degIn_crossP_le_boundary G c hc hL C hC)) le_rfl

-- Sketch: Sum the divergence over the cut. Internal terms cancel and each crossing edge
-- contributes at most its capacity times the congestion.
theorem cutDemand_le_of_routable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    {b : Fin n → ℝ} {κ : ℝ}
    (hf : Routable G c b κ) (S : Finset (Fin n)) :
    |cutDemand b S| ≤ κ * G.boundary c S := by
  classical
  rcases hf with ⟨f, hfdiv, hfb⟩
  have hsum : cutDemand b S =
      ∑ e : Fin m, ((if G.head e ∈ S then f e else 0) -
        (if G.tail e ∈ S then f e else 0)) := by
    unfold cutDemand
    rw [show b = fun v => G.inflow f v from funext fun v => (hfdiv v).symm]
    unfold Digraph.inflow
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_sub_distrib]
    congr 1
    · by_cases hh : G.head e ∈ S
      · rw [if_pos hh, Finset.sum_eq_single (G.head e)]
        · simp
        · intro v _ hv; simp [show G.head e ≠ v from fun h => hv h.symm]
        · intro hnot; exact absurd hh hnot
      · rw [if_neg hh]
        apply Finset.sum_eq_zero
        intro v hv
        have hne : G.head e ≠ v := fun h => hh (h ▸ hv)
        simp [hne]
    · by_cases ht : G.tail e ∈ S
      · rw [if_pos ht, Finset.sum_eq_single (G.tail e)]
        · simp
        · intro v _ hv; simp [show G.tail e ≠ v from fun h => hv h.symm]
        · intro hnot; exact absurd ht hnot
      · rw [if_neg ht]
        apply Finset.sum_eq_zero
        intro v hv
        have hne : G.tail e ≠ v := fun h => ht (h ▸ hv)
        simp [hne]
  have hcross_eq : (∑ e : Fin m, ((if G.head e ∈ S then f e else 0) -
        (if G.tail e ∈ S then f e else 0))) =
      ∑ e : Fin m, if G.Crosses S e then
        (if G.tail e ∈ S then -f e else f e) else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    unfold Digraph.Crosses
    by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
      simp [ht, hh]
  calc
    |cutDemand b S|
        = |∑ e : Fin m, if G.Crosses S e then
            (if G.tail e ∈ S then -f e else f e) else 0| := by
            rw [hsum, hcross_eq]
    _ ≤ ∑ e : Fin m, |if G.Crosses S e then
            (if G.tail e ∈ S then -f e else f e) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin m, if G.Crosses S e then κ * c e else 0 := by
          apply Finset.sum_le_sum
          intro e _
          by_cases hx : G.Crosses S e
          · rw [if_pos hx, if_pos hx]
            rcases hx with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · have hterm : (if G.tail e ∈ S then -f e else f e) = -f e := by
                rw [if_pos ht]
              rw [hterm, abs_neg]
              exact hfb e
            · have hterm : (if G.tail e ∈ S then -f e else f e) = f e := by
                rw [if_neg ht]
              rw [hterm]
              exact hfb e
          · rw [if_neg hx, if_neg hx]
            simp
    _ = κ * G.boundary c S := by
          unfold Digraph.boundary
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> ring


private lemma x5_boundary_inter_le {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) (A C : Finset (Fin n)) :
    G.boundary c (C ∩ A) ≤ G.boundary c C +
      ∑ v ∈ C ∩ A, capTo G c (univ \ A) v := by
  classical
  let S := C ∩ A
  have hSA : S ⊆ A := Finset.inter_subset_right
  have hSC : S ⊆ C := Finset.inter_subset_left
  rw [x5_sum_capTo_univ_sdiff G c A S hSA]
  unfold Digraph.boundary
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have hcpos : 0 < c e := hc e
  by_cases hS : G.Crosses S e
  · rw [if_pos hS]
    rcases hS with ⟨htS, hhS⟩ | ⟨htS, hhS⟩
    · have htC : G.tail e ∈ C := hSC htS
      by_cases hhC : G.head e ∈ C
      · have hhA : G.head e ∉ A := by
          intro hA
          exact hhS (Finset.mem_inter.mpr ⟨hhC, hA⟩)
        have hconn : (G.tail e ∈ S ∧ G.head e ∉ A) ∨
            (G.head e ∈ S ∧ G.tail e ∉ A) := Or.inl ⟨htS, hhA⟩
        by_cases hcrossC : G.Crosses C e
        · rw [if_pos hcrossC, if_pos hconn]; linarith
        · rw [if_neg hcrossC, if_pos hconn]; linarith
      · have hcrossC : G.Crosses C e := Or.inl ⟨htC, hhC⟩
        rw [if_pos hcrossC]
        split_ifs <;> linarith
    · have hhC : G.head e ∈ C := hSC hhS
      by_cases htC : G.tail e ∈ C
      · have htA : G.tail e ∉ A := by
          intro hA
          exact htS (Finset.mem_inter.mpr ⟨htC, hA⟩)
        have hconn : (G.tail e ∈ S ∧ G.head e ∉ A) ∨
            (G.head e ∈ S ∧ G.tail e ∉ A) := Or.inr ⟨hhS, htA⟩
        by_cases hcrossC : G.Crosses C e
        · rw [if_pos hcrossC, if_pos hconn]; linarith
        · rw [if_neg hcrossC, if_pos hconn]; linarith
      · have hcrossC : G.Crosses C e := Or.inr ⟨htC, hhC⟩
        rw [if_pos hcrossC]
        split_ifs <;> linarith
  · rw [if_neg hS]
    split_ifs <;> linarith

private lemma x5_diamond_source_le {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L)
    (A : Finset (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hdia : Diamond G c (P (L - 1)) A κ)
    (C : Finset (Fin n)) (hC : C ∈ cutFamily P L) :
    ∑ v ∈ C ∩ A, capTo G c (univ \ A) v ≤ (κ + 1) * G.boundary c C := by
  classical
  rcases hdia with ⟨t, ht, f, hfdiv, hfb⟩
  let b : Fin n → ℝ := fun v =>
    t v - (if v ∈ A then capTo G c (univ \ A) v else 0)
  have hcut := cutDemand_le_of_routable G c (b := b) ⟨f, hfdiv, hfb⟩ C
  have hsrc_eq : (∑ v ∈ C, (if v ∈ A then capTo G c (univ \ A) v else 0)) =
      ∑ v ∈ C ∩ A, capTo G c (univ \ A) v := by
    have hfilter : C.filter (fun v => v ∈ A) = C ∩ A := by
      ext v
      simp [Finset.mem_inter]
    rw [← Finset.sum_filter, hfilter]
  have hbc : cutDemand b C =
      (∑ v ∈ C, t v) -
        (∑ v ∈ C, if v ∈ A then capTo G c (univ \ A) v else 0) := by
    unfold cutDemand
    dsimp [b]
    rw [Finset.sum_sub_distrib]
  have hsource : (∑ v ∈ C ∩ A, capTo G c (univ \ A) v) =
      (∑ v ∈ C, t v) - cutDemand b C := by
    rw [← hsrc_eq, hbc]
    ring
  have htC : (∑ v ∈ C, t v) ≤ G.boundary c C := by
    have hle : (∑ v ∈ C, t v) ≤
        ∑ v ∈ C, degIn G c (CrossP G (P (L - 1))) v := by
      apply Finset.sum_le_sum
      intro v _
      exact (ht v).2
    exact le_trans hle (x5_sum_degIn_crossP_le_boundary G c hc hL C hC)
  have hsource_le : (∑ v ∈ C ∩ A, capTo G c (univ \ A) v) ≤
      (∑ v ∈ C, t v) + |cutDemand b C| := by
    rw [hsource]
    have hneg : -|cutDemand b C| ≤ cutDemand b C := neg_abs_le _
    linarith
  have hfin : (∑ v ∈ C, t v) + |cutDemand b C| ≤
      G.boundary c C + κ * G.boundary c C :=
    add_le_add htC hcut
  have hfin2 : G.boundary c C + κ * G.boundary c C =
      (κ + 1) * G.boundary c C := by ring
  exact le_trans hsource_le (le_trans hfin (le_of_eq hfin2))

/-- Bounds shared by the auxiliary graphs of the game and the final fair cut. -/
-- Sketch: Sum the exterior routing over C. Its sink is bounded by top degree and
-- its net outflow by κ times the cut. Add the remaining top or internal boundary.
theorem diamond_cut_bounds {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L)
    (hc : ∀ e, 0 < c e) (A : Finset (Fin n)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hdia : Diamond G c (P (L - 1)) A κ) (C : Finset (Fin n)) (hC : C ∈ cutFamily P L) :
    cutDemand (dW G c (P (L - 1)) A) (C ∩ A) ≤ (κ + 2) * G.boundary c C ∧
      G.boundary c (C ∩ A) ≤ (κ + 2) * G.boundary c C := by
  let d := dW G c (P (L - 1)) A
  let S := C ∩ A
  have hsource := x5_diamond_source_le G c hc hL A hκ hdia C hC
  have hdW_le := x5_dW_sum_le G c hc hL A C hC
  have hd_sum_cap : ∑ v ∈ S, d v ≤ G.boundary c C +
      ∑ v ∈ S, capTo G c (univ \ A) v := by
    simpa [d, S] using hdW_le
  have hd_sum : ∑ v ∈ S, d v ≤ (κ + 2) * G.boundary c C := by
    have h4 : G.boundary c C + (κ + 1) * G.boundary c C =
        (κ + 2) * G.boundary c C := by ring
    linarith [hd_sum_cap, hsource]
  have hbS_le : G.boundary c S ≤ (κ + 2) * G.boundary c C := by
    have h1 := x5_boundary_inter_le G c hc A C
    have h2 : G.boundary c S ≤ G.boundary c C +
        ∑ v ∈ S, capTo G c (univ \ A) v := by simpa [S] using h1
    have h3 : G.boundary c S ≤ G.boundary c C + (κ + 1) * G.boundary c C := by
      linarith [h2, hsource]
    have h4 : G.boundary c C + (κ + 1) * G.boundary c C =
        (κ + 2) * G.boundary c C := by ring
    exact le_trans h3 (le_of_eq h4)
  exact ⟨hd_sum, hbS_le⟩

-- Sketch (LRW Claim `lem:stronger-beta`, App. A, now including the s-part): with
-- d = dW (c > 0 so d ≥ 0): s + t ≤ (13 + ε) φ d on A; d(C∩A) ≤ deg_{∂P}(C∩A) + deg_{∂A}(C∩A);
-- deg_{∂P}(C) ≤ δ_G C (every C ∈ cutFamily lies in a P_top cluster); deg_{∂A}(C∩A) = c_G(C∩A, V∖A);
-- δ_G(C∩A) ≤ c_G(C∩A, V∖A) + δ_G C; and (⋄) gives c_G(C∩A, V∖A) ≤ deg_{∂P}(C) + κ δ_G C.
/-- Assumption (⋆) of Lemma 5.5 (`aux_quality`) for the cut-matching round parameters
(`s = φ d|_{Ap∖Ar} + εφ d`, `t = 12φ d|_{Ar}`, `γ = εφ/2`) (task X5). -/
theorem cmg_star {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L) (hc : ∀ e, 0 < c e)
    (A Ap Ar : Finset (Fin n)) {ε φ κ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hφ : 0 ≤ φ) (hκ : 0 ≤ κ)
    (hdia : Diamond G c (P (L - 1)) A κ) (C : Finset (Fin n)) (hC : C ∈ cutFamily P L) :
    cutDemand (fun v => (if v ∈ Ap \ Ar then φ * dW G c (P (L - 1)) A v else 0) +
        ε * φ * dW G c (P (L - 1)) A v) (C ∩ A) +
      cutDemand (fun v => if v ∈ Ar then 12 * φ * dW G c (P (L - 1)) A v else 0) (C ∩ A) +
      ε * φ / 2 * G.boundary c (C ∩ A) ≤
      (14 * φ + ε * φ / 2) * (κ + 2) * G.boundary c C := by
  classical
  let d : Fin n → ℝ := dW G c (P (L - 1)) A
  let S := C ∩ A
  have hbC : 0 ≤ G.boundary c C := by
    unfold Digraph.boundary
    apply Finset.sum_nonneg
    intro e _
    split_ifs
    · exact le_of_lt (hc e)
    · exact le_rfl
  obtain ⟨hd_sum, hbS_le⟩ := diamond_cut_bounds G c hL hc A hκ hdia C hC
  have hd_nonneg : ∀ v ∈ S, 0 ≤ d v := by
    intro v hv
    have hvA : v ∈ A := (Finset.mem_inter.mp hv).2
    dsimp [d, dW]
    rw [if_pos hvA]
    exact x5_degIn_nonneg G c hc _ v
  have hsw : cutDemand (fun v => (if v ∈ Ap \ Ar then φ * d v else 0) +
      ε * φ * d v) S ≤ (1 + ε) * φ * ∑ v ∈ S, d v := by
    unfold cutDemand
    calc
      ∑ v ∈ S, ((if v ∈ Ap \ Ar then φ * d v else 0) + ε * φ * d v)
          ≤ ∑ v ∈ S, ((φ * d v) + ε * φ * d v) := by
            apply Finset.sum_le_sum
            intro v hv
            have hdv := hd_nonneg v hv
            have hφd : 0 ≤ φ * d v := mul_nonneg hφ hdv
            by_cases hp : v ∈ Ap \ Ar
            · rw [if_pos hp]
            · rw [if_neg hp]; linarith
      _ = (1 + ε) * φ * ∑ v ∈ S, d v := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v _
            ring
  have htw : cutDemand (fun v => if v ∈ Ar then 12 * φ * d v else 0) S ≤
      12 * φ * ∑ v ∈ S, d v := by
    unfold cutDemand
    calc
      ∑ v ∈ S, (if v ∈ Ar then 12 * φ * d v else 0)
          ≤ ∑ v ∈ S, 12 * φ * d v := by
            apply Finset.sum_le_sum
            intro v hv
            have hdv := hd_nonneg v hv
            have hφd : 0 ≤ 12 * φ * d v := by positivity
            by_cases hp : v ∈ Ar
            · rw [if_pos hp]
            · rw [if_neg hp]; linarith
      _ = 12 * φ * ∑ v ∈ S, d v := by
            rw [Finset.mul_sum]
  have hsum_bd : cutDemand (fun v => (if v ∈ Ap \ Ar then φ * d v else 0) +
      ε * φ * d v) S +
      cutDemand (fun v => if v ∈ Ar then 12 * φ * d v else 0) S ≤
      (13 + ε) * φ * ∑ v ∈ S, d v := by
    have h := add_le_add hsw htw
    calc
      cutDemand (fun v => (if v ∈ Ap \ Ar then φ * d v else 0) +
          ε * φ * d v) S +
          cutDemand (fun v => if v ∈ Ar then 12 * φ * d v else 0) S
          ≤ (1 + ε) * φ * ∑ v ∈ S, d v + 12 * φ * ∑ v ∈ S, d v := h
      _ = (13 + ε) * φ * ∑ v ∈ S, d v := by ring
  have hsum_nonneg : 0 ≤ ∑ v ∈ S, d v := Finset.sum_nonneg hd_nonneg
  have hφ13 : 0 ≤ (13 + ε) * φ := by positivity
  have hφγ : 0 ≤ ε * φ / 2 := by positivity
  have hterm1 : (13 + ε) * φ * ∑ v ∈ S, d v ≤
      (13 + ε) * φ * ((κ + 2) * G.boundary c C) :=
    mul_le_mul_of_nonneg_left hd_sum hφ13
  have hterm2 : ε * φ / 2 * G.boundary c S ≤
      ε * φ / 2 * ((κ + 2) * G.boundary c C) :=
    mul_le_mul_of_nonneg_left hbS_le hφγ
  have hfinal2 : (13 + ε) * φ * ((κ + 2) * G.boundary c C) +
      ε * φ / 2 * ((κ + 2) * G.boundary c C) ≤
      (14 * φ + ε * φ / 2) * (κ + 2) * G.boundary c C := by
    have hcoef : (13 + ε) * φ + ε * φ / 2 ≤ 14 * φ + ε * φ / 2 := by
      nlinarith [hε1, hφ]
    have hfac : 0 ≤ (κ + 2) * G.boundary c C := by
      have hκ2 : 0 ≤ κ + 2 := by linarith
      exact mul_nonneg hκ2 hbC
    calc
      (13 + ε) * φ * ((κ + 2) * G.boundary c C) +
          ε * φ / 2 * ((κ + 2) * G.boundary c C)
          = ((13 + ε) * φ + ε * φ / 2) * ((κ + 2) * G.boundary c C) := by ring
      _ ≤ (14 * φ + ε * φ / 2) * ((κ + 2) * G.boundary c C) :=
          mul_le_mul_of_nonneg_right hcoef hfac
      _ = (14 * φ + ε * φ / 2) * (κ + 2) * G.boundary c C := by ring
  calc
    cutDemand (fun v => (if v ∈ Ap \ Ar then φ * dW G c (P (L - 1)) A v else 0) +
        ε * φ * dW G c (P (L - 1)) A v) (C ∩ A) +
      cutDemand (fun v => if v ∈ Ar then 12 * φ * dW G c (P (L - 1)) A v else 0) (C ∩ A) +
      ε * φ / 2 * G.boundary c (C ∩ A)
        = cutDemand (fun v => (if v ∈ Ap \ Ar then φ * d v else 0) +
            ε * φ * d v) S +
          cutDemand (fun v => if v ∈ Ar then 12 * φ * d v else 0) S +
          ε * φ / 2 * G.boundary c S := by rfl
    _ ≤ (13 + ε) * φ * ∑ v ∈ S, d v + ε * φ / 2 * G.boundary c S := by
        linarith [hsum_bd]
    _ ≤ (13 + ε) * φ * ((κ + 2) * G.boundary c C) +
          ε * φ / 2 * ((κ + 2) * G.boundary c C) := by
        linarith [hterm1, hterm2]
    _ ≤ (14 * φ + ε * φ / 2) * (κ + 2) * G.boundary c C := hfinal2

end BlockFlow.Approx
