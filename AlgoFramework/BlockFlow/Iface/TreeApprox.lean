import BlockFlow.Gen.CutCoords
import BlockFlow.Gen.ForestRouting

/-!
# Baseline congestion approximator from a maximum spanning tree (task I1t)

The fundamental cuts of a maximum spanning tree plus all singletons satisfy the congestion
guarantee of G5 with factor `q = n · m`. This is polynomial, not polylogarithmic: it makes
the pipeline unconditional (with a polynomial-time solver), while the near-linear theorem
uses a provider with polylogarithmic `q` (I1n, later).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Iface.TreeApprox

open BlockFlow BlockFlow.Gen.ForestRouting BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- The cut family: fundamental cuts of the forest `F`, then all singletons. -/
noncomputable def treeCuts (G : Digraph n m) (F : Finset (Fin m)) : List (Finset (Fin n)) :=
  (F.toList.map (fundamentalCut G F)) ++ ((univ : Finset (Fin n)).toList.map fun v => {v})

private lemma forest_card_le_vertices (G : Digraph n m) {F : Finset (Fin m)}
    (hforest : IsForest G F) (hspans : Spans G F) :
    F.card ≤ n := by
  classical
  let unit : Fin m → (Fin m → ℝ) := fun e b => if b = e then (1 : ℝ) else 0
  let inc : Fin m → (Fin n → ℝ) := fun e v =>
    (if G.head e = v then (1 : ℝ) else 0) - (if G.tail e = v then (1 : ℝ) else 0)
  have hinc_eq (e : Fin m) : inc e = G.inflow (unit e) := by
    funext v
    dsimp [inc, unit, Digraph.inflow]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hbe
      simp [hbe]
    · intro hnot
      exact absurd (Finset.mem_univ e) hnot
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f => G.inflow f
      map_add' := by
        intro f g
        funext v
        exact G.inflow_add f g v
      map_smul' := by
        intro a f
        funext v
        exact G.inflow_smul a f v }
  have hlin : LinearIndependent ℝ (fun i : F => inc i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let y : Fin m → ℝ := ∑ i : F, c i • unit i.1
    have hLy : L y = 0 := by
      dsimp [y]
      rw [map_sum]
      calc
        ∑ i : F, L (c i • unit i.1)
            = ∑ i : F, c i • inc i.1 := by
              apply Finset.sum_congr rfl
              intro i _
              rw [map_smul]
              dsimp [L]
              rw [hinc_eq i.1]
        _ = 0 := hc
    have hLy0 : G.inflow y = 0 := hLy
    have hysupp : ∀ e, e ∉ F → y e = 0 := by
      intro e he
      dsimp [y]
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      have hne : e ≠ i.1 := fun h => he (h ▸ i.2)
      simp [unit, hne]
    have hZ : ZeroSumPerComponent G (fun _ : Fin n => (0 : ℝ)) := by
      intro v S hS
      simp
    obtain ⟨x, _, huniq⟩ := exists_unique_routes G hforest hspans (d := fun _ : Fin n => (0 : ℝ)) hZ
    have hyroutes : Routes G F (fun _ : Fin n => (0 : ℝ)) y := ⟨hysupp, hLy0⟩
    have h0routes : Routes G F (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin m => (0 : ℝ)) := by
      constructor
      · intro e he
        rfl
      · funext v
        simp [Digraph.inflow]
    have hyzero : y = fun _ : Fin m => (0 : ℝ) := by
      rw [huniq y hyroutes, ← huniq (fun _ : Fin m => (0 : ℝ)) h0routes]
    intro i
    have hyi : y i.1 = c i := by
      dsimp [y]
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [unit]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [unit, hne]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    have h0 := congr_fun hyzero i.1
    rw [hyi] at h0
    exact h0
  have hcard := hlin.fintype_card_le_finrank
  simpa [Fintype.card_coe, Module.finrank_fin_fun] using hcard

private lemma boundary_fundamentalCut_le_card (G : Digraph n m) {w : Fin m → ℝ}
    {F : Finset (Fin m)} (hmax : MaxSpanningForest G w F) {f : Fin m} (hf : f ∈ F)
    (hwf : 0 ≤ w f) :
    G.boundary w (fundamentalCut G F f) ≤ (m : ℝ) * w f := by
  classical
  let S := fundamentalCut G F f
  have hwle : ∀ e : Fin m, G.Crosses S e → w e ≤ w f :=
    MaxSpanningForest.cut_weight_le G hmax hf
  let T := Finset.univ.filter (fun e : Fin m => G.Crosses S e)
  have hbound_eq : G.boundary w S = ∑ e ∈ T, w e := by
    unfold Digraph.boundary
    rw [Finset.sum_filter]
  rw [hbound_eq]
  have hsumT : ∑ e ∈ T, w e ≤ T.card • w f :=
    Finset.sum_le_card_nsmul T w (w f) (fun e he => hwle e (Finset.mem_filter.mp he).2)
  have hcard : T.card ≤ m := by
    have h := Finset.card_filter_le Finset.univ (fun e : Fin m => G.Crosses S e)
    simpa [T] using h
  have hcardk : (T.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
  have hTmul : (T.card : ℝ) * w f ≤ (m : ℝ) * w f :=
    mul_le_mul_of_nonneg_right hcardk hwf
  have hsumT' : ∑ e ∈ T, w e ≤ (T.card : ℝ) * w f := by
    simpa [nsmul_eq_mul] using hsumT
  exact hsumT'.trans hTmul

-- Sketch: S arbitrary, d zero-sum with the cut inequalities on the family. (1) Tree identity:
-- with P := indicator of S (real), and the forest F spanning and connected (G connected), for
-- every forest edge f the side C_f = fundamentalCut G F f, P = P(r) + Σ_{f∈F} σ_f (P(head f) −
-- P(tail f)) 1_{complement-or-C_f} — easier: Σ_v d v P v = d(S), and expressing via routing:
-- let x := routeOnForest G F d (exists: d zero-sum, connected ⇒ ZeroSumPerComponent); then
-- d(S) = Σ_{v∈S} inflow x v = cutFlow S x (`sum_inflow_eq_cutFlow`) and x is supported on F, so
-- |d(S)| ≤ Σ_{f ∈ F crossing S} |x f|. And x f = −cutFlow (C_f) x = −d(C_f)… i.e.
-- |x f| = |Σ_{v∈C_f} d v| = |d(C_f)| ≤ w(∂C_f) (cut inequality on the family, C_f ∈ treeCuts).
-- (2) w(∂C_f) ≤ m · w_f (`MaxSpanningForest.cut_weight_le`: every crossing edge has weight
-- ≤ w_f; at most m edges). (3) w_f ≤ w(∂S) since f crosses S (w ≥ 0). (4) At most n forest edges
-- (a forest has ≤ n − 1 edges; or bound by F.card ≤ n from IsForest — if that is hard, use the
-- weaker factor m·m and file an issue). Combine: |d(S)| ≤ n · m · w(∂S).
/-- **Baseline guarantee**: tree cuts plus singletons satisfy the congestion guarantee with
factor `n · m`. -/
theorem tree_guarantee (G : Digraph n m) (hG : G.Connected) {w : Fin m → ℝ}
    (hw : ∀ e, 0 < w e) {F : Finset (Fin m)} (hmax : MaxSpanningForest G w F) :
    CongestionGuarantee G w (treeCuts G F) ((n : ℝ) * m) := by
  classical
  intro d hd hcut S
  have hforest : IsForest G F := hmax.1
  have hspans : Spans G F := hmax.2.1
  have hdcomp : ZeroSumPerComponent G d := by
    intro v A hA
    have hAuniv : A = Finset.univ := by
      ext u
      constructor
      · intro _; exact Finset.mem_univ u
      · intro _
        apply (hA u).mpr
        have hreach : reach G Finset.univ v u := by
          have hAdjUniv : ∀ {a b : Fin n}, G.Adj a b → adjIn G Finset.univ a b := by
            intro a b hab
            rcases hab with ⟨e, he⟩
            exact ⟨e, Finset.mem_univ e, he⟩
          have aux : ∀ {a b : Fin n}, Relation.ReflTransGen G.Adj a b →
              reach G Finset.univ a b := by
            intro a b hab
            refine Relation.ReflTransGen.trans_induction_on
              (motive := fun {a b} _ => reach G Finset.univ a b) hab ?_ ?_ ?_
            · intro a
              exact Relation.ReflTransGen.refl
            · intro a b hab
              exact Relation.ReflTransGen.single (hAdjUniv hab)
            · intro a b c h1 h2 ih1 ih2
              exact Relation.ReflTransGen.trans ih1 ih2
          exact aux (hG v u)
        exact hreach
    rw [hAuniv]
    exact hd
  let x : Fin m → ℝ := routeOnForest G F d
  have hx : Routes G F d x := routeOnForest_routes G hforest hspans hdcomp
  have hdemand : cutDemand d S = cutFlow G S x := by
    unfold cutDemand
    rw [← hx.2]
    exact sum_inflow_eq_cutFlow G S x
  have hsum_support :
      (∑ e with G.Crosses S e, |x e|) =
        ∑ e ∈ F.filter (fun e => G.Crosses S e), |x e| := by
    have hL : (∑ e with G.Crosses S e, |x e|) =
        ∑ e : Fin m, if G.Crosses S e then |x e| else 0 := by
      rw [Finset.sum_filter]
    have hR : (∑ e ∈ F.filter (fun e => G.Crosses S e), |x e|) =
        ∑ e ∈ F, if G.Crosses S e then |x e| else 0 := by
      rw [Finset.sum_filter]
    rw [hL, hR]
    symm
    apply Finset.sum_subset (Finset.subset_univ F)
    intro e _ heF
    by_cases h : G.Crosses S e
    · simp [h, hx.1 e heF]
    · simp [h]
  have hpoint : ∀ e, e ∈ F → G.Crosses S e →
      |x e| ≤ (m : ℝ) * G.boundary w S := by
    intro e heF hecross
    let C := fundamentalCut G F e
    have hCmem : C ∈ treeCuts G F := by
      unfold treeCuts C
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heF, rfl⟩
    have hCineq : |cutDemand d C| ≤ G.boundary w C := hcut C hCmem
    have hxeq : x e = -cutFlow G C x :=
      route_eq_fundamentalCut G hforest heF hx hx.2
    have hcf : cutFlow G C x = cutDemand d C := by
      rw [← sum_inflow_eq_cutFlow G C x]
      unfold cutDemand
      rw [hx.2]
    have hxe_eq : |x e| = |cutDemand d C| := by
      rw [hxeq, hcf, abs_neg]
    have hxe_le : |x e| ≤ G.boundary w C := by
      rw [hxe_eq]
      exact hCineq
    have hCbound : G.boundary w C ≤ (m : ℝ) * w e :=
      boundary_fundamentalCut_le_card G hmax heF (hw e).le
    have hwS : w e ≤ G.boundary w S := by
      unfold Digraph.boundary
      have hsingle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun g : Fin m => if G.Crosses S g then w g else 0)
        (by
          intro g _
          by_cases hg : G.Crosses S g
          · simp [hg, (hw g).le]
          · simp [hg])
        (Finset.mem_univ e)
      simpa [hecross] using hsingle
    calc
      |x e| ≤ (m : ℝ) * w e := hxe_le.trans hCbound
      _ ≤ (m : ℝ) * G.boundary w S := by
        exact mul_le_mul_of_nonneg_left hwS (Nat.cast_nonneg m)
  let T := F.filter (fun e => G.Crosses S e)
  have hBnonneg : 0 ≤ G.boundary w S := by
    unfold Digraph.boundary
    apply Finset.sum_nonneg
    intro e _
    split_ifs with h
    · exact (hw e).le
    · exact le_rfl
  have hsum_bound :
      (∑ e ∈ T, |x e|) ≤
        (T.card : ℝ) * ((m : ℝ) * G.boundary w S) := by
    calc
      ∑ e ∈ T, |x e| ≤ ∑ e ∈ T, (m : ℝ) * G.boundary w S := by
        apply Finset.sum_le_sum
        intro e he
        exact hpoint e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
      _ = (T.card : ℝ) * ((m : ℝ) * G.boundary w S) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hTcard : T.card ≤ n := by
    have hTF : T.card ≤ F.card := Finset.card_filter_le F (fun e => G.Crosses S e)
    have hFcard : F.card ≤ n := forest_card_le_vertices G hforest hspans
    exact hTF.trans hFcard
  have hTcardR : (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTcard
  have hcoef_nonneg : 0 ≤ (m : ℝ) * G.boundary w S :=
    mul_nonneg (Nat.cast_nonneg m) hBnonneg
  calc
    |cutDemand d S| = |cutFlow G S x| := by rw [hdemand]
    _ ≤ ∑ e with G.Crosses S e, |x e| := abs_cutFlow_le G S x
    _ = ∑ e ∈ T, |x e| := hsum_support
    _ ≤ (T.card : ℝ) * ((m : ℝ) * G.boundary w S) := hsum_bound
    _ ≤ (n : ℝ) * ((m : ℝ) * G.boundary w S) :=
      mul_le_mul_of_nonneg_right hTcardR hcoef_nonneg
    _ = ((n : ℝ) * m) * G.boundary w S := by ring

-- Sketch: `List.mem_append_right`, `List.mem_map` with `Finset.mem_toList`.
/-- Every singleton belongs to the family (needed by G5). -/
theorem singleton_mem (G : Digraph n m) (F : Finset (Fin m)) (v : Fin n) :
    ({v} : Finset (Fin n)) ∈ treeCuts G F := by
  unfold treeCuts
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩

end BlockFlow.Iface.TreeApprox
