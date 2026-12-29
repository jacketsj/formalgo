import BlockFlow.Approx.AuxDefs

/-!
# Auxiliary graph (c): contracting V∖A into x (task X2c)

Part of LRW Lemma 5.5 (`briefs/sources/LRW25_sec5_6.tex.txt`, §5.1); assembled in
`Approx/AuxGraph.lean`. Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

private def x2c_oEdge (n m : ℕ) (e : Fin m) : Fin (m + (n + (n + n))) :=
  Fin.castAdd (n + (n + n)) e

private def x2c_xEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.castAdd (n + n) v)

private def x2c_sEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.castAdd n v))

private def x2c_tEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.natAdd n v))

private lemma x2c_sum_edges (g : Fin (m + (n + (n + n))) → ℝ) :
    ∑ e, g e =
      (∑ e : Fin m, g (x2c_oEdge n m e)) +
      (∑ v : Fin n, g (x2c_xEdge n m v)) +
      (∑ v : Fin n, g (x2c_sEdge n m v)) +
      (∑ v : Fin n, g (x2c_tEdge n m v)) := by
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  simp only [x2c_oEdge, x2c_xEdge, x2c_sEdge, x2c_tEdge]
  ring

private lemma x2c_castAdd_ne_natAdd (v : Fin n) (k : Fin 3) :
    Fin.castAdd 3 v ≠ Fin.natAdd n k := by
  intro h
  have hv : (Fin.castAdd 3 v).val = (Fin.natAdd n k).val := congrArg Fin.val h
  simp at hv
  omega

private lemma x2c_natAdd_ne_natAdd {k l : Fin 3} (h : k ≠ l) :
    Fin.natAdd n k ≠ Fin.natAdd n l := by
  intro he
  apply h
  apply Fin.ext
  have hv : (Fin.natAdd n k).val = (Fin.natAdd n l).val := congrArg Fin.val he
  simp at hv
  omega

private lemma x2c_degIn_ite (G : Digraph n m) (c : Fin m → ℝ) (F : Fin m → Prop)
    [DecidablePred F] (v : Fin n) :
    degIn G c F v =
      ∑ e : Fin m,
        if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
        then c e else 0 := by
  rw [degIn]
  simp only [Finset.sum_filter]

private lemma x2c_tail_oEdge (G : Digraph n m) (e : Fin m) :
    (auxGraph G).tail (x2c_oEdge n m e) = Fin.castAdd 3 (G.tail e) := by
  simp [auxGraph, x2c_oEdge]

private lemma x2c_head_oEdge (G : Digraph n m) (e : Fin m) :
    (auxGraph G).head (x2c_oEdge n m e) = Fin.castAdd 3 (G.head e) := by
  simp [auxGraph, x2c_oEdge]

private lemma x2c_tail_xEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x2c_xEdge n m v) = Fin.natAdd n 0 := by
  simp [auxGraph, x2c_xEdge]

private lemma x2c_head_xEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x2c_xEdge n m v) = Fin.castAdd 3 v := by
  simp [auxGraph, x2c_xEdge]

private lemma x2c_tail_sEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x2c_sEdge n m v) = Fin.natAdd n 1 := by
  simp [auxGraph, x2c_sEdge]

private lemma x2c_head_sEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x2c_sEdge n m v) = Fin.castAdd 3 v := by
  simp [auxGraph, x2c_sEdge]

private lemma x2c_tail_tEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x2c_tEdge n m v) = Fin.natAdd n 2 := by
  simp only [auxGraph, x2c_tEdge, Fin.addCases_left, Fin.addCases_right]

private lemma x2c_head_tEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x2c_tEdge n m v) = Fin.castAdd 3 v := by
  simp only [auxGraph, x2c_tEdge, Fin.addCases_left, Fin.addCases_right]

private lemma x2c_auxCap_oEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (e : Fin m) :
    auxCap G c Ptop A γ sw tw (x2c_oEdge n m e) =
      (if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0) := by
  simp [auxCap, x2c_oEdge]

private lemma x2c_auxCap_xEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n)
    [DecidablePred (fun e => CrossP G Ptop e ∨ CrossS G A e)] :
    auxCap G c Ptop A γ sw tw (x2c_xEdge n m v) =
      (if v ∈ A then γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v else 0) := by
  classical
  simp only [auxCap, x2c_xEdge, Fin.addCases_left, Fin.addCases_right]
  split_ifs with hv
  · congr 1
    unfold degIn
    congr 2
  · rfl

private lemma x2c_auxCap_sEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x2c_sEdge n m v) =
      (if v ∈ A then sw v else 0) := by
  simp only [auxCap, x2c_sEdge, Fin.addCases_left, Fin.addCases_right]

private lemma x2c_auxCap_tEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x2c_tEdge n m v) =
      (if v ∈ A then tw v else 0) := by
  simp only [auxCap, x2c_tEdge, Fin.addCases_right]

/-- Decomposition of `G.inflow f v` for `v ∈ A` into the part supported on edges inside `A` and
the part on edges crossing `∂A`. -/
private lemma x2c_inflow_split (G : Digraph n m) (A : Finset (Fin n)) (f : Fin m → ℝ)
    {v : Fin n} (hv : v ∈ A) :
    G.inflow f v =
      G.inflow (fun e => if G.tail e ∈ A ∧ G.head e ∈ A then f e else 0) v +
      ∑ e : Fin m, if G.Crosses A e then
        ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) else 0 := by
  unfold Digraph.inflow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hboth : G.tail e ∈ A ∧ G.head e ∈ A
  · have hnot : ¬ G.Crosses A e := by
      rintro (⟨ht, hhnot⟩ | ⟨htnot, hh⟩)
      · exact hhnot hboth.2
      · exact htnot hboth.1
    dsimp only
    rw [if_pos hboth, if_neg hnot]
    ring
  · have hnot : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := hboth
    by_cases hcross : G.Crosses A e
    · dsimp only
      rw [if_neg hnot, if_pos hcross]
      simp
    · -- both endpoints outside A; contribution at v ∈ A is zero
      have hout : G.tail e ∉ A ∧ G.head e ∉ A := by
        constructor
        · intro ht
          exact hcross (Or.inl ⟨ht, fun hh => hnot ⟨ht, hh⟩⟩)
        · intro hh
          exact hcross (Or.inr ⟨fun ht => hnot ⟨ht, hh⟩, hh⟩)
      have htv : G.tail e ≠ v := fun h => hout.1 (h ▸ hv)
      have hhv : G.head e ≠ v := fun h => hout.2 (h ▸ hv)
      dsimp only
      rw [if_neg hnot, if_neg hcross]
      simp [htv, hhv]

private lemma x2c_inflow_fo_zero_out (G : Digraph n m) (A : Finset (Fin n))
    (f : Fin m → ℝ) {v : Fin n} (hv : v ∉ A) :
    G.inflow (fun e => if G.tail e ∈ A ∧ G.head e ∈ A then f e else 0) v = 0 := by
  unfold Digraph.inflow
  apply Finset.sum_eq_zero
  intro e _
  by_cases hboth : G.tail e ∈ A ∧ G.head e ∈ A
  · have htv : G.tail e ≠ v := fun h => hv (h ▸ hboth.1)
    have hhv : G.head e ≠ v := fun h => hv (h ▸ hboth.2)
    simp [hboth, htv, hhv]
  · simp [hboth]

private lemma x2c_sum_g_abs_le (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (f : Fin m → ℝ) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (hf : ∀ e, |f e| ≤ κ' * c e) {v : Fin n} (hv : v ∈ A)
    [DecidablePred (fun e => CrossP G Ptop e ∨ CrossS G A e)] :
    |∑ e : Fin m, if G.Crosses A e then
        ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) else 0| ≤
      κ' * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v := by
  classical
  calc
    |∑ e : Fin m, if G.Crosses A e then
        ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) else 0|
        ≤ ∑ e : Fin m, |if G.Crosses A e then
            ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin m,
          if (fun e => CrossP G Ptop e ∨ CrossS G A e) e ∧
            ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
          then κ' * c e else 0 := by
          apply Finset.sum_le_sum
          intro e _
          by_cases hcross : G.Crosses A e
          · have hcross' : G.Crosses A e := hcross
            have hpred : (fun e => CrossP G Ptop e ∨ CrossS G A e) e := Or.inr hcross
            rcases hcross with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · -- tail in A, head not
              have hhv : G.head e ≠ v := fun h => hh (h ▸ hv)
              by_cases htveq : G.tail e = v
              · have hcond : (fun e => CrossP G Ptop e ∨ CrossS G A e) e ∧
                    ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)) :=
                  ⟨hpred, Or.inl ⟨htveq, hhv⟩⟩
                have hval : ((if G.head e = v then f e else 0) -
                    (if G.tail e = v then f e else 0)) = -f e := by
                  simp [hhv, htveq]
                have hL : |if G.Crosses A e then
                    ((if G.head e = v then f e else 0) -
                      (if G.tail e = v then f e else 0)) else 0| = |f e| := by
                  rw [if_pos hcross', hval, abs_neg]
                rw [hL, if_pos hcond]
                exact hf e
              · have hincfalse : ¬ ((G.tail e = v ∧ G.head e ≠ v) ∨
                    (G.head e = v ∧ G.tail e ≠ v)) := by
                  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact htveq h1
                  · exact hhv h1
                have hcond : ¬ ((fun e => CrossP G Ptop e ∨ CrossS G A e) e ∧
                    ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))) :=
                  fun h => hincfalse h.2
                have hval : ((if G.head e = v then f e else 0) -
                    (if G.tail e = v then f e else 0)) = 0 := by
                  simp [hhv, htveq]
                have hL : |if G.Crosses A e then
                    ((if G.head e = v then f e else 0) -
                      (if G.tail e = v then f e else 0)) else 0| = 0 := by
                  rw [if_pos hcross', hval, abs_zero]
                rw [hL, if_neg hcond]
            · -- head in A, tail not
              have htv : G.tail e ≠ v := fun h => ht (h ▸ hv)
              by_cases hheq : G.head e = v
              · have hcond : (fun e => CrossP G Ptop e ∨ CrossS G A e) e ∧
                    ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)) :=
                  ⟨hpred, Or.inr ⟨hheq, htv⟩⟩
                have hval : ((if G.head e = v then f e else 0) -
                    (if G.tail e = v then f e else 0)) = f e := by
                  simp [hheq, htv]
                have hL : |if G.Crosses A e then
                    ((if G.head e = v then f e else 0) -
                      (if G.tail e = v then f e else 0)) else 0| = |f e| := by
                  rw [if_pos hcross', hval]
                rw [hL, if_pos hcond]
                exact hf e
              · have hincfalse : ¬ ((G.tail e = v ∧ G.head e ≠ v) ∨
                    (G.head e = v ∧ G.tail e ≠ v)) := by
                  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact htv h1
                  · exact hheq h1
                have hcond : ¬ ((fun e => CrossP G Ptop e ∨ CrossS G A e) e ∧
                    ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))) :=
                  fun h => hincfalse h.2
                have hval : ((if G.head e = v then f e else 0) -
                    (if G.tail e = v then f e else 0)) = 0 := by
                  simp [hheq, htv]
                have hL : |if G.Crosses A e then
                    ((if G.head e = v then f e else 0) -
                      (if G.tail e = v then f e else 0)) else 0| = 0 := by
                  rw [if_pos hcross', hval, abs_zero]
                rw [hL, if_neg hcond]
          · rw [if_neg hcross, abs_zero]
            split_ifs
            · exact mul_nonneg hκ' (le_of_lt (hc e))
            · exact le_refl 0
    _ = κ' * ∑ e : Fin m,
          if (fun e => CrossP G Ptop e ∨ CrossS G A e) e ∧
            ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
          then c e else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> ring
    _ = κ' * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v := by
          rw [x2c_degIn_ite]

-- Sketch (LRW §5.1, "imagine contracting V∖A into a single vertex labeled x"): keep the flow on
-- edges inside A; for v ∈ A put on the x–v edge the total flow of the G-edges between v and V∖A
-- (at most κ'·deg_{∂A}(v) ≤ κ'·deg_{∂P_top ∪ ∂A}(v), and the x–v capacity is γ times that);
-- edges with both ends outside A disappear; the demand at x is the total demand outside A.
theorem aux_contract (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {sw tw : Fin n → ℝ} (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
    {κ' : ℝ} (hκ : 0 ≤ κ') (d : Fin n → ℝ) (hd : Routable G c d κ') :
    Routable (auxGraph G) (auxCap G c Ptop A γ sw tw)
      (fun w => (liftD (fun v => if v ∈ A then d v else 0)) w +
        atX (∑ u ∈ univ.filter (fun u => u ∉ A), d u) w) (κ' / γ) := by
  classical
  rcases hd with ⟨f, hfin, hfc⟩
  let f_o : Fin m → ℝ := fun e => if G.tail e ∈ A ∧ G.head e ∈ A then f e else 0
  let g : Fin n → ℝ := fun v => ∑ e : Fin m, if G.Crosses A e then
    ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) else 0
  let Fx : Fin n → ℝ := fun v => if v ∈ A then g v else 0
  let F : Fin (m + (n + (n + n))) → ℝ :=
    Fin.addCases (fun e => f_o e)
      (Fin.addCases (fun v => Fx v)
        (Fin.addCases (fun _ => 0) (fun _ => 0)))
  have hF_o : ∀ e : Fin m, F (x2c_oEdge n m e) = f_o e := by
    intro e; simp only [F, x2c_oEdge, Fin.addCases_left]
  have hF_x : ∀ v : Fin n, F (x2c_xEdge n m v) = Fx v := by
    intro v; simp only [F, x2c_xEdge, Fin.addCases_left, Fin.addCases_right]
  have hF_s : ∀ v : Fin n, F (x2c_sEdge n m v) = 0 := by
    intro v; simp only [F, x2c_sEdge, Fin.addCases_left, Fin.addCases_right]
  have hF_t : ∀ v : Fin n, F (x2c_tEdge n m v) = 0 := by
    intro v; simp only [F, x2c_tEdge, Fin.addCases_right]
  -- key identity: sum of g over A equals sum of d over A
  have hsum_d : ∑ v, d v = 0 := by
    rw [← G.sum_inflow f]
    apply Finset.sum_congr rfl
    intro v _
    exact (hfin v).symm
  have hsplit_d : (∑ v ∈ A, d v) + ∑ v ∈ univ \ A, d v = 0 := by
    rw [← hsum_d]
    have hdisj : Disjoint A (univ \ A : Finset (Fin n)) := by
      rw [Finset.disjoint_left]; intro x hxA hx; exact (Finset.mem_sdiff.mp hx).2 hxA
    rw [← Finset.sum_union hdisj]
    have hu : A ∪ (univ \ A) = (univ : Finset (Fin n)) := by
      ext x; simp
    rw [hu]
  have hsum_g : ∑ v ∈ A, g v = ∑ v ∈ A, d v := by
    have hper : ∀ v ∈ A, d v = G.inflow f_o v + g v := by
      intro v hv
      rw [← hfin v]
      exact x2c_inflow_split G A f hv
    calc
      ∑ v ∈ A, g v = ∑ v ∈ A, (G.inflow f_o v + g v) - ∑ v ∈ A, G.inflow f_o v := by
        rw [Finset.sum_add_distrib]; ring
      _ = ∑ v ∈ A, d v - ∑ v ∈ A, G.inflow f_o v := by
        rw [show ∑ v ∈ A, (G.inflow f_o v + g v) = ∑ v ∈ A, d v by
          apply Finset.sum_congr rfl; intro v hv; exact (hper v hv).symm]
      _ = ∑ v ∈ A, d v := by
        have hzero : ∑ v ∈ A, G.inflow f_o v = 0 := by
          have hout : ∀ v ∉ A, G.inflow f_o v = 0 := by
            intro v hv
            exact x2c_inflow_fo_zero_out G A f hv
          have htot : ∑ v, G.inflow f_o v = 0 := G.sum_inflow f_o
          rw [← Finset.sum_subset (Finset.subset_univ A)
            (fun v _ hv => by simp [hout v hv])] at htot
          exact htot
        rw [hzero, sub_zero]
  have hsum_Fx : ∑ v, Fx v = ∑ v ∈ A, g v := by
    simp only [Fx]
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  refine ⟨F, ?_, ?_⟩
  · intro w
    refine Fin.addCases (motive := fun w =>
      (auxGraph G).inflow F w =
        (liftD (fun v => if v ∈ A then d v else 0)) w +
          atX (∑ u ∈ univ.filter (fun u => u ∉ A), d u) w) (fun v => ?_) (fun k => ?_) w
    · -- original vertex castAdd 3 v
      have hinf : (auxGraph G).inflow F (Fin.castAdd 3 v) =
          G.inflow f_o v + Fx v := by
        unfold Digraph.inflow
        rw [x2c_sum_edges]
        have hO : ∑ e : Fin m, ((if (auxGraph G).head (x2c_oEdge n m e) =
              Fin.castAdd 3 v then F (x2c_oEdge n m e) else 0) -
            (if (auxGraph G).tail (x2c_oEdge n m e) = Fin.castAdd 3 v
              then F (x2c_oEdge n m e) else 0)) = G.inflow f_o v := by
          unfold Digraph.inflow
          apply Finset.sum_congr rfl
          intro e _
          simp only [x2c_head_oEdge, x2c_tail_oEdge, hF_o, Fin.castAdd_inj]
        have hX : ∑ u : Fin n, ((if (auxGraph G).head (x2c_xEdge n m u) =
              Fin.castAdd 3 v then F (x2c_xEdge n m u) else 0) -
            (if (auxGraph G).tail (x2c_xEdge n m u) = Fin.castAdd 3 v
              then F (x2c_xEdge n m u) else 0)) = Fx v := by
          simp only [x2c_head_xEdge, x2c_tail_xEdge, Fin.castAdd_inj,
            (x2c_castAdd_ne_natAdd v 0).symm, if_false, if_true]
          simp_rw [hF_x]
          simp only [sub_zero]
          rw [Finset.sum_ite_eq']
          simp
        have hS : ∑ u : Fin n, ((if (auxGraph G).head (x2c_sEdge n m u) =
              Fin.castAdd 3 v then F (x2c_sEdge n m u) else 0) -
            (if (auxGraph G).tail (x2c_sEdge n m u) = Fin.castAdd 3 v
              then F (x2c_sEdge n m u) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro u _
          simp [hF_s]
        have hT : ∑ u : Fin n, ((if (auxGraph G).head (x2c_tEdge n m u) =
              Fin.castAdd 3 v then F (x2c_tEdge n m u) else 0) -
            (if (auxGraph G).tail (x2c_tEdge n m u) = Fin.castAdd 3 v
              then F (x2c_tEdge n m u) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro u _
          simp [hF_t]
        rw [hO, hX, hS, hT]
        simp only [add_zero]
        rfl
      rw [hinf]
      dsimp [liftD, atX, Fx]
      simp only [Fin.addCases_left, Fin.addCases_right]
      by_cases hv : v ∈ A
      · simp only [if_pos hv, add_zero]
        rw [← hfin v]
        exact (x2c_inflow_split G A f hv).symm
      · have h0 : G.inflow f_o v = 0 := x2c_inflow_fo_zero_out G A f hv
        simp only [if_neg hv, add_zero, zero_add]
        exact h0
    · -- terminal vertices
      fin_cases k
      · -- x
        have hinf : (auxGraph G).inflow F (Fin.natAdd n 0) = -∑ v, Fx v := by
          unfold Digraph.inflow
          rw [x2c_sum_edges]
          have hO : ∑ e : Fin m, ((if (auxGraph G).head (x2c_oEdge n m e) =
                Fin.natAdd n 0 then F (x2c_oEdge n m e) else 0) -
              (if (auxGraph G).tail (x2c_oEdge n m e) = Fin.natAdd n 0
                then F (x2c_oEdge n m e) else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro e _
            simp [x2c_head_oEdge, x2c_tail_oEdge, x2c_castAdd_ne_natAdd]
          have hX : ∑ u : Fin n, ((if (auxGraph G).head (x2c_xEdge n m u) =
                Fin.natAdd n 0 then F (x2c_xEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_xEdge n m u) = Fin.natAdd n 0
                then F (x2c_xEdge n m u) else 0)) = -∑ u, Fx u := by
            have hterm : ∀ u : Fin n,
                ((if (auxGraph G).head (x2c_xEdge n m u) = Fin.natAdd n 0
                  then F (x2c_xEdge n m u) else 0) -
                (if (auxGraph G).tail (x2c_xEdge n m u) = Fin.natAdd n 0
                  then F (x2c_xEdge n m u) else 0)) = -Fx u := by
              intro u
              simp only [x2c_head_xEdge, x2c_tail_xEdge, x2c_castAdd_ne_natAdd,
                if_false, if_true, hF_x]
              ring
            simp_rw [hterm]
            rw [Finset.sum_neg_distrib]
          have hS : ∑ u : Fin n, ((if (auxGraph G).head (x2c_sEdge n m u) =
                Fin.natAdd n 0 then F (x2c_sEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_sEdge n m u) = Fin.natAdd n 0
                then F (x2c_sEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            have h10 : Fin.natAdd n (1 : Fin 3) ≠ Fin.natAdd n 0 :=
              x2c_natAdd_ne_natAdd (by decide : (1 : Fin 3) ≠ 0)
            simp [x2c_head_sEdge, x2c_tail_sEdge, x2c_castAdd_ne_natAdd, h10, hF_s]
          have hT : ∑ u : Fin n, ((if (auxGraph G).head (x2c_tEdge n m u) =
                Fin.natAdd n 0 then F (x2c_tEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_tEdge n m u) = Fin.natAdd n 0
                then F (x2c_tEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            have h20 : Fin.natAdd n (2 : Fin 3) ≠ Fin.natAdd n 0 :=
              x2c_natAdd_ne_natAdd (by decide : (2 : Fin 3) ≠ 0)
            simp [x2c_head_tEdge, x2c_tail_tEdge, x2c_castAdd_ne_natAdd, h20, hF_t]
          rw [hO, hX, hS, hT]
          ring
        change (auxGraph G).inflow F (Fin.natAdd n 0) =
          liftD (fun v => if v ∈ A then d v else 0) (Fin.natAdd n 0) +
            atX (∑ u ∈ univ.filter (fun u => u ∉ A), d u) (Fin.natAdd n 0)
        rw [hinf]
        dsimp [liftD, atX]
        simp only [Fin.addCases_left, Fin.addCases_right]
        have hzero : ∑ u ∈ univ.filter (fun u => u ∉ A), d u = -∑ v ∈ A, d v := by
          have hcomp : (univ.filter (fun u => u ∉ A)) = (univ \ A : Finset (Fin n)) := by
            ext u; simp
          rw [hcomp]
          have := hsplit_d
          linarith
        rw [hzero]
        rw [hsum_Fx, hsum_g]
        simp
      · -- s
        have hinf : (auxGraph G).inflow F (Fin.natAdd n 1) = 0 := by
          unfold Digraph.inflow
          rw [x2c_sum_edges]
          have hO : ∑ e : Fin m, ((if (auxGraph G).head (x2c_oEdge n m e) =
                Fin.natAdd n 1 then F (x2c_oEdge n m e) else 0) -
              (if (auxGraph G).tail (x2c_oEdge n m e) = Fin.natAdd n 1
                then F (x2c_oEdge n m e) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro e _
            simp [x2c_head_oEdge, x2c_tail_oEdge, x2c_castAdd_ne_natAdd]
          have hX : ∑ u : Fin n, ((if (auxGraph G).head (x2c_xEdge n m u) =
                Fin.natAdd n 1 then F (x2c_xEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_xEdge n m u) = Fin.natAdd n 1
                then F (x2c_xEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro u _
            have h01 : Fin.natAdd n (0 : Fin 3) ≠ Fin.natAdd n 1 :=
              x2c_natAdd_ne_natAdd (by decide : (0 : Fin 3) ≠ 1)
            simp [x2c_head_xEdge, x2c_tail_xEdge, x2c_castAdd_ne_natAdd, h01]
          have hS : ∑ u : Fin n, ((if (auxGraph G).head (x2c_sEdge n m u) =
                Fin.natAdd n 1 then F (x2c_sEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_sEdge n m u) = Fin.natAdd n 1
                then F (x2c_sEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro u _
            simp only [x2c_head_sEdge, x2c_tail_sEdge, x2c_castAdd_ne_natAdd,
              if_false, if_true, hF_s, sub_zero, Finset.sum_const_zero]
          have hT : ∑ u : Fin n, ((if (auxGraph G).head (x2c_tEdge n m u) =
                Fin.natAdd n 1 then F (x2c_tEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_tEdge n m u) = Fin.natAdd n 1
                then F (x2c_tEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro u _
            have h21 : Fin.natAdd n (2 : Fin 3) ≠ Fin.natAdd n 1 :=
              x2c_natAdd_ne_natAdd (by decide : (2 : Fin 3) ≠ 1)
            simp [x2c_head_tEdge, x2c_tail_tEdge, x2c_castAdd_ne_natAdd, h21, hF_t]
          rw [hO, hX, hS, hT]
          ring
        change (auxGraph G).inflow F (Fin.natAdd n 1) =
          liftD (fun v => if v ∈ A then d v else 0) (Fin.natAdd n 1) +
            atX (∑ u ∈ univ.filter (fun u => u ∉ A), d u) (Fin.natAdd n 1)
        rw [hinf]
        dsimp [liftD, atX]
        simp only [Fin.addCases_left, Fin.addCases_right]
        simp
      · -- t
        have hinf : (auxGraph G).inflow F (Fin.natAdd n 2) = 0 := by
          unfold Digraph.inflow
          rw [x2c_sum_edges]
          have hO : ∑ e : Fin m, ((if (auxGraph G).head (x2c_oEdge n m e) =
                Fin.natAdd n 2 then F (x2c_oEdge n m e) else 0) -
              (if (auxGraph G).tail (x2c_oEdge n m e) = Fin.natAdd n 2
                then F (x2c_oEdge n m e) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro e _
            simp [x2c_head_oEdge, x2c_tail_oEdge, x2c_castAdd_ne_natAdd]
          have hX : ∑ u : Fin n, ((if (auxGraph G).head (x2c_xEdge n m u) =
                Fin.natAdd n 2 then F (x2c_xEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_xEdge n m u) = Fin.natAdd n 2
                then F (x2c_xEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro u _
            have h02 : Fin.natAdd n (0 : Fin 3) ≠ Fin.natAdd n 2 :=
              x2c_natAdd_ne_natAdd (by decide : (0 : Fin 3) ≠ 2)
            simp [x2c_head_xEdge, x2c_tail_xEdge, x2c_castAdd_ne_natAdd, h02]
          have hS : ∑ u : Fin n, ((if (auxGraph G).head (x2c_sEdge n m u) =
                Fin.natAdd n 2 then F (x2c_sEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_sEdge n m u) = Fin.natAdd n 2
                then F (x2c_sEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro u _
            have h12 : Fin.natAdd n (1 : Fin 3) ≠ Fin.natAdd n 2 :=
              x2c_natAdd_ne_natAdd (by decide : (1 : Fin 3) ≠ 2)
            simp [x2c_head_sEdge, x2c_tail_sEdge, x2c_castAdd_ne_natAdd, h12, hF_s]
          have hT : ∑ u : Fin n, ((if (auxGraph G).head (x2c_tEdge n m u) =
                Fin.natAdd n 2 then F (x2c_tEdge n m u) else 0) -
              (if (auxGraph G).tail (x2c_tEdge n m u) = Fin.natAdd n 2
                then F (x2c_tEdge n m u) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro u _
            simp [x2c_head_tEdge, x2c_tail_tEdge, x2c_castAdd_ne_natAdd, hF_t]
          rw [hO, hX, hS, hT]
          ring
        change (auxGraph G).inflow F (Fin.natAdd n 2) =
          liftD (fun v => if v ∈ A then d v else 0) (Fin.natAdd n 2) +
            atX (∑ u ∈ univ.filter (fun u => u ∉ A), d u) (Fin.natAdd n 2)
        rw [hinf]
        dsimp [liftD, atX]
        simp only [Fin.addCases_left, Fin.addCases_right]
        simp
  · -- congestion
    intro e
    refine Fin.addCases (motive := fun e => |F e| ≤
      (κ' / γ) * auxCap G c Ptop A γ sw tw e) (fun e0 => ?_) (fun rest => ?_) e
    · change |F (x2c_oEdge n m e0)| ≤
        (κ' / γ) * auxCap G c Ptop A γ sw tw (x2c_oEdge n m e0)
      rw [hF_o, x2c_auxCap_oEdge]
      dsimp [f_o]
      split_ifs with hboth
      · have hdiv : κ' ≤ κ' / γ := by
          rw [le_div_iff₀ hγ0]
          nlinarith [hκ, hγ1]
        calc |f e0| ≤ κ' * c e0 := hfc e0
          _ ≤ (κ' / γ) * c e0 := by
            exact mul_le_mul_of_nonneg_right hdiv (le_of_lt (hc e0))
      · simp
    · refine Fin.addCases (motive := fun e => |F (Fin.natAdd m e)| ≤
        (κ' / γ) * auxCap G c Ptop A γ sw tw (Fin.natAdd m e)) (fun v => ?_) (fun rest => ?_) rest
      · change |F (x2c_xEdge n m v)| ≤
          (κ' / γ) * auxCap G c Ptop A γ sw tw (x2c_xEdge n m v)
        rw [hF_x, x2c_auxCap_xEdge]
        dsimp [Fx]
        split_ifs with hv
        · dsimp [g]
          have hb := x2c_sum_g_abs_le G c hc Ptop A f hκ hfc hv
          calc |∑ e : Fin m, if G.Crosses A e then
                ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) else 0|
              ≤ κ' * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v := hb
            _ = (κ' / γ) * (γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v) := by
              field_simp [ne_of_gt hγ0]
        · have hnn : 0 ≤ κ' / γ := div_nonneg hκ (le_of_lt hγ0)
          simp [if_neg hv, hnn]
      · refine Fin.addCases (motive := fun e =>
          |F (Fin.natAdd m (Fin.natAdd n e))| ≤
            (κ' / γ) * auxCap G c Ptop A γ sw tw (Fin.natAdd m (Fin.natAdd n e)))
          (fun v => ?_) (fun v => ?_) rest
        · change |F (x2c_sEdge n m v)| ≤
            (κ' / γ) * auxCap G c Ptop A γ sw tw (x2c_sEdge n m v)
          rw [hF_s, x2c_auxCap_sEdge, abs_zero]
          have hnn : 0 ≤ κ' / γ := div_nonneg hκ (le_of_lt hγ0)
          apply mul_nonneg hnn
          split_ifs
          · exact hsw v
          · exact le_refl 0
        · change |F (x2c_tEdge n m v)| ≤
            (κ' / γ) * auxCap G c Ptop A γ sw tw (x2c_tEdge n m v)
          rw [hF_t, x2c_auxCap_tEdge, abs_zero]
          have hnn : 0 ≤ κ' / γ := div_nonneg hκ (le_of_lt hγ0)
          apply mul_nonneg hnn
          split_ifs
          · exact htw v
          · exact le_refl 0

end BlockFlow.Approx
