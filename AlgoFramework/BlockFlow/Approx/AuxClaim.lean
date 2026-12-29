import BlockFlow.Approx.AuxDefs

/-!
# Auxiliary graph (b): LRW Claim 5.6 (task X2b)

Part of LRW Lemma 5.5 (`briefs/sources/LRW25_sec5_6.tex.txt`, §5.1); assembled in
`Approx/AuxGraph.lean`. Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

private lemma x2b_degIn_ite (G : Digraph n m) (c : Fin m → ℝ) (F : Fin m → Prop)
    [DecidablePred F] (v : Fin n) :
    degIn G c F v =
      ∑ e : Fin m,
        if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
        then c e else 0 := by
  rw [degIn]
  simp only [Finset.sum_filter]

private lemma x2b_degIn_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (F : Fin m → Prop) [DecidablePred F] (v : Fin n) : 0 ≤ degIn G c F v := by
  rw [x2b_degIn_ite]
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact le_of_lt (hc e)
  · exact le_refl 0

private lemma x2b_degIn_or_le (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (F1 F2 : Fin m → Prop) [DecidablePred F1] [DecidablePred F2] (v : Fin n) :
    degIn G c (fun e => F1 e ∨ F2 e) v ≤ degIn G c F1 v + degIn G c F2 v := by
  classical
  rw [x2b_degIn_ite, x2b_degIn_ite, x2b_degIn_ite]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases h1 : F1 e <;> by_cases h2 : F2 e <;> by_cases hi :
      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)) <;>
    simp [h1, h2, hi]
  · have hpos : 0 ≤ c e := le_of_lt (hc e)
    linarith

private lemma x2b_crossP_le_crossR (G : Digraph n m) (P : ℕ → Fin n → ℕ) (L i : ℕ)
    (hi : i < L) (e : Fin m) (h : CrossP G (P (L - 1)) e) : CrossR G P L i e := by
  refine ⟨L - 1, ?_, h⟩
  simp only [Finset.mem_Ico]
  omega

private lemma x2b_sum_degIn_crossS_le (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (A S : Finset (Fin n)) (hSA : S ⊆ A) :
    ∑ v ∈ S, degIn G c ((fun e => G.Crosses A e)) v ≤ G.boundary c S := by
  classical
  change ∑ v ∈ S, degIn G c ((fun e => G.Crosses A e)) v ≤
    ∑ e : Fin m, if G.Crosses S e then c e else 0
  calc
    ∑ v ∈ S, degIn G c ((fun e => G.Crosses A e)) v
        = ∑ v ∈ S, ∑ e : Fin m,
            if (fun e => G.Crosses A e) e ∧
              ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
            then c e else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [x2b_degIn_ite]
    _ = ∑ e : Fin m, ∑ v ∈ S,
            if (fun e => G.Crosses A e) e ∧
              ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
            then c e else 0 := by rw [Finset.sum_comm]
    _ ≤ ∑ e : Fin m, if G.Crosses S e then c e else 0 := by
          apply Finset.sum_le_sum
          intro e _
          by_cases hA : (fun e => G.Crosses A e) e
          · rcases hA with ⟨htA, hhA⟩ | ⟨htA, hhA⟩
            · -- tail in A, head outside A
              have hheadS : G.head e ∉ S := fun h => hhA (hSA h)
              have htailne : G.tail e ≠ G.head e := by
                intro h; exact hhA (h ▸ htA)
              have hheadne : G.head e ≠ G.tail e := fun h => htailne h.symm
              have hcrossA : G.Crosses A e := Or.inl ⟨htA, hhA⟩
              have hsum : ∑ v ∈ S,
                    (if (fun e => G.Crosses A e) e ∧
                      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
                     then c e else 0) = if G.tail e ∈ S then c e else 0 := by
                by_cases hts : G.tail e ∈ S
                · calc
                    ∑ v ∈ S, (if (fun e => G.Crosses A e) e ∧
                          ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
                         then c e else 0)
                        = ∑ v ∈ S, if v = G.tail e then c e else 0 := by
                          apply Finset.sum_congr rfl
                          intro v hv
                          by_cases hvtail : v = G.tail e
                          · subst hvtail
                            simp [hcrossA, hheadne]
                          · have hvnehead : v ≠ G.head e := by
                              intro h; apply hheadS; rw [← h]; exact hv
                            have hcond : ¬ ((fun e => G.Crosses A e) e ∧
                                ((G.tail e = v ∧ G.head e ≠ v) ∨
                                  (G.head e = v ∧ G.tail e ≠ v))) := by
                              intro ⟨_, hinc⟩
                              rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
                              · exact hvtail h1.symm
                              · exact hvnehead h1.symm
                            simp [hcond, hvtail]
                    _ = if G.tail e ∈ S then c e else 0 := Finset.sum_ite_eq' S (G.tail e) (fun _ => c e)
                · rw [if_neg hts]
                  apply Finset.sum_eq_zero
                  intro v hv
                  have hvne : v ≠ G.tail e := by
                    intro h; apply hts; rw [← h]; exact hv
                  have hvnehead : v ≠ G.head e := by
                    intro h; apply hheadS; rw [← h]; exact hv
                  have hcond : ¬ ((fun e => G.Crosses A e) e ∧
                      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))) := by
                    intro ⟨_, hinc⟩
                    rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hvne h1.symm
                    · exact hvnehead h1.symm
                  simp [hcond]
              rw [hsum]
              by_cases hts : G.tail e ∈ S
              · have hcross : G.Crosses S e := Or.inl ⟨hts, hheadS⟩
                rw [if_pos hts, if_pos hcross]
              · have hnotcross : ¬ G.Crosses S e := by
                  intro hc
                  rcases hc with ⟨htS, _⟩ | ⟨_, hhS⟩
                  · exact hts htS
                  · exact hheadS hhS
                rw [if_neg hts, if_neg hnotcross]
            · -- head in A, tail outside A
              have htailS : G.tail e ∉ S := fun h => htA (hSA h)
              have htailne : G.tail e ≠ G.head e := by
                intro h; exact htA (h ▸ hhA)
              have hheadne : G.head e ≠ G.tail e := fun h => htailne h.symm
              have hcrossA : G.Crosses A e := Or.inr ⟨htA, hhA⟩
              have hsum : ∑ v ∈ S,
                    (if (fun e => G.Crosses A e) e ∧
                      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
                     then c e else 0) = if G.head e ∈ S then c e else 0 := by
                by_cases hhs : G.head e ∈ S
                · calc
                    ∑ v ∈ S, (if (fun e => G.Crosses A e) e ∧
                          ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
                         then c e else 0)
                        = ∑ v ∈ S, if v = G.head e then c e else 0 := by
                          apply Finset.sum_congr rfl
                          intro v hv
                          by_cases hvhead : v = G.head e
                          · subst hvhead
                            simp [hcrossA, htailne]
                          · have hvnetail : v ≠ G.tail e := by
                              intro h; apply htailS; rw [← h]; exact hv
                            have hcond : ¬ ((fun e => G.Crosses A e) e ∧
                                ((G.tail e = v ∧ G.head e ≠ v) ∨
                                  (G.head e = v ∧ G.tail e ≠ v))) := by
                              intro ⟨_, hinc⟩
                              rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
                              · exact hvnetail h1.symm
                              · exact hvhead h1.symm
                            simp [hcond, hvhead]
                    _ = if G.head e ∈ S then c e else 0 := Finset.sum_ite_eq' S (G.head e) (fun _ => c e)
                · rw [if_neg hhs]
                  apply Finset.sum_eq_zero
                  intro v hv
                  have hvne : v ≠ G.head e := by
                    intro h; apply hhs; rw [← h]; exact hv
                  have hvnetail : v ≠ G.tail e := by
                    intro h; apply htailS; rw [← h]; exact hv
                  have hcond : ¬ ((fun e => G.Crosses A e) e ∧
                      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))) := by
                    intro ⟨_, hinc⟩
                    rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hvnetail h1.symm
                    · exact hvne h1.symm
                  simp [hcond]
              rw [hsum]
              by_cases hhs : G.head e ∈ S
              · have hcross : G.Crosses S e := Or.inr ⟨htailS, hhs⟩
                rw [if_pos hhs, if_pos hcross]
              · have hnotcross : ¬ G.Crosses S e := by
                  intro hc
                  rcases hc with ⟨htS, _⟩ | ⟨_, hhS⟩
                  · exact htailS htS
                  · exact hhs hhS
                rw [if_neg hhs, if_neg hnotcross]
          · have hzero : ∀ v ∈ S,
                (if (fun e => G.Crosses A e) e ∧
                  ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
                 then c e else 0) = 0 := by
              intro v hv
              simp [hA]
            rw [Finset.sum_eq_zero hzero]
            split_ifs
            · exact le_of_lt (hc e)
            · exact le_refl 0

private lemma x2b_mem_map_castAdd (S : Finset (Fin n)) (v : Fin n) :
    Fin.castAdd 3 v ∈ S.map (Fin.castAddEmb 3) ↔ v ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have hEq' : Fin.castAdd 3 a = Fin.castAdd 3 v := by simpa using hEq
    have hav : a = v := Fin.castAdd_inj.mp hEq'
    exact hav ▸ ha
  · intro hv
    exact ⟨v, hv, rfl⟩

private lemma x2b_natAdd_not_mem_map_castAdd (S : Finset (Fin n)) (k : Fin 3) :
    Fin.natAdd n k ∉ S.map (Fin.castAddEmb 3) := by
  intro hmem
  rw [Finset.mem_map] at hmem
  rcases hmem with ⟨a, ha, hEq⟩
  have hval := congrArg Fin.val hEq
  simp [Fin.castAddEmb, Fin.natAdd] at hval
  omega

private lemma x2b_degIn_congr_pred (G : Digraph n m) (c : Fin m → ℝ)
    (F F' : Fin m → Prop) [DecidablePred F] [DecidablePred F']
    (h : ∀ e, F e ↔ F' e) (v : Fin n) :
    degIn G c F v = degIn G c F' v := by
  classical
  rw [x2b_degIn_ite G c F v, x2b_degIn_ite G c F' v]
  apply Finset.sum_congr rfl
  intro e _
  have hiff : (F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))) ↔
      (F' e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))) := by
    rw [h e]
  by_cases hp : F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
  · rw [if_pos hp, if_pos (hiff.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (hiff.mpr hq))]

private lemma x2b_degIn_crossS_eq (G : Digraph n m) (c : Fin m → ℝ)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (v : Fin n)
    (d : DecidablePred (fun e => CrossP G Ptop e ∨ CrossS G A e)) :
    @degIn n m G c (fun e => CrossP G Ptop e ∨ CrossS G A e) d v =
    degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v := by
  classical
  letI : DecidablePred (fun e => CrossP G Ptop e ∨ CrossS G A e) := d
  apply x2b_degIn_congr_pred G c
  intro e
  simp [CrossS]

private lemma x2b_termCap_sum (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (S : Finset (Fin n)) (hSA : S ⊆ A) :
    ∑ v ∈ S, termCap G c Ptop A γ sw tw v =
      cutDemand sw S + cutDemand tw S +
        γ * ∑ v ∈ S, degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v := by
  classical
  have hcongr : ∑ v ∈ S, termCap G c Ptop A γ sw tw v =
      ∑ v ∈ S, (γ * degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v + sw v + tw v) := by
    apply Finset.sum_congr rfl
    intro v hv
    simp only [termCap, if_pos (hSA hv)]
    rw [@x2b_degIn_crossS_eq n m G c Ptop A v _]
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold cutDemand
  ring

private lemma x2b_aux_boundary_le (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ)
    (S C : Finset (Fin n)) (hS : S = C ∩ A) :
    (auxGraph G).boundary (auxCap G c Ptop A γ sw tw) (S.map (Fin.castAddEmb 3)) ≤
      G.boundary c C + cutDemand sw S + cutDemand tw S +
        γ * ∑ v ∈ S, degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v := by
  classical
  have hSA : S ⊆ A := by
    intro v hv
    have hv' := hS ▸ hv
    exact (Finset.mem_inter.mp hv').2
  have hSC : S ⊆ C := by
    intro v hv
    have hv' := hS ▸ hv
    exact (Finset.mem_inter.mp hv').1
  let T := S.map (Fin.castAddEmb 3)
  let w := auxCap G c Ptop A γ sw tw
  let f : Fin (m + (n + (n + n))) → ℝ := fun e =>
    if (auxGraph G).Crosses T e then w e else 0
  let ix : Fin n → Fin (m + (n + (n + n))) :=
    fun v => Fin.natAdd m (Fin.castAdd (n + n) v)
  let is : Fin n → Fin (m + (n + (n + n))) :=
    fun v => Fin.natAdd m (Fin.natAdd n (Fin.castAdd n v))
  let it : Fin n → Fin (m + (n + (n + n))) :=
    fun v => Fin.natAdd m (Fin.natAdd n (Fin.natAdd n v))
  have hsplit : (auxGraph G).boundary w T =
      (∑ e : Fin m, f (Fin.castAdd (n + (n + n)) e)) +
      (∑ v : Fin n, f (ix v)) +
      (∑ v : Fin n, f (is v)) +
      (∑ v : Fin n, f (it v)) := by
    unfold Digraph.boundary
    change (∑ e : Fin (m + (n + (n + n))), f e) = _
    rw [Fin.sum_univ_add]
    have h2 : (∑ j : Fin (n + (n + n)), f (Fin.natAdd m j)) =
        (∑ v : Fin n, f (ix v)) +
        (∑ v : Fin n, f (is v)) +
        (∑ v : Fin n, f (it v)) := by
      calc
        (∑ j : Fin (n + (n + n)), f (Fin.natAdd m j))
            = (∑ v : Fin n, f (Fin.natAdd m (Fin.castAdd (n + n) v))) +
                (∑ k : Fin (n + n), f (Fin.natAdd m (Fin.natAdd n k))) := by
              rw [Fin.sum_univ_add]
        _ = (∑ v : Fin n, f (ix v)) +
              ((∑ v : Fin n, f (is v)) + (∑ v : Fin n, f (it v))) := by
              congr 1
              calc
                (∑ k : Fin (n + n), f (Fin.natAdd m (Fin.natAdd n k)))
                    = (∑ v : Fin n,
                        f (Fin.natAdd m (Fin.natAdd n (Fin.castAdd n v)))) +
                      (∑ v : Fin n,
                        f (Fin.natAdd m (Fin.natAdd n (Fin.natAdd n v)))) := by
                      rw [Fin.sum_univ_add]
                _ = (∑ v : Fin n, f (is v)) + (∑ v : Fin n, f (it v)) := by rfl
        _ = _ := by ring
    rw [h2]
    ring_nf
  have horig : (∑ e : Fin m, f (Fin.castAdd (n + (n + n)) e)) =
      ∑ e : Fin m, if G.Crosses S e ∧ G.tail e ∈ A ∧ G.head e ∈ A then c e else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    have htail : (auxGraph G).tail (Fin.castAdd (n + (n + n)) e) =
        Fin.castAdd 3 (G.tail e) := by simp [auxGraph]
    have hhead : (auxGraph G).head (Fin.castAdd (n + (n + n)) e) =
        Fin.castAdd 3 (G.head e) := by simp [auxGraph]
    have hcap : w (Fin.castAdd (n + (n + n)) e) =
        if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0 := by simp [w, auxCap]
    simp only [f, hcap, Digraph.Crosses, htail, hhead, T, x2b_mem_map_castAdd]
    by_cases hcross : (G.tail e ∈ S ∧ G.head e ∉ S) ∨ (G.tail e ∉ S ∧ G.head e ∈ S)
    · by_cases hA : G.tail e ∈ A ∧ G.head e ∈ A <;> simp [hcross, hA]
    · by_cases hA : G.tail e ∈ A ∧ G.head e ∈ A <;> simp [hcross, hA]
  have hx : (∑ v : Fin n, f (ix v)) =
      γ * ∑ v ∈ S, degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v := by
    have hterm : ∀ v : Fin n, f (ix v) =
        if v ∈ S then γ * degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v else 0 := by
      intro v
      have htail : (auxGraph G).tail (ix v) = Fin.natAdd n 0 := by simp [ix, auxGraph]
      have hhead : (auxGraph G).head (ix v) = Fin.castAdd 3 v := by simp [ix, auxGraph]
      have hcap : w (ix v) =
          if v ∈ A then γ * degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v else 0 := by
        simp only [w, auxCap, ix, Fin.addCases_left, Fin.addCases_right]
        rw [@x2b_degIn_crossS_eq n m G c Ptop A v _]
      have htn : Fin.natAdd n 0 ∉ T := by
        rw [show T = S.map (Fin.castAddEmb 3) from rfl]
        exact x2b_natAdd_not_mem_map_castAdd S 0
      have hhv : Fin.castAdd 3 v ∈ T ↔ v ∈ S := by
        rw [show T = S.map (Fin.castAddEmb 3) from rfl]
        exact x2b_mem_map_castAdd S v
      have hcross : (auxGraph G).Crosses T (ix v) ↔ v ∈ S := by
        unfold Digraph.Crosses
        rw [htail, hhead]
        simp [htn, hhv]
      by_cases hv : v ∈ S
      · have hcross' : (auxGraph G).Crosses T (ix v) := hcross.mpr hv
        have hvA : v ∈ A := hSA hv
        simp [f, hcap, hcross', hv, hvA]
      · have hcross' : ¬ (auxGraph G).Crosses T (ix v) := fun h => hv (hcross.mp h)
        simp [f, hcap, hcross', hv]
    have hsum : (∑ v : Fin n, if v ∈ S then γ * degIn G c
          (fun e => CrossP G Ptop e ∨ G.Crosses A e) v else 0) =
        ∑ v ∈ S, γ * degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v := by
      simpa using (Finset.sum_ite_mem (Finset.univ : Finset (Fin n)) S
        (fun v => γ * degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v))
    rw [Finset.sum_congr rfl (fun v _ => hterm v), hsum, Finset.mul_sum]
  have hs : (∑ v : Fin n, f (is v)) = cutDemand sw S := by
    have hterm : ∀ v : Fin n, f (is v) = if v ∈ S then sw v else 0 := by
      intro v
      have htail : (auxGraph G).tail (is v) = Fin.natAdd n 1 := by simp [is, auxGraph]
      have hhead : (auxGraph G).head (is v) = Fin.castAdd 3 v := by simp [is, auxGraph]
      have hcap : w (is v) = if v ∈ A then sw v else 0 := by simp [w, auxCap, is]
      have htn : Fin.natAdd n 1 ∉ T := by
        rw [show T = S.map (Fin.castAddEmb 3) from rfl]
        exact x2b_natAdd_not_mem_map_castAdd S 1
      have hhv : Fin.castAdd 3 v ∈ T ↔ v ∈ S := by
        rw [show T = S.map (Fin.castAddEmb 3) from rfl]
        exact x2b_mem_map_castAdd S v
      have hcross : (auxGraph G).Crosses T (is v) ↔ v ∈ S := by
        unfold Digraph.Crosses
        rw [htail, hhead]
        simp [htn, hhv]
      by_cases hv : v ∈ S
      · have hcross' : (auxGraph G).Crosses T (is v) := hcross.mpr hv
        have hvA : v ∈ A := hSA hv
        simp [f, hcap, hcross', hv, hvA]
      · have hcross' : ¬ (auxGraph G).Crosses T (is v) := fun h => hv (hcross.mp h)
        simp [f, hcap, hcross', hv]
    have hsum : (∑ v : Fin n, if v ∈ S then sw v else 0) = ∑ v ∈ S, sw v := by
      simpa using (Finset.sum_ite_mem (Finset.univ : Finset (Fin n)) S sw)
    rw [Finset.sum_congr rfl (fun v _ => hterm v), hsum]
    rfl
  have ht : (∑ v : Fin n, f (it v)) = cutDemand tw S := by
    have hterm : ∀ v : Fin n, f (it v) = if v ∈ S then tw v else 0 := by
      intro v
      have htail : (auxGraph G).tail (it v) = Fin.natAdd n 2 := by
        simp only [it, auxGraph, Fin.addCases_right]
      have hhead : (auxGraph G).head (it v) = Fin.castAdd 3 v := by
        simp only [it, auxGraph, Fin.addCases_right]
      have hcap : w (it v) = if v ∈ A then tw v else 0 := by
        simp only [w, auxCap, it, Fin.addCases_right]
      have htn : Fin.natAdd n 2 ∉ T := by
        rw [show T = S.map (Fin.castAddEmb 3) from rfl]
        exact x2b_natAdd_not_mem_map_castAdd S 2
      have hhv : Fin.castAdd 3 v ∈ T ↔ v ∈ S := by
        rw [show T = S.map (Fin.castAddEmb 3) from rfl]
        exact x2b_mem_map_castAdd S v
      have hcross : (auxGraph G).Crosses T (it v) ↔ v ∈ S := by
        unfold Digraph.Crosses
        rw [htail, hhead]
        simp [htn, hhv]
      by_cases hv : v ∈ S
      · have hcross' : (auxGraph G).Crosses T (it v) := hcross.mpr hv
        have hvA : v ∈ A := hSA hv
        simp [f, hcap, hcross', hv, hvA]
      · have hcross' : ¬ (auxGraph G).Crosses T (it v) := fun h => hv (hcross.mp h)
        simp [f, hcap, hcross', hv]
    have hsum : (∑ v : Fin n, if v ∈ S then tw v else 0) = ∑ v ∈ S, tw v := by
      simpa using (Finset.sum_ite_mem (Finset.univ : Finset (Fin n)) S tw)
    rw [Finset.sum_congr rfl (fun v _ => hterm v), hsum]
    rfl
  have horig_le :
      (∑ e : Fin m, if G.Crosses S e ∧ G.tail e ∈ A ∧ G.head e ∈ A then c e else 0)
        ≤ G.boundary c C := by
    change _ ≤ ∑ e : Fin m, if G.Crosses C e then c e else 0
    apply Finset.sum_le_sum
    intro e _
    by_cases hcond : G.Crosses S e ∧ G.tail e ∈ A ∧ G.head e ∈ A
    · rw [if_pos hcond]
      rcases hcond with ⟨hcrossS, htailA, hheadA⟩
      have hcrossC : G.Crosses C e := by
        rcases hcrossS with ⟨htS, hhS⟩ | ⟨htS, hhS⟩
        · have hheadC : G.head e ∉ C := by
            intro hhC
            exact hhS (by rw [hS]; exact Finset.mem_inter.mpr ⟨hhC, hheadA⟩)
          exact Or.inl ⟨hSC htS, hheadC⟩
        · have htailC : G.tail e ∉ C := by
            intro htC
            exact htS (by rw [hS]; exact Finset.mem_inter.mpr ⟨htC, htailA⟩)
          exact Or.inr ⟨htailC, hSC hhS⟩
      rw [if_pos hcrossC]
    · rw [if_neg hcond]
      split_ifs
      · exact le_of_lt (hc e)
      · exact le_refl 0
  have hgoal : (∑ e : Fin m, f (Fin.castAdd (n + (n + n)) e)) +
      (∑ v : Fin n, f (ix v)) +
      (∑ v : Fin n, f (is v)) +
      (∑ v : Fin n, f (it v)) ≤
      G.boundary c C + cutDemand sw S + cutDemand tw S +
        γ * ∑ v ∈ S, degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v := by
    rw [horig, hx, hs, ht]
    calc
      (∑ e : Fin m, if G.Crosses S e ∧ G.tail e ∈ A ∧ G.head e ∈ A then c e else 0) +
          γ * ∑ v ∈ S, degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v +
          cutDemand sw S + cutDemand tw S
          ≤ G.boundary c C +
              γ * ∑ v ∈ S, degIn G c (fun e => CrossP G Ptop e ∨ G.Crosses A e) v +
              cutDemand sw S + cutDemand tw S := by
            gcongr
      _ = _ := by ring
  rw [hsplit]
  exact hgoal

private lemma x2b_sum_degIn_or_le (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (P : ℕ → Fin n → ℕ) (L i : ℕ) (hi : i < L) (v0 : Fin n) (A : Finset (Fin n)) :
    ∑ u ∈ refCluster P L i v0 ∩ A, degIn G c
        (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) u ≤
      G.boundary c (refCluster P L i v0) + G.boundary c (refCluster P L i v0 ∩ A) := by
  classical
  let C := refCluster P L i v0
  let S := C ∩ A
  have hSA : S ⊆ A := Finset.inter_subset_right
  have hor : ∑ u ∈ S, degIn G c (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) u ≤
      ∑ u ∈ S, degIn G c (CrossP G (P (L - 1))) u +
        ∑ u ∈ S, degIn G c (fun e => G.Crosses A e) u := by
    calc
      ∑ u ∈ S, degIn G c (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) u
          ≤ ∑ u ∈ S, (degIn G c (CrossP G (P (L - 1))) u +
              degIn G c (fun e => G.Crosses A e) u) := by
            apply Finset.sum_le_sum
            intro u _
            exact x2b_degIn_or_le G c hc (CrossP G (P (L - 1))) (fun e => G.Crosses A e) u
      _ = ∑ u ∈ S, degIn G c (CrossP G (P (L - 1))) u +
            ∑ u ∈ S, degIn G c (fun e => G.Crosses A e) u := Finset.sum_add_distrib
  have hfirst : ∑ u ∈ S, degIn G c (CrossP G (P (L - 1))) u ≤ G.boundary c C := by
    have hsub : ∑ u ∈ S, degIn G c (CrossP G (P (L - 1))) u ≤
        ∑ u ∈ C, degIn G c (CrossP G (P (L - 1))) u := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        exact (Finset.mem_inter.mp hu).1
      · intro u _ _; exact x2b_degIn_nonneg G c hc _ u
    have hmono : ∑ u ∈ C, degIn G c (CrossP G (P (L - 1))) u ≤
        ∑ u ∈ C, degIn G c (CrossR G P L i) u := by
      apply Finset.sum_le_sum
      intro u _
      rw [x2b_degIn_ite G c (CrossP G (P (L - 1))) u,
        x2b_degIn_ite G c (CrossR G P L i) u]
      apply Finset.sum_le_sum
      intro e _
      by_cases h : CrossP G (P (L - 1)) e ∧
          ((G.tail e = u ∧ G.head e ≠ u) ∨ (G.head e = u ∧ G.tail e ≠ u))
      · rw [if_pos h, if_pos ⟨x2b_crossP_le_crossR G P L i hi e h.1, h.2⟩]
      · rw [if_neg h]
        split_ifs
        · exact le_of_lt (hc e)
        · exact le_refl 0
    calc
      ∑ u ∈ S, degIn G c (CrossP G (P (L - 1))) u
          ≤ ∑ u ∈ C, degIn G c (CrossP G (P (L - 1))) u := hsub
      _ ≤ ∑ u ∈ C, degIn G c (CrossR G P L i) u := hmono
      _ = G.boundary c C := sum_degR_cluster G c P L i v0
  have hsecond : ∑ u ∈ S, degIn G c (fun e => G.Crosses A e) u ≤ G.boundary c S :=
    x2b_sum_degIn_crossS_le G c hc A S hSA
  have hmain := le_trans hor (add_le_add hfirst hsecond)
  simpa [C, S] using hmain

-- Sketch (LRW Claim 5.6): |b(C∩A) − bt(C∩A)| ≤ termCap(C∩A); δ_H(C∩A) ≤ δ_G C + termCap(C∩A)
-- (edges of G[A] leaving C∩A are edges of ∂C, plus terminal edges); termCap(C∩A) = sw + tw +
-- γ·deg_{∂P_top ∪ ∂A}(C∩A) ≤ sw + tw + γ(δ_G C + δ_G(C∩A)) (every C in the family lies inside one
-- P_top cluster, so ∂P_top edges at C are in ∂C; ∂A edges at C∩A are in ∂(C∩A)); then (⋆).
theorem aux_claim (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L) (A : Finset (Fin n)) {γ β' : ℝ} (hγ : 0 ≤ γ)
    {sw tw : Fin n → ℝ} (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
    (hstar : ∀ C ∈ cutFamily P L,
      cutDemand sw (C ∩ A) + cutDemand tw (C ∩ A) + γ * G.boundary c (C ∩ A) ≤
        β' * G.boundary c C)
    (b : Fin (n + 3) → ℝ) (bt : Fin n → ℝ)
    (hclose : ∀ v, |b (Fin.castAdd 3 v) - bt v| ≤ termCap G c (P (L - 1)) A γ sw tw v)
    (C : Finset (Fin n)) (hC : C ∈ cutFamily P L)
    (hcut : |cutDemand b ((C ∩ A).map (Fin.castAddEmb 3))| ≤
      (auxGraph G).boundary (auxCap G c (P (L - 1)) A γ sw tw) ((C ∩ A).map (Fin.castAddEmb 3))) :
    |cutDemand bt (C ∩ A)| ≤ (1 + 2 * β' + 2 * γ) * G.boundary c C := by
  classical
  unfold cutFamily at hC
  rcases Finset.mem_image.mp hC with ⟨⟨i, v0⟩, hmem, hCeq⟩
  rw [Finset.mem_product] at hmem
  have hi : i < L := Finset.mem_range.mp hmem.1
  subst C
  let C0 := refCluster P L i v0
  let S := C0 ∩ A
  have hSA : S ⊆ A := Finset.inter_subset_right
  have hterm_eq : ∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v =
      cutDemand sw S + cutDemand tw S +
        γ * ∑ v ∈ S, degIn G c (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) v :=
    x2b_termCap_sum G c (P (L - 1)) A γ sw tw S hSA
  have hbd := x2b_aux_boundary_le G c hc (P (L - 1)) A γ sw tw S C0 rfl
  have hdiff : |cutDemand bt S - cutDemand b (S.map (Fin.castAddEmb 3))| ≤
      ∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v := by
    have hlin : cutDemand bt S - cutDemand b (S.map (Fin.castAddEmb 3)) =
        ∑ v ∈ S, (bt v - b (Fin.castAdd 3 v)) := by
      unfold cutDemand
      rw [Finset.sum_map, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      have hcav : (Fin.castAddEmb 3) v = Fin.castAdd 3 v := by
        apply Fin.ext
        rfl
      simp [hcav]
    rw [hlin]
    calc
      |∑ v ∈ S, (bt v - b (Fin.castAdd 3 v))|
          ≤ ∑ v ∈ S, |bt v - b (Fin.castAdd 3 v)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ S, |b (Fin.castAdd 3 v) - bt v| := by
            apply Finset.sum_congr rfl
            intro v _
            rw [abs_sub_comm]
      _ ≤ ∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v := by
            apply Finset.sum_le_sum
            intro v _
            exact hclose v
  have htri : |cutDemand bt S| ≤
      |cutDemand bt S - cutDemand b (S.map (Fin.castAddEmb 3))| +
        |cutDemand b (S.map (Fin.castAddEmb 3))| := by
    have h := abs_add_le
      (cutDemand bt S - cutDemand b (S.map (Fin.castAddEmb 3)))
      (cutDemand b (S.map (Fin.castAddEmb 3)))
    rwa [show (cutDemand bt S - cutDemand b (S.map (Fin.castAddEmb 3))) +
        cutDemand b (S.map (Fin.castAddEmb 3)) = cutDemand bt S by ring] at h
  have hdeg := x2b_sum_degIn_or_le G c hc P L i hi v0 A
  have hterm_bound : ∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v ≤
      (β' + γ) * G.boundary c C0 := by
    rw [hterm_eq]
    have hstarC : cutDemand sw S + cutDemand tw S + γ * G.boundary c S ≤
        β' * G.boundary c C0 := by
      simpa [S, C0] using hstar C0 (by
        unfold cutFamily
        apply Finset.mem_image.mpr
        refine ⟨(i, v0), ?_, rfl⟩
        rw [Finset.mem_product]
        exact ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩)
    have hγdeg : γ * ∑ v ∈ S, degIn G c
          (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) v ≤
        γ * (G.boundary c C0 + G.boundary c S) :=
      mul_le_mul_of_nonneg_left hdeg hγ
    have hterm2 : cutDemand sw S + cutDemand tw S +
        γ * ∑ v ∈ S, degIn G c
          (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) v ≤
        cutDemand sw S + cutDemand tw S + γ * G.boundary c S +
          γ * G.boundary c C0 := by
      nlinarith [hγdeg]
    have hsum : cutDemand sw S + cutDemand tw S + γ * G.boundary c S +
        γ * G.boundary c C0 ≤ (β' + γ) * G.boundary c C0 := by
      nlinarith [hstarC]
    exact le_trans hterm2 hsum
  have hbt_bound : |cutDemand bt S| ≤
      G.boundary c C0 + 2 * ∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v := by
    have h1 : |cutDemand bt S| ≤
        (∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v) +
          ((auxGraph G).boundary (auxCap G c (P (L - 1)) A γ sw tw)
            (S.map (Fin.castAddEmb 3))) := by
      have := add_le_add hdiff hcut
      exact le_trans htri this
    have h2 : (∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v) +
        (auxGraph G).boundary (auxCap G c (P (L - 1)) A γ sw tw)
          (S.map (Fin.castAddEmb 3)) ≤
        G.boundary c C0 + 2 * ∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v := by
      have hbd' : (auxGraph G).boundary (auxCap G c (P (L - 1)) A γ sw tw)
            (S.map (Fin.castAddEmb 3)) ≤ G.boundary c C0 +
          cutDemand sw S + cutDemand tw S +
          γ * ∑ v ∈ S, degIn G c
            (fun e => CrossP G (P (L - 1)) e ∨ G.Crosses A e) v := hbd
      nlinarith [hterm_eq, hbd']
    exact le_trans h1 h2
  have hfinal : G.boundary c C0 + 2 * ∑ v ∈ S, termCap G c (P (L - 1)) A γ sw tw v ≤
      (1 + 2 * β' + 2 * γ) * G.boundary c C0 := by
    have := hterm_bound
    nlinarith
  exact le_trans hbt_bound hfinal

end BlockFlow.Approx
