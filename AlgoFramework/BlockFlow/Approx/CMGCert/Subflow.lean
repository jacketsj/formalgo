import BlockFlow.Approx.Hierarchy

namespace BlockFlow.Approx.X4hAux

open BlockFlow BlockFlow.Gen.CutCoords Finset
open BlockFlow.Approx

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

private abbrev Arc (m : ℕ) := Bool × Fin m

private def aSrc {n m : ℕ} (G : Digraph n m) : Arc m → Fin n
  | (false, e) => G.tail e
  | (true, e) => G.head e

private def aDst {n m : ℕ} (G : Digraph n m) : Arc m → Fin n
  | (false, e) => G.head e
  | (true, e) => G.tail e

private def WalkValid {n m : ℕ} (G : Digraph n m) (s : Fin n) : List (Arc m) → Prop
  | [] => True
  | a :: l => aSrc G a = s ∧ WalkValid G (aDst G a) l

private def walkEnd {n m : ℕ} (G : Digraph n m) (s : Fin n) : List (Arc m) → Fin n
  | [] => s
  | a :: l => walkEnd G (aDst G a) l

private structure Walk {n m : ℕ} (G : Digraph n m) where
  start : Fin n
  arcs : List (Arc m)
  valid : WalkValid G start arcs

private def Walk.end {n m : ℕ} {G : Digraph n m} (W : Walk G) : Fin n :=
  walkEnd G W.start W.arcs

private def arcInflow {n m : ℕ} (G : Digraph n m) (w : Arc m → ℝ) (v : Fin n) : ℝ :=
  ∑ a : Arc m, ((if aDst G a = v then w a else 0) - (if aSrc G a = v then w a else 0))

private noncomputable def signedArc {m : ℕ} (w : Arc m → ℝ) (e : Fin m) : ℝ :=
  w (false, e) - w (true, e)

private lemma arcInflow_eq_inflow {n m : ℕ} (G : Digraph n m) (w : Arc m → ℝ) (v : Fin n) :
    arcInflow G w v = G.inflow (signedArc w) v := by
  unfold arcInflow Digraph.inflow signedArc
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, aSrc, aDst]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring


private lemma walkValid_append {n m : ℕ} (G : Digraph n m) {s : Fin n}
    {l l2 : List (Arc m)} (hl : WalkValid G s l)
    (h2 : WalkValid G (walkEnd G s l) l2) :
    WalkValid G s (l ++ l2) ∧ walkEnd G s (l ++ l2) = walkEnd G (walkEnd G s l) l2 := by
  induction l generalizing s with
  | nil => exact ⟨h2, rfl⟩
  | cons a l ih =>
      rcases hl with ⟨hsrc, htail⟩
      have ih' := ih htail h2
      refine ⟨⟨hsrc, ih'.1⟩, ?_⟩
      exact ih'.2

private lemma walkValid_append_arc {n m : ℕ} (G : Digraph n m) {s : Fin n}
    {l : List (Arc m)} (hl : WalkValid G s l) {a : Arc m}
    (ha : aSrc G a = walkEnd G s l) :
    WalkValid G s (l ++ [a]) ∧ walkEnd G s (l ++ [a]) = aDst G a := by
  have hsingle : WalkValid G (walkEnd G s l) [a] := ⟨ha, trivial⟩
  obtain ⟨hv, he⟩ := walkValid_append G hl hsingle
  refine ⟨hv, ?_⟩
  rw [he]
  rfl

private lemma walk_split_mem {n m : ℕ} (G : Digraph n m) {s : Fin n}
    {l : List (Arc m)} (hv : WalkValid G s l) {w : Fin n}
    (hw : w ∈ s :: l.map (aDst G)) :
    ∃ l1 l2 : List (Arc m), l = l1 ++ l2 ∧ WalkValid G s l1 ∧
      walkEnd G s l1 = w ∧ WalkValid G w l2 ∧ walkEnd G w l2 = walkEnd G s l := by
  induction l generalizing s with
  | nil =>
      simp only [List.map_nil, List.mem_singleton] at hw
      subst hw
      exact ⟨[], [], rfl, trivial, rfl, trivial, rfl⟩
  | cons a l ih =>
      rcases hv with ⟨hsrc, htail⟩
      simp only [List.map_cons, List.mem_cons] at hw
      rcases hw with rfl | hwtail
      · refine ⟨[], a :: l, by simp, trivial, rfl, ⟨hsrc, htail⟩, rfl⟩
      · obtain ⟨l1, l2, hl, hv1, hend, hv2, hend2⟩ := ih htail (List.mem_cons.mpr hwtail)
        refine ⟨a :: l1, l2, ?_, ⟨hsrc, hv1⟩, ?_, hv2, ?_⟩
        · rw [hl]; simp
        · simp only [walkEnd, hend]
        · exact hend2

private lemma walkValid_nil {n m : ℕ} (G : Digraph n m) (s : Fin n) :
    WalkValid G s [] := trivial

private def mkWalk {n m : ℕ} (G : Digraph n m) (s : Fin n) (l : List (Arc m))
    (h : WalkValid G s l) : Walk G :=
  ⟨s, l, h⟩


private lemma nodup_length_le {n : ℕ} (l : List (Fin n)) (h : l.Nodup) : l.length ≤ n := by
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup h
  calc
    l.length = l.toFinset.card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

private lemma nodup_append_single {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (h : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨h, by simp, ?_⟩
  intro a ha b hb hab
  simp only [List.mem_singleton] at hb
  subst hb
  exact hx (hab ▸ ha)

private lemma nodup_prepend_single {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (h : l.Nodup) (hx : x ∉ l) : (x :: l).Nodup := by
  rw [List.nodup_cons]
  exact ⟨hx, h⟩

private theorem extend_forward_aux {n m : ℕ} (G : Digraph n m) (S : Finset (Arc m)) :
    ∀ (K : ℕ) (s : Fin n) (l : List (Arc m)),
      (s :: l.map (aDst G)).length ≤ n →
      (s :: l.map (aDst G)).Nodup →
      WalkValid G s l →
      (∀ a ∈ l, a ∈ S) →
      n - (s :: l.map (aDst G)).length ≤ K →
      (∃ W : Walk G, W.arcs ≠ [] ∧ W.end = W.start ∧ ∀ a ∈ W.arcs, a ∈ S) ∨
      (∃ (l' : List (Arc m)) (W : Walk G),
        W.start = s ∧ W.arcs = l ++ l' ∧
        (s :: W.arcs.map (aDst G)).Nodup ∧
        (∀ a ∈ l', a ∈ S) ∧
        (∀ a ∈ S, aSrc G a ≠ W.end)) := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
      intro s l hlen hnod hv hS hK
      by_cases hext : ∃ a ∈ S, aSrc G a = walkEnd G s l ∧
          aDst G a ∉ (s :: l.map (aDst G))
      · rcases hext with ⟨a, haS, haSrc, haNotMem⟩
        let l2 : List (Arc m) := l ++ [a]
        have hv2 : WalkValid G s l2 := (walkValid_append_arc G hv haSrc).1
        have hend2 : walkEnd G s l2 = aDst G a := (walkValid_append_arc G hv haSrc).2
        have hvlist2 : s :: l2.map (aDst G) = (s :: l.map (aDst G)) ++ [aDst G a] := by
          simp [l2, List.map_append]
        have hnod2 : (s :: l2.map (aDst G)).Nodup := by
          rw [hvlist2]
          exact nodup_append_single hnod haNotMem
        have hlen2 : (s :: l2.map (aDst G)).length ≤ n := nodup_length_le _ hnod2
        have hS2 : ∀ b ∈ l2, b ∈ S := by
          intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hS b hb
          · rw [List.mem_singleton] at hb
            subst hb
            exact haS
        have hK2 : n - (s :: l2.map (aDst G)).length < K := by
          have hleneq : (s :: l2.map (aDst G)).length =
              (s :: l.map (aDst G)).length + 1 := by
            simp [l2, List.map_append]
          omega
        rcases ih (n - (s :: l2.map (aDst G)).length) hK2 s l2 hlen2 hnod2 hv2 hS2 le_rfl with
          hcyc | ⟨l', W, hstart, harcs, hnodW, hS', hsink⟩
        · exact Or.inl hcyc
        · refine Or.inr ⟨a :: l', W, hstart, ?_, hnodW, ?_, hsink⟩
          · rw [harcs]
            simp [l2, List.append_assoc]
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact haS
            · exact hS' b hb
      · by_cases hsink : ∀ a ∈ S, aSrc G a ≠ walkEnd G s l
        · refine Or.inr ⟨[], mkWalk G s l hv, rfl, by simp [mkWalk], ?_, by simp, ?_⟩
          · simpa [mkWalk] using hnod
          · simpa [Walk.end, mkWalk] using hsink
        · push Not at hsink
          rcases hsink with ⟨a, haS, haSrc⟩
          have haNotOut : ¬ aDst G a ∉ (s :: l.map (aDst G)) := by
            intro hnot
            exact hext ⟨a, haS, haSrc, hnot⟩
          have haMem : aDst G a ∈ (s :: l.map (aDst G)) := not_not.mp haNotOut
          obtain ⟨l1, l2, hl, hv1, hend1, hv2, hend2⟩ :=
            walk_split_mem G hv haMem
          have haSrc2 : aSrc G a = walkEnd G (aDst G a) l2 := by
            rw [hend2, haSrc]
          have hclosed := walkValid_append_arc G hv2 haSrc2
          let W : Walk G := mkWalk G (aDst G a) (l2 ++ [a]) hclosed.1
          have hendW : W.end = aDst G a := by
            show walkEnd G (aDst G a) (l2 ++ [a]) = aDst G a
            exact hclosed.2
          have hcyc : W.end = W.start := by
            show W.end = aDst G a
            exact hendW
          have hne : W.arcs ≠ [] := by
            simp [W, mkWalk]
          have hSW : ∀ b ∈ W.arcs, b ∈ S := by
            intro b hb
            have hb' : b ∈ l2 ++ [a] := by simpa [W, mkWalk] using hb
            rcases List.mem_append.mp hb' with hb2 | hb2
            · have hbl : b ∈ l := by
                rw [hl]
                exact List.mem_append_right l1 hb2
              exact hS b hbl
            · rw [List.mem_singleton] at hb2
              subst hb2
              exact haS
          exact Or.inl ⟨W, hne, hcyc, hSW⟩

private theorem extend_backward_aux {n m : ℕ} (G : Digraph n m) (S : Finset (Arc m)) :
    ∀ (K : ℕ) (s : Fin n) (l : List (Arc m)),
      (s :: l.map (aDst G)).length ≤ n →
      (s :: l.map (aDst G)).Nodup →
      WalkValid G s l →
      (∀ a ∈ l, a ∈ S) →
      (∀ a ∈ S, aSrc G a ≠ walkEnd G s l) →
      n - (s :: l.map (aDst G)).length ≤ K →
      (∃ W : Walk G, W.arcs ≠ [] ∧ W.end = W.start ∧ ∀ a ∈ W.arcs, a ∈ S) ∨
      (∃ (l' : List (Arc m)) (W : Walk G),
        W.arcs = l' ++ l ∧ W.end = walkEnd G s l ∧
        (∀ a ∈ l', a ∈ S) ∧
        (∀ a ∈ S, aDst G a ≠ W.start) ∧
        (∀ a ∈ S, aSrc G a ≠ W.end)) := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
      intro s l hlen hnod hv hS hsinkOld hK
      by_cases hext : ∃ a ∈ S, aDst G a = s ∧
          aSrc G a ∉ (s :: l.map (aDst G))
      · rcases hext with ⟨a, haS, haDst, haNotMem⟩
        let l2 : List (Arc m) := a :: l
        have hv2 : WalkValid G (aSrc G a) l2 := by
          refine ⟨rfl, ?_⟩
          rw [haDst]
          exact hv
        have hvlist2 : aSrc G a :: l2.map (aDst G) =
            aSrc G a :: s :: l.map (aDst G) := by
          simp [l2, List.map_cons, haDst]
        have hnod2 : (aSrc G a :: l2.map (aDst G)).Nodup := by
          rw [hvlist2]
          exact nodup_prepend_single hnod haNotMem
        have hlen2 : (aSrc G a :: l2.map (aDst G)).length ≤ n := nodup_length_le _ hnod2
        have hS2 : ∀ b ∈ l2, b ∈ S := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact haS
          · exact hS b hb
        have hend2 : walkEnd G (aSrc G a) l2 = walkEnd G s l := by
          simp [l2, walkEnd, haDst]
        have hsink2 : ∀ b ∈ S, aSrc G b ≠ walkEnd G (aSrc G a) l2 := by
          intro b hb
          rw [hend2]
          exact hsinkOld b hb
        have hK2 : n - (aSrc G a :: l2.map (aDst G)).length < K := by
          have hlenold : (aSrc G a :: l2.map (aDst G)).length =
              (s :: l.map (aDst G)).length + 1 := by
            rw [hvlist2]
            simp
          omega
        rcases ih (n - (aSrc G a :: l2.map (aDst G)).length) hK2
            (aSrc G a) l2 hlen2 hnod2 hv2 hS2 hsink2 le_rfl with
          hcyc | ⟨l', W, harcs, hend, hS', hsrc, hsink⟩
        · exact Or.inl hcyc
        · refine Or.inr ⟨l' ++ [a], W, ?_, ?_, ?_, hsrc, ?_⟩
          · rw [harcs]
            simp [l2, List.append_assoc]
          · rw [hend]
            exact hend2
          · intro b hb
            rcases List.mem_append.mp hb with hb | hb
            · exact hS' b hb
            · rw [List.mem_singleton] at hb
              subst hb
              exact haS
          · rw [hend, hend2]
            exact hsinkOld
      · by_cases hin : ∃ a ∈ S, aDst G a = s
        · rcases hin with ⟨a, haS, haDst⟩
          have haNotExt : ¬ aSrc G a ∉ (s :: l.map (aDst G)) := by
            intro hnot
            exact hext ⟨a, haS, haDst, hnot⟩
          have haMem : aSrc G a ∈ (s :: l.map (aDst G)) := not_not.mp haNotExt
          obtain ⟨l1, l2, hl, hv1, hend1, hv2, hend2⟩ :=
            walk_split_mem G hv haMem
          have haSrc1 : aSrc G a = walkEnd G s l1 := hend1.symm
          have hclosed := walkValid_append_arc G hv1 haSrc1
          let W : Walk G := mkWalk G s (l1 ++ [a]) hclosed.1
          have hendW : W.end = aDst G a := by
            show walkEnd G s (l1 ++ [a]) = aDst G a
            exact hclosed.2
          have hcyc : W.end = W.start := by
            show W.end = s
            rw [hendW, haDst]
          have hne : W.arcs ≠ [] := by
            simp [W, mkWalk]
          have hSW : ∀ b ∈ W.arcs, b ∈ S := by
            intro b hb
            have hb' : b ∈ l1 ++ [a] := by simpa [W, mkWalk] using hb
            rcases List.mem_append.mp hb' with hb1 | hb1
            · have hbl : b ∈ l := by
                rw [hl]
                exact List.mem_append_left l2 hb1
              exact hS b hbl
            · rw [List.mem_singleton] at hb1
              subst hb1
              exact haS
          exact Or.inl ⟨W, hne, hcyc, hSW⟩
        · refine Or.inr ⟨[], mkWalk G s l hv, by simp [mkWalk], by simp [Walk.end, mkWalk], by simp, ?_, ?_⟩
          · intro a haS hEq
            exact hin ⟨a, haS, hEq⟩
          · simpa [Walk.end, mkWalk] using hsinkOld


private lemma exists_cycle_or_path {n m : ℕ} (G : Digraph n m) (S : Finset (Arc m))
    (hS : S.Nonempty) :
    (∃ W : Walk G, W.arcs ≠ [] ∧ W.end = W.start ∧ ∀ a ∈ W.arcs, a ∈ S) ∨
    (∃ W : Walk G, W.arcs ≠ [] ∧ (∀ a ∈ W.arcs, a ∈ S) ∧
      (∀ a ∈ S, aDst G a ≠ W.start) ∧ (∀ a ∈ S, aSrc G a ≠ W.end)) := by
  rcases hS with ⟨a0, ha0S⟩
  by_cases hloop : aDst G a0 = aSrc G a0
  · left
    let W : Walk G := mkWalk G (aSrc G a0) [a0] ⟨rfl, trivial⟩
    refine ⟨W, ?_, ?_, ?_⟩
    · simp [W, mkWalk]
    · show walkEnd G (aSrc G a0) [a0] = aSrc G a0
      simp [walkEnd, hloop]
    · intro b hb
      have hb' : b ∈ [a0] := by simpa [W, mkWalk] using hb
      rw [List.mem_singleton] at hb'
      subst hb'
      exact ha0S
  · have hne : aDst G a0 ≠ aSrc G a0 := hloop
    let W0 : Walk G := mkWalk G (aSrc G a0) [a0] ⟨rfl, trivial⟩
    have hnod0 : (aSrc G a0 :: [a0].map (aDst G)).Nodup := by
      simp [List.nodup_cons, Ne.symm hne]
    have hlen0 : (aSrc G a0 :: [a0].map (aDst G)).length ≤ n :=
      nodup_length_le _ hnod0
    have hS0 : ∀ b ∈ [a0], b ∈ S := by
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ha0S
    rcases extend_forward_aux G S
        (n - (aSrc G a0 :: [a0].map (aDst G)).length) (aSrc G a0) [a0]
        hlen0 hnod0 W0.valid hS0 le_rfl with
      hcyc | ⟨l', W, hstart, harcs, hnodW, hS', hsink⟩
    · exact Or.inl hcyc
    · rcases extend_backward_aux G S
          (n - (W.start :: W.arcs.map (aDst G)).length) W.start W.arcs
          (by rw [hstart]; exact nodup_length_le _ hnodW) (by rw [hstart]; exact hnodW) W.valid (by
            intro b hb
            have hb' : b ∈ [a0] ++ l' := by rw [← harcs]; exact hb
            rcases List.mem_append.mp hb' with hb0 | hb'
            · rw [List.mem_singleton] at hb0; subst hb0; exact ha0S
            · exact hS' b hb')
          hsink le_rfl with
        hcyc | ⟨l'', W2, harcs2, hend2, hS'', hsrc, hsink2⟩
      · exact Or.inl hcyc
      · right
        refine ⟨W2, ?_, ?_, hsrc, ?_⟩
        · have hWne : W.arcs ≠ [] := by
            rw [harcs]
            simp
          intro hnil
          have hnil2 : l'' ++ W.arcs = [] := by
            rw [← harcs2]
            exact hnil
          exact hWne (List.append_eq_nil_iff.mp hnil2).2
        · intro b hb
          have hb2 : b ∈ l'' ++ W.arcs := by
            rw [← harcs2]
            exact hb
          rcases List.mem_append.mp hb2 with hb' | hbW
          · exact hS'' b hb'
          · have hb' : b ∈ [a0] ++ l' := by rw [← harcs]; exact hbW
            rcases List.mem_append.mp hb' with hb0 | hb'
            · rw [List.mem_singleton] at hb0; subst hb0; exact ha0S
            · exact hS' b hb'
        · rw [hend2]
          exact hsink


private lemma arcInflow_sub_smul {n m : ℕ} (G : Digraph n m) (w f : Arc m → ℝ)
    (δ : ℝ) (v : Fin n) :
    arcInflow G (fun a => w a - δ * f a) v = arcInflow G w v - δ * arcInflow G f v := by
  unfold arcInflow
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

private lemma arcInflow_add {n m : ℕ} (G : Digraph n m) (w f : Arc m → ℝ) (v : Fin n) :
    arcInflow G (fun a => w a + f a) v = arcInflow G w v + arcInflow G f v := by
  unfold arcInflow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

private lemma arcInflow_zero {n m : ℕ} (G : Digraph n m) (v : Fin n) :
    arcInflow G (fun _ => (0 : ℝ)) v = 0 := by
  unfold arcInflow
  simp

private lemma arcInflow_arcIndicator {n m : ℕ} (G : Digraph n m) (a : Arc m) (v : Fin n) :
    arcInflow G (fun b => if b = a then (1 : ℝ) else 0) v =
      (if aDst G a = v then (1 : ℝ) else 0) - (if aSrc G a = v then 1 else 0) := by
  unfold arcInflow
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

private def multArc {m : ℕ} : List (Arc m) → Arc m → ℕ
  | [], _ => 0
  | a :: l, b => (if a = b then 1 else 0) + multArc l b

private lemma multArc_cons {m : ℕ} (a b : Arc m) (l : List (Arc m)) :
    (multArc (a :: l) b : ℝ) = (if b = a then (1 : ℝ) else 0) + (multArc l b : ℝ) := by
  rw [show multArc (a :: l) b = (if a = b then 1 else 0) + multArc l b from rfl]
  by_cases h : b = a
  · have h' : a = b := h.symm
    rw [if_pos h', if_pos h]
    push_cast <;> ring
  · have h' : ¬ a = b := fun hh => h hh.symm
    rw [if_neg h', if_neg h]
    push_cast <;> ring

private lemma arcInflow_count_list {n m : ℕ} (G : Digraph n m) (s : Fin n) :
    ∀ (l : List (Arc m)), WalkValid G s l →
      ∀ v : Fin n,
        arcInflow G (fun a => (multArc l a : ℝ)) v =
          (if walkEnd G s l = v then (1 : ℝ) else 0) - (if s = v then 1 else 0) := by
  intro l
  induction l generalizing s with
  | nil =>
      intro hv v
      have hzero : (fun a => (multArc ([] : List (Arc m)) a : ℝ)) = fun _ => 0 := by
        funext a; exact Nat.cast_zero
      rw [hzero, arcInflow_zero]
      unfold walkEnd
      by_cases hsv : s = v <;> simp [hsv]
  | cons a l ih =>
      intro hv v
      rcases hv with ⟨hsrc, htail⟩
      let f1 : Arc m → ℝ := fun b => if b = a then (1 : ℝ) else 0
      let f2 : Arc m → ℝ := fun b => (multArc l b : ℝ)
      have hcount : (fun b => (multArc (a :: l) b : ℝ)) = fun b => f1 b + f2 b := by
        funext b
        exact multArc_cons a b l
      rw [hcount, arcInflow_add, arcInflow_arcIndicator]
      have hih := ih (s := aDst G a) htail v
      have hih' : arcInflow G f2 v =
          (if walkEnd G (aDst G a) l = v then (1 : ℝ) else 0) -
            (if aDst G a = v then 1 else 0) := by
        simpa [f2] using hih
      rw [hih']
      have hend : walkEnd G s (a :: l) = walkEnd G (aDst G a) l := rfl
      rw [hend]
      rw [hsrc]
      by_cases hed : walkEnd G (aDst G a) l = v <;>
        by_cases hav : aDst G a = v <;>
        by_cases hsv : s = v <;> simp [hed, hav, hsv] <;> ring

private lemma arcInflow_count {n m : ℕ} (G : Digraph n m) (W : Walk G) (v : Fin n) :
    arcInflow G (fun a => (multArc W.arcs a : ℝ)) v =
      (if W.end = v then (1 : ℝ) else 0) - (if W.start = v then 1 else 0) := by
  rcases W with ⟨s, l, hv⟩
  exact arcInflow_count_list G s l hv v


private lemma multArc_pos_iff {m : ℕ} (l : List (Arc m)) (a : Arc m) :
    0 < multArc l a ↔ a ∈ l := by
  induction l with
  | nil => simp [multArc]
  | cons b l ih =>
      rw [show multArc (b :: l) a = (if b = a then 1 else 0) + multArc l a from rfl]
      by_cases h : a = b
      · subst h
        simp [ih]
      · have h' : b ≠ a := fun hh => h hh.symm
        simp [h, h', ih]

private noncomputable def decompArc {n m : ℕ} {G : Digraph n m}
    (L : List (Walk G × ℝ)) (a : Arc m) : ℝ :=
  (L.map fun p => p.2 * (multArc p.1.arcs a : ℝ)).sum

private noncomputable def decompStart {n m : ℕ} {G : Digraph n m}
    (L : List (Walk G × ℝ)) (v : Fin n) : ℝ :=
  (L.map fun p => if p.1.start = v then p.2 else 0).sum

private noncomputable def decompEnd {n m : ℕ} {G : Digraph n m}
    (L : List (Walk G × ℝ)) (v : Fin n) : ℝ :=
  (L.map fun p => if p.1.end = v then p.2 else 0).sum

private lemma arcInflow_smul {n m : ℕ} (G : Digraph n m) (c : ℝ) (f : Arc m → ℝ) (v : Fin n) :
    arcInflow G (fun a => c * f a) v = c * arcInflow G f v := by
  unfold arcInflow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

private lemma arcInflow_decomp {n m : ℕ} (G : Digraph n m)
    (L : List (Walk G × ℝ)) (v : Fin n) :
    arcInflow G (decompArc L) v = decompEnd L v - decompStart L v := by
  induction L with
  | nil =>
      have hzero : decompArc (G := G) [] = fun _ => 0 := by
        funext a; simp [decompArc]
      rw [hzero, arcInflow_zero]
      simp [decompEnd, decompStart]
  | cons p L ih =>
      obtain ⟨W, wt⟩ := p
      have hdec : decompArc (G := G) ((W, wt) :: L) =
          fun a => wt * (multArc W.arcs a : ℝ) + decompArc L a := by
        funext a; simp [decompArc, List.sum_cons]
      rw [hdec, arcInflow_add, arcInflow_smul, arcInflow_count, ih]
      simp only [decompEnd, decompStart, List.map_cons, List.sum_cons]
      by_cases he : W.end = v <;> by_cases hs : W.start = v <;> simp [he, hs] <;> ring

private lemma exists_extract_delta {n m : ℕ} (G : Digraph n m) (w : Arc m → ℝ)
    (hw : ∀ a, 0 ≤ w a) (W : Walk G) (hne : W.arcs ≠ [])
    (hpos : ∀ a ∈ W.arcs, 0 < w a) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ a, 0 ≤ w a - δ * (multArc W.arcs a : ℝ)) ∧
      (∀ a, 0 < multArc W.arcs a → δ * (multArc W.arcs a : ℝ) ≤ w a) ∧
      (∃ a ∈ W.arcs, w a - δ * (multArc W.arcs a : ℝ) = 0) := by
  let Pos : Finset (Arc m) := Finset.univ.filter (fun a => 0 < multArc W.arcs a)
  have hPos_ne : Pos.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil W.arcs hne
    refine ⟨a, ?_⟩
    simp [Pos, (multArc_pos_iff W.arcs a).2 ha]
  let ratio : Arc m → ℝ := fun a => w a / (multArc W.arcs a : ℝ)
  let vals : Finset ℝ := Pos.image ratio
  have hvals_ne : vals.Nonempty := hPos_ne.image ratio
  let δ : ℝ := vals.min' hvals_ne
  have hδmem : ∃ a ∈ Pos, ratio a = δ := by
    have hmem := Finset.min'_mem vals hvals_ne
    rcases Finset.mem_image.mp hmem with ⟨a, haPos, haeq⟩
    exact ⟨a, haPos, haeq⟩
  have hδpos : 0 < δ := by
    rcases hδmem with ⟨a, haPos, hratio⟩
    have hcnt : 0 < multArc W.arcs a := (Finset.mem_filter.mp haPos).2
    have hmem : a ∈ W.arcs := (multArc_pos_iff W.arcs a).1 hcnt
    have hwa : 0 < w a := hpos a hmem
    rw [← hratio]
    exact div_pos hwa (by exact_mod_cast hcnt)
  have hδle : ∀ a, 0 < multArc W.arcs a →
      δ ≤ w a / (multArc W.arcs a : ℝ) := by
    intro a hcnt
    have haPos : a ∈ Pos := by simp [Pos, hcnt]
    have haratio : ratio a ∈ vals := Finset.mem_image.mpr ⟨a, haPos, rfl⟩
    exact Finset.min'_le vals (ratio a) haratio
  refine ⟨δ, hδpos, ?_, ?_, ?_⟩
  · intro a
    by_cases hcnt : multArc W.arcs a = 0
    · simp [hcnt, hw a]
    · have hcntpos : 0 < multArc W.arcs a := Nat.pos_of_ne_zero hcnt
      have hle := hδle a hcntpos
      have hcast : (0 : ℝ) < (multArc W.arcs a : ℝ) := by exact_mod_cast hcntpos
      have hmul : δ * (multArc W.arcs a : ℝ) ≤ w a := by
        have := (le_div_iff₀ hcast).mp hle
        simpa [mul_comm] using this
      linarith
  · intro a hcntpos
    have hle := hδle a hcntpos
    have hcast : (0 : ℝ) < (multArc W.arcs a : ℝ) := by exact_mod_cast hcntpos
    have hmul : δ * (multArc W.arcs a : ℝ) ≤ w a := by
      have := (le_div_iff₀ hcast).mp hle
      simpa [mul_comm] using this
    exact hmul
  · rcases hδmem with ⟨a0, ha0Pos, hratio⟩
    have hcntpos : 0 < multArc W.arcs a0 := (Finset.mem_filter.mp ha0Pos).2
    have hmem : a0 ∈ W.arcs := (multArc_pos_iff W.arcs a0).1 hcntpos
    refine ⟨a0, hmem, ?_⟩
    have hcast : (multArc W.arcs a0 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hcntpos
    have hwval : w a0 = δ * (multArc W.arcs a0 : ℝ) := by
      rw [← hratio]
      dsimp [ratio]
      field_simp [hcast]
    rw [hwval]
    ring


private lemma list_finRange_sum {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n), List.toFinset_finRange]

private lemma walk_exists_first_arc {n m : ℕ} (G : Digraph n m) (W : Walk G)
    (hne : W.arcs ≠ []) :
    ∃ (a : Arc m) (rest : List (Arc m)), W.arcs = a :: rest ∧
      aSrc G a = W.start ∧ a ∈ W.arcs := by
  rcases W with ⟨s, l, hv⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
      rcases hv with ⟨hsrc, htail⟩
      exact ⟨a, rest, rfl, hsrc, by simp⟩

private lemma walk_exists_last_arc_aux {n m : ℕ} (G : Digraph n m) (s : Fin n) :
    ∀ (l : List (Arc m)), WalkValid G s l → l ≠ [] →
      ∃ (init : List (Arc m)) (a : Arc m), l = init ++ [a] ∧
        aDst G a = walkEnd G s l ∧ a ∈ l := by
  intro l
  induction l generalizing s with
  | nil => intro hv hne; exact absurd rfl hne
  | cons b l ih =>
      intro hv hne
      rcases hv with ⟨hsrc, htail⟩
      cases l with
      | nil =>
          exact ⟨[], b, by simp, rfl, by simp⟩
      | cons c l' =>
          obtain ⟨init, a, hl, hdst, hamem⟩ :=
            ih (aDst G b) htail (by simp)
          refine ⟨b :: init, a, ?_, ?_, ?_⟩
          · rw [hl]; simp
          · simpa [walkEnd] using hdst
          · exact List.mem_cons_of_mem b hamem

private lemma walk_exists_last_arc {n m : ℕ} (G : Digraph n m) (W : Walk G)
    (hne : W.arcs ≠ []) :
    ∃ (init : List (Arc m)) (a : Arc m), W.arcs = init ++ [a] ∧
      aDst G a = W.end ∧ a ∈ W.arcs := by
  rcases W with ⟨s, l, hv⟩
  exact walk_exists_last_arc_aux G s l hv hne

private lemma arcInflow_eq_in_sub_out {n m : ℕ} (G : Digraph n m) (w : Arc m → ℝ) (v : Fin n) :
    arcInflow G w v =
      (∑ a : Arc m, if aDst G a = v then w a else 0) -
        (∑ a : Arc m, if aSrc G a = v then w a else 0) := by
  unfold arcInflow
  rw [Finset.sum_sub_distrib]


private lemma support_card_lt {α : Type*} [Fintype α] [DecidableEq α] {w w' : α → ℝ}
    (hnonneg' : ∀ a, 0 ≤ w' a) (hle : ∀ a, w' a ≤ w a)
    {a0 : α} (ha0w : w a0 ≠ 0) (ha0w' : w' a0 = 0) :
    (Finset.univ.filter fun a => w' a ≠ 0).card <
      (Finset.univ.filter fun a => w a ≠ 0).card := by
  let S : Finset α := Finset.univ.filter fun a => w a ≠ 0
  let S' : Finset α := Finset.univ.filter fun a => w' a ≠ 0
  have hsub : S' ⊆ S := by
    intro a ha
    have hne : w' a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hpos : 0 < w' a := lt_of_le_of_ne (hnonneg' a) (Ne.symm hne)
    have hposw : 0 < w a := lt_of_lt_of_le hpos (hle a)
    simp [S, ne_of_gt hposw]
  have ha0S : a0 ∈ S := by simp [S, ha0w]
  have ha0not : a0 ∉ S' := by simp [S', ha0w']
  have hssub : S' ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro hEq
    apply ha0not
    rw [hEq]
    exact ha0S
  exact Finset.card_lt_card hssub

private theorem exists_walk_decomp_aux {n m : ℕ} (G : Digraph n m) :
    ∀ (N : ℕ) (w : Arc m → ℝ),
      (∀ a, 0 ≤ w a) →
      ∀ (x y : Fin n → ℝ), (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ y v) →
      (∀ v, arcInflow G w v = y v - x v) →
      (Finset.univ.filter (fun a => w a ≠ 0)).card ≤ N →
      ∃ L : List (Walk G × ℝ),
        (∀ p ∈ L, 0 ≤ p.2) ∧
        (∀ a, decompArc L a ≤ w a) ∧
        (∀ v, decompStart L v = x v) ∧
        (∀ v, decompEnd L v = y v) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro w hw x y hx hy hdiv hN
      let S : Finset (Arc m) := Finset.univ.filter fun a => w a ≠ 0
      by_cases hS0 : S.card = 0
      · have hwzero : ∀ a, w a = 0 := by
          intro a
          by_contra hne
          have haS : a ∈ S := by simp [S, hne]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
          omega
        have hxy : ∀ v, x v = y v := by
          intro v
          have h0 : arcInflow G w v = 0 := by
            unfold arcInflow
            apply Finset.sum_eq_zero
            intro a _
            simp [hwzero a]
          have hd := hdiv v
          rw [h0] at hd
          linarith
        let zeroW : Fin n → Walk G := fun v => mkWalk G v [] trivial
        let L : List (Walk G × ℝ) := (List.finRange n).map fun v => (zeroW v, x v)
        refine ⟨L, ?_, ?_, ?_, ?_⟩
        · intro p hp
          have hp' : ∃ v : Fin n, (zeroW v, x v) = p := by
            simpa [L] using hp
          rcases hp' with ⟨v, rfl⟩
          exact hx v
        · intro a
          have hzero : decompArc L a = 0 := by
            unfold decompArc
            simp only [L, List.map_map, Function.comp_def, zeroW, mkWalk]
            have hz : (multArc ([] : List (Arc m)) a : ℝ) = 0 := by
              rw [show multArc ([] : List (Arc m)) a = 0 from rfl]
              simp
            rw [list_finRange_sum]
            simp [hz]
          rw [hzero]
          exact hw a
        · intro v
          unfold decompStart
          have hmap : (L.map fun p : Walk G × ℝ =>
              if p.1.start = v then p.2 else 0) =
              (List.finRange n).map fun u : Fin n => if u = v then x u else 0 := by
            simp only [L, List.map_map, Function.comp_def, zeroW, mkWalk]
          rw [hmap, list_finRange_sum]
          simpa using (Finset.sum_ite_eq' (s := (Finset.univ : Finset (Fin n))) v
            (fun u : Fin n => x u))
        · intro v
          unfold decompEnd
          have hmap : (L.map fun p : Walk G × ℝ =>
              if p.1.end = v then p.2 else 0) =
              (List.finRange n).map fun u : Fin n => if u = v then y u else 0 := by
            simp only [L, List.map_map, Function.comp_def, zeroW, mkWalk, Walk.end,
              walkEnd]
            apply List.map_congr_left
            intro u _
            by_cases huv : u = v
            · subst huv; simp [hxy]
            · simp [huv]
          rw [hmap, list_finRange_sum]
          simpa using (Finset.sum_ite_eq' (s := (Finset.univ : Finset (Fin n))) v
            (fun u : Fin n => y u))
      · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
        rcases exists_cycle_or_path G S hSne with
          ⟨W, hWne, hWclosed, hWS⟩ | ⟨W, hWne, hWS, hWsrc, hWsink⟩
        · -- closed walk: remove it and keep x, y
          have hpos : ∀ a ∈ W.arcs, 0 < w a := by
            intro a ha
            have haS : a ∈ S := hWS a ha
            have hne0 : w a ≠ 0 := (Finset.mem_filter.mp haS).2
            exact lt_of_le_of_ne (hw a) (Ne.symm hne0)
          obtain ⟨δ, hδpos, hnonneg, hbound, hzero⟩ :=
            exists_extract_delta G w hw W hWne hpos
          let w' : Arc m → ℝ := fun a => w a - δ * (multArc W.arcs a : ℝ)
          have hw' : ∀ a, 0 ≤ w' a := hnonneg
          have hw'le : ∀ a, w' a ≤ w a := by
            intro a
            show w a - δ * (multArc W.arcs a : ℝ) ≤ w a
            have hmul : 0 ≤ δ * (multArc W.arcs a : ℝ) := by
              apply mul_nonneg (le_of_lt hδpos)
              positivity
            linarith
          have hdiv' : ∀ v, arcInflow G w' v = y v - x v := by
            intro v
            have hlin := arcInflow_sub_smul G w
              (fun a => (multArc W.arcs a : ℝ)) δ v
            rw [show w' = fun a => w a - δ * (multArc W.arcs a : ℝ) from rfl, hlin,
              arcInflow_count]
            have hzeroind : (if W.end = v then (1 : ℝ) else 0) -
                (if W.start = v then 1 else 0) = 0 := by
              rw [hWclosed]; ring
            rw [hzeroind, mul_zero, sub_zero, hdiv v]
          let S' : Finset (Arc m) := Finset.univ.filter fun a => w' a ≠ 0
          obtain ⟨a0, ha0mem, ha0zero⟩ := hzero
          have ha0S : w a0 ≠ 0 := (Finset.mem_filter.mp (hWS a0 ha0mem)).2
          have hcardlt : S'.card < S.card :=
            support_card_lt hw' hw'le ha0S ha0zero
          have hNlt : S'.card < N := lt_of_lt_of_le hcardlt hN
          obtain ⟨L', hL'w, hL'arc, hL'start, hL'end⟩ :=
            ih S'.card hNlt w' hw' x y hx hy hdiv' le_rfl
          refine ⟨L', hL'w, ?_, hL'start, hL'end⟩
          intro a
          calc
            decompArc L' a ≤ w' a := hL'arc a
            _ ≤ w a := hw'le a
        · -- source-to-sink path: extract it and adjust x, y
          have hpos : ∀ a ∈ W.arcs, 0 < w a := by
            intro a ha
            have haS : a ∈ S := hWS a ha
            have hne0 : w a ≠ 0 := (Finset.mem_filter.mp haS).2
            exact lt_of_le_of_ne (hw a) (Ne.symm hne0)
          obtain ⟨δ, hδpos, hnonneg, hbound, hzero⟩ :=
            exists_extract_delta G w hw W hWne hpos
          let w' : Arc m → ℝ := fun a => w a - δ * (multArc W.arcs a : ℝ)
          have hw' : ∀ a, 0 ≤ w' a := hnonneg
          have hw'le : ∀ a, w' a ≤ w a := by
            intro a
            show w a - δ * (multArc W.arcs a : ℝ) ≤ w a
            have hmul : 0 ≤ δ * (multArc W.arcs a : ℝ) := by
              apply mul_nonneg (le_of_lt hδpos)
              positivity
            linarith
          have hdelta_count : ∀ a, 0 < multArc W.arcs a →
              δ ≤ w a := by
            intro a hcnt
            have hb := hbound a hcnt
            have hcnt1 : (1 : ℝ) ≤ (multArc W.arcs a : ℝ) := by
              exact_mod_cast hcnt
            have hδnonneg : 0 ≤ δ := le_of_lt hδpos
            have h1 : δ ≤ δ * (multArc W.arcs a : ℝ) := by
              calc
                δ = δ * 1 := by ring
                _ ≤ δ * (multArc W.arcs a : ℝ) :=
                  mul_le_mul_of_nonneg_left hcnt1 hδnonneg
            linarith
          -- δ ≤ x (W.start)
          have hδxstart : δ ≤ x W.start := by
            obtain ⟨afirst, rest, harcsFirst, hsrcFirst, hafirstMem⟩ :=
              walk_exists_first_arc G W hWne
            have hcntFirst : 0 < multArc W.arcs afirst :=
              (multArc_pos_iff W.arcs afirst).2 hafirstMem
            have hδleFirst : δ ≤ w afirst := hdelta_count afirst hcntFirst
            -- incoming at start is zero
            have hin0 : (∑ a : Arc m, if aDst G a = W.start then w a else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro a _
              by_cases hdst : aDst G a = W.start
              · rw [if_pos hdst]
                have hwa0 : w a = 0 := by
                  by_contra hwne
                  have haS : a ∈ S := by simp [S, hwne]
                  exact hWsrc a haS hdst
                rw [hwa0]
              · rw [if_neg hdst]
            have hdivStart := hdiv W.start
            rw [arcInflow_eq_in_sub_out, hin0] at hdivStart
            -- hdivStart : 0 - out = y start - x start
            have houtLe : (∑ a : Arc m, if aSrc G a = W.start then w a else 0) ≤ x W.start := by
              have hystart : 0 ≤ y W.start := hy W.start
              linarith
            have hsingleLe : w afirst ≤
                (∑ a : Arc m, if aSrc G a = W.start then w a else 0) := by
              rw [← Finset.sum_filter]
              let T : Finset (Arc m) := Finset.univ.filter fun a => aSrc G a = W.start
              have haT : afirst ∈ T := by
                simp [T]
                exact hsrcFirst
              have hle_sum : ∀ a ∈ T, 0 ≤ w a := fun a _ => hw a
              have := Finset.single_le_sum hle_sum haT
              simpa [T] using this
            linarith
          -- δ ≤ y (W.end)
          have hδyend : δ ≤ y W.end := by
            obtain ⟨init, alast, harcsLast, hdstLast, halastMem⟩ :=
              walk_exists_last_arc G W hWne
            have hcntLast : 0 < multArc W.arcs alast :=
              (multArc_pos_iff W.arcs alast).2 halastMem
            have hδleLast : δ ≤ w alast := hdelta_count alast hcntLast
            have hout0 : (∑ a : Arc m, if aSrc G a = W.end then w a else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro a _
              by_cases hsrc : aSrc G a = W.end
              · rw [if_pos hsrc]
                have hwa0 : w a = 0 := by
                  by_contra hwne
                  have haS : a ∈ S := by simp [S, hwne]
                  exact hWsink a haS hsrc
                rw [hwa0]
              · rw [if_neg hsrc]
            have hdivEnd := hdiv W.end
            rw [arcInflow_eq_in_sub_out, hout0] at hdivEnd
            have hinLe : (∑ a : Arc m, if aDst G a = W.end then w a else 0) ≤ y W.end := by
              have hxend : 0 ≤ x W.end := hx W.end
              linarith
            have hsingleLe : w alast ≤
                (∑ a : Arc m, if aDst G a = W.end then w a else 0) := by
              rw [← Finset.sum_filter]
              let T : Finset (Arc m) := Finset.univ.filter fun a => aDst G a = W.end
              have haT : alast ∈ T := by
                simp [T]
                exact hdstLast
              have hle_sum : ∀ a ∈ T, 0 ≤ w a := fun a _ => hw a
              have := Finset.single_le_sum hle_sum haT
              simpa [T] using this
            linarith
          let x' : Fin n → ℝ := fun z => if W.start = z then x z - δ else x z
          let y' : Fin n → ℝ := fun z => if W.end = z then y z - δ else y z
          have hx' : ∀ z, 0 ≤ x' z := by
            intro z
            by_cases hz : W.start = z
            · simp [x', hz]
              subst z
              linarith
            · simp [x', hz]
              exact hx z
          have hy' : ∀ z, 0 ≤ y' z := by
            intro z
            by_cases hz : W.end = z
            · simp [y', hz]
              subst z
              linarith
            · simp [y', hz]
              exact hy z
          have hdiv' : ∀ z, arcInflow G w' z = y' z - x' z := by
            intro z
            have hlin := arcInflow_sub_smul G w
              (fun a => (multArc W.arcs a : ℝ)) δ z
            rw [show w' = fun a => w a - δ * (multArc W.arcs a : ℝ) from rfl, hlin,
              arcInflow_count, hdiv z]
            simp only [x', y']
            by_cases hs : W.start = z <;> by_cases he : W.end = z <;>
              simp [hs, he] <;> ring
          let S' : Finset (Arc m) := Finset.univ.filter fun a => w' a ≠ 0
          obtain ⟨a0, ha0mem, ha0zero⟩ := hzero
          have ha0S : w a0 ≠ 0 := (Finset.mem_filter.mp (hWS a0 ha0mem)).2
          have hcardlt : S'.card < S.card :=
            support_card_lt hw' hw'le ha0S ha0zero
          have hNlt : S'.card < N := lt_of_lt_of_le hcardlt hN
          obtain ⟨L', hL'w, hL'arc, hL'start, hL'end⟩ :=
            ih S'.card hNlt w' hw' x' y' hx' hy' hdiv' le_rfl
          refine ⟨(W, δ) :: L', ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact le_of_lt hδpos
            · exact hL'w p hp
          · intro a
            have harc : decompArc ((W, δ) :: L') a =
                δ * (multArc W.arcs a : ℝ) + decompArc L' a := by
              simp [decompArc, List.sum_cons]
            rw [harc]
            have hle := hL'arc a
            have hw'a : w' a = w a - δ * (multArc W.arcs a : ℝ) := rfl
            linarith
          · intro z
            have hst : decompStart ((W, δ) :: L') z =
                (if W.start = z then δ else 0) + decompStart L' z := by
              simp [decompStart, List.sum_cons]
            rw [hst, hL'start]
            simp only [x']
            by_cases hz : W.start = z
            · simp [hz]
            · simp [hz]
          · intro z
            have hen : decompEnd ((W, δ) :: L') z =
                (if W.end = z then δ else 0) + decompEnd L' z := by
              simp [decompEnd, List.sum_cons]
            rw [hen, hL'end]
            simp only [y']
            by_cases hz : W.end = z
            · simp [hz]
            · simp [hz]


private lemma list_map_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_nonneg (h a (by simp))
        (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp))
        (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private noncomputable def arcOfSigned {m : ℕ} (f : Fin m → ℝ) (a : Arc m) : ℝ :=
  match a with
  | (false, e) => max (f e) 0
  | (true, e) => max (-(f e)) 0

private lemma arcOfSigned_nonneg {m : ℕ} (f : Fin m → ℝ) : ∀ a, 0 ≤ arcOfSigned f a := by
  intro a
  rcases a with ⟨b, e⟩
  cases b <;> simp [arcOfSigned]

private lemma signedArc_arcOfSigned {m : ℕ} (f : Fin m → ℝ) (e : Fin m) :
    signedArc (arcOfSigned f) e = f e := by
  unfold signedArc
  change max (f e) 0 - max (-(f e)) 0 = f e
  by_cases h : 0 ≤ f e
  · have hf : -(f e) ≤ 0 := by linarith
    rw [max_eq_left h, max_eq_right hf]
    ring
  · have hf : f e ≤ 0 := le_of_not_ge h
    have hneg : 0 ≤ -(f e) := by linarith
    rw [max_eq_right hf, max_eq_left hneg]
    ring

-- Sketch: decompose a flow routing `s₀ − t₀` (with `s₀, t₀ ≥ 0`) into paths from sources to sinks
-- plus cycles, path weights summing to `s₀(v)` at each start and `t₀(v)` at each end; scale the
-- paths starting at `v` by `s v / s₀ v` (0 if `s₀ v = 0`); drop cycles. Edge loads only decrease.
theorem x4h_subflow {κ : ℝ} (hκ : 0 ≤ κ) {s₀ t₀ : Fin n → ℝ}
    (hs₀ : ∀ v, 0 ≤ s₀ v) (ht₀ : ∀ v, 0 ≤ t₀ v)
    (hf : Routable G c (fun v => t₀ v - s₀ v) κ)
    {s : Fin n → ℝ} (hs : ∀ v, 0 ≤ s v ∧ s v ≤ s₀ v) :
    ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ t₀ v) ∧ Routable G c (fun v => t v - s v) κ := by
  rcases hf with ⟨f, hfdiv, hfb⟩
  let w : Arc m → ℝ := arcOfSigned f
  have hw : ∀ a, 0 ≤ w a := arcOfSigned_nonneg f
  have hdiv : ∀ v, arcInflow G w v = t₀ v - s₀ v := by
    intro v
    rw [arcInflow_eq_inflow]
    have hsw : signedArc w = f := funext (signedArc_arcOfSigned f)
    rw [hsw]
    exact hfdiv v
  obtain ⟨L, hLw, hLarc, hLstart, hLend⟩ :=
    exists_walk_decomp_aux G
      (Finset.univ.filter fun a => w a ≠ 0).card w hw s₀ t₀ hs₀ ht₀ hdiv le_rfl
  let scale : Walk G → ℝ := fun W =>
    if s₀ W.start = 0 then 0 else s W.start / s₀ W.start
  have hscale_nonneg : ∀ W, 0 ≤ scale W := by
    intro W
    unfold scale
    by_cases h0 : s₀ W.start = 0
    · simp [h0]
    · rw [if_neg h0]
      exact div_nonneg (hs W.start).1 (le_of_lt (lt_of_le_of_ne (hs₀ W.start) (Ne.symm h0)))
  have hscale_le : ∀ W, scale W ≤ 1 := by
    intro W
    unfold scale
    by_cases h0 : s₀ W.start = 0
    · simp [h0]
    · rw [if_neg h0]
      have hpos : 0 < s₀ W.start :=
        lt_of_le_of_ne (hs₀ W.start) (Ne.symm h0)
      exact (div_le_one hpos).2 (hs W.start).2
  have hscale_mul : ∀ W, scale W * s₀ W.start = s W.start := by
    intro W
    unfold scale
    by_cases h0 : s₀ W.start = 0
    · simp [h0]
      have hle := (hs W.start).2
      rw [h0] at hle
      have hsv : s W.start = 0 := le_antisymm hle (hs W.start).1
      simp [hsv]
    · rw [if_neg h0]
      field_simp [h0]
  let Lnew : List (Walk G × ℝ) := L.map fun p => (p.1, p.2 * scale p.1)
  let wnew : Arc m → ℝ := decompArc Lnew
  let t : Fin n → ℝ := decompEnd Lnew
  have hLnew_w : ∀ p ∈ Lnew, 0 ≤ p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact mul_nonneg (hLw q hq) (hscale_nonneg q.1)
  have hwnew_nonneg : ∀ a, 0 ≤ wnew a := by
    intro a
    unfold wnew decompArc
    apply list_map_sum_nonneg
    intro p hp
    have hpw := hLnew_w p hp
    have hm : (0 : ℝ) ≤ (multArc p.1.arcs a : ℝ) := by exact_mod_cast Nat.zero_le _
    exact mul_nonneg hpw hm
  have hwnew_le : ∀ a, wnew a ≤ w a := by
    intro a
    calc
      wnew a ≤ decompArc L a := by
        unfold wnew decompArc
        have heq : (Lnew.map fun p : Walk G × ℝ =>
            p.2 * (multArc p.1.arcs a : ℝ)) =
            L.map fun p : Walk G × ℝ =>
              (p.2 * scale p.1) * (multArc p.1.arcs a : ℝ) := by
          simp [Lnew, List.map_map, Function.comp_def]
        rw [heq]
        apply list_map_sum_le
        intro p hp
        have hwt : 0 ≤ p.2 := hLw p hp
        have hsc : scale p.1 ≤ 1 := hscale_le p.1
        have hm : (0 : ℝ) ≤ (multArc p.1.arcs a : ℝ) := by exact_mod_cast Nat.zero_le _
        have hle1 : p.2 * scale p.1 ≤ p.2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hle1 hm
      _ ≤ w a := hLarc a
  have hstart_new : ∀ v, decompStart Lnew v = s v := by
    intro v
    let rv : ℝ := if s₀ v = 0 then 0 else s v / s₀ v
    have hterm : (Lnew.map fun p : Walk G × ℝ =>
        if p.1.start = v then p.2 else 0) =
        L.map fun p : Walk G × ℝ =>
          rv * (if p.1.start = v then p.2 else 0) := by
      simp only [Lnew, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro p hp
      by_cases hsv : p.1.start = v
      · rw [if_pos hsv]
        have hscale_eq : scale p.1 = rv := by
          unfold scale rv
          rw [hsv]
        rw [hscale_eq]
        rw [if_pos hsv]
        ring
      · rw [if_neg hsv, if_neg hsv, mul_zero]
    unfold decompStart
    change (Lnew.map fun p : Walk G × ℝ =>
      if p.1.start = v then p.2 else 0).sum = s v
    rw [hterm, List.sum_map_mul_left]
    have hfold : (L.map fun p : Walk G × ℝ =>
        if p.1.start = v then p.2 else 0).sum = decompStart L v := rfl
    rw [hfold, hLstart]
    dsimp [rv]
    by_cases h0 : s₀ v = 0
    · simp [h0]
      have hle := (hs v).2
      rw [h0] at hle
      linarith [hs v]
    · rw [if_neg h0]
      field_simp [h0]
  have ht_nonneg : ∀ v, 0 ≤ t v := by
    intro v
    unfold t decompEnd
    apply list_map_sum_nonneg
    intro p hp
    by_cases h : p.1.end = v
    · simp [h, hLnew_w p hp]
    · simp [h]
  have ht_le : ∀ v, t v ≤ t₀ v := by
    intro v
    calc
      t v = (L.map fun p : Walk G × ℝ =>
          if p.1.end = v then p.2 * scale p.1 else 0).sum := by
        unfold t decompEnd
        have heq : (Lnew.map fun p : Walk G × ℝ =>
            if p.1.end = v then p.2 else 0) =
            L.map fun p : Walk G × ℝ =>
              if p.1.end = v then p.2 * scale p.1 else 0 := by
          simp [Lnew, List.map_map, Function.comp_def]
        rw [heq]
      _ ≤ (L.map fun p : Walk G × ℝ =>
          if p.1.end = v then p.2 else 0).sum := by
        apply list_map_sum_le
        intro p hp
        by_cases h : p.1.end = v
        · rw [if_pos h, if_pos h]
          have hwt : 0 ≤ p.2 := hLw p hp
          have hsc : scale p.1 ≤ 1 := hscale_le p.1
          nlinarith
        · rw [if_neg h, if_neg h]
      _ = decompEnd L v := rfl
      _ = t₀ v := hLend v
  refine ⟨t, fun v => ⟨ht_nonneg v, ht_le v⟩, ?_⟩
  refine ⟨signedArc wnew, ?_, ?_⟩
  · intro v
    rw [← arcInflow_eq_inflow, arcInflow_decomp, hstart_new]
  · intro e
    have hfwd_nonneg : 0 ≤ wnew (false, e) := hwnew_nonneg _
    have hbwd_nonneg : 0 ≤ wnew (true, e) := hwnew_nonneg _
    have hleF : wnew (false, e) ≤ w (false, e) := hwnew_le _
    have hleB : wnew (true, e) ≤ w (true, e) := hwnew_le _
    have hwSum : w (false, e) + w (true, e) = |f e| := by
      change max (f e) 0 + max (-(f e)) 0 = |f e|
      by_cases h : 0 ≤ f e
      · rw [max_eq_left h]
        have hneg : -(f e) ≤ 0 := by linarith
        rw [max_eq_right hneg, abs_of_nonneg h]
        ring
      · have hf : f e ≤ 0 := le_of_not_ge h
        have hneg : 0 ≤ -(f e) := by linarith
        rw [max_eq_right hf, max_eq_left hneg, abs_of_nonpos hf]
        ring
    have habs : |wnew (false, e) - wnew (true, e)| ≤
        wnew (false, e) + wnew (true, e) := by
      rcases le_total (wnew (true, e)) (wnew (false, e)) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
    calc
      |signedArc wnew e| = |wnew (false, e) - wnew (true, e)| := rfl
      _ ≤ wnew (false, e) + wnew (true, e) := habs
      _ ≤ w (false, e) + w (true, e) := add_le_add hleF hleB
      _ = |f e| := hwSum
      _ ≤ κ * c e := hfb e


private def cutList {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ) : List (Arc m) → List (Arc m)
  | [] => []
  | a :: l =>
      if P (aSrc G a) = P (aDst G a) then a :: cutList G P l else []

private lemma cutList_valid {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    {s : Fin n} {l : List (Arc m)} (hv : WalkValid G s l) :
    WalkValid G s (cutList G P l) := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih =>
      rcases hv with ⟨hsrc, htail⟩
      unfold cutList
      by_cases hcross : P (aSrc G a) = P (aDst G a)
      · rw [if_pos hcross]
        exact ⟨hsrc, ih htail⟩
      · rw [if_neg hcross]
        trivial

private lemma cutList_end_same {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    {s : Fin n} {l : List (Arc m)} (hv : WalkValid G s l) :
    P (walkEnd G s (cutList G P l)) = P s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
      rcases hv with ⟨hsrc, htail⟩
      unfold cutList
      by_cases hcross : P (aSrc G a) = P (aDst G a)
      · rw [if_pos hcross]
        have htail_eq := ih htail
        -- walkEnd G s (a :: cutList l) = walkEnd G (aDst a) (cutList l)
        calc
          P (walkEnd G s (a :: cutList G P l)) =
              P (walkEnd G (aDst G a) (cutList G P l)) := rfl
          _ = P (aDst G a) := htail_eq
          _ = P (aSrc G a) := hcross.symm
          _ = P s := by rw [hsrc]
      · rw [if_neg hcross]
        rfl

private def cutWalk {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    (W : Walk G) : Walk G :=
  mkWalk G W.start (cutList G P W.arcs) (cutList_valid G P W.valid)

private lemma cutWalk_start {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    (W : Walk G) : (cutWalk G P W).start = W.start := rfl

private lemma cutWalk_end_cluster {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    (W : Walk G) : P (cutWalk G P W).end = P W.start := by
  show P (walkEnd G W.start (cutList G P W.arcs)) = P W.start
  exact cutList_end_same G P W.valid

private lemma multArc_cutList_le {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    (l : List (Arc m)) (a : Arc m) :
    multArc (cutList G P l) a ≤ multArc l a := by
  induction l with
  | nil => simp [cutList]
  | cons b l ih =>
      unfold cutList
      by_cases hcross : P (aSrc G b) = P (aDst G b)
      · rw [if_pos hcross]
        rw [show multArc (b :: cutList G P l) a =
            (if b = a then 1 else 0) + multArc (cutList G P l) a from rfl]
        rw [show multArc (b :: l) a =
            (if b = a then 1 else 0) + multArc l a from rfl]
        omega
      · rw [if_neg hcross]
        exact Nat.zero_le _

private lemma cutList_property {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    {s : Fin n} {l : List (Arc m)} (hv : WalkValid G s l) :
    (cutList G P l = l ∧ walkEnd G s (cutList G P l) = walkEnd G s l) ∨
    (∃ a ∈ l, aSrc G a = walkEnd G s (cutList G P l) ∧
      P (aSrc G a) ≠ P (aDst G a)) := by
  induction l generalizing s with
  | nil => left; simp [cutList, walkEnd]
  | cons b l ih =>
      rcases hv with ⟨hsrc, htail⟩
      unfold cutList
      by_cases hcross : P (aSrc G b) = P (aDst G b)
      · rw [if_pos hcross]
        rcases ih htail with ⟨hcut, hend⟩ | ⟨a, haMem, haSrc, haCross⟩
        · left
          constructor
          · simp [hcut]
          · simp [walkEnd, hend]
        · right
          refine ⟨a, List.mem_cons_of_mem b haMem, ?_, haCross⟩
          show aSrc G a = walkEnd G (aDst G b) (cutList G P l)
          exact haSrc
      · rw [if_neg hcross]
        right
        refine ⟨b, by simp, ?_, hcross⟩
        show aSrc G b = s
        exact hsrc

private noncomputable def crossCount {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    (W : Walk G) (v : Fin n) : ℝ :=
  ∑ a : Arc m, if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
    then (multArc W.arcs a : ℝ) else 0

private lemma crossCount_nonneg {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    (W : Walk G) (v : Fin n) : 0 ≤ crossCount G P W v := by
  unfold crossCount
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact_mod_cast Nat.zero_le _
  · exact le_rfl

private lemma crossCount_ge_one {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ)
    (W : Walk G) (v : Fin n) (a : Arc m) (haMem : a ∈ W.arcs)
    (haSrc : aSrc G a = v) (haCross : P (aSrc G a) ≠ P (aDst G a)) :
    1 ≤ crossCount G P W v := by
  unfold crossCount
  let cond : Arc m → Prop := fun b => P (aSrc G b) ≠ P (aDst G b) ∧ aSrc G b = v
  let T : Finset (Arc m) := Finset.univ.filter cond
  have haT : a ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, cond]
    exact ⟨by simpa [haSrc] using haCross, haSrc⟩
  have hcnt_pos : 0 < multArc W.arcs a := (multArc_pos_iff W.arcs a).2 haMem
  have hcnt_one : (1 : ℝ) ≤ (multArc W.arcs a : ℝ) := by exact_mod_cast hcnt_pos
  have hsum_ge : (multArc W.arcs a : ℝ) ≤
      ∑ b : Arc m, if cond b then (multArc W.arcs b : ℝ) else 0 := by
    rw [Finset.sum_ite]
    -- convert filter sum
    have hsingle := Finset.single_le_sum (s := T)
      (f := fun b => (multArc W.arcs b : ℝ)) ?_ haT
    · simpa [T] using hsingle
    · intro b _; exact_mod_cast Nat.zero_le _
  calc
    (1 : ℝ) ≤ (multArc W.arcs a : ℝ) := hcnt_one
    _ ≤ ∑ b : Arc m, if cond b then (multArc W.arcs b : ℝ) else 0 := hsum_ge


private lemma list_sum_mul_finset_sum {α β : Type*} [Fintype β]
    (L : List α) (w : α → ℝ) (f : α → β → ℝ) :
    (L.map fun p => w p * (∑ a : β, f p a)).sum =
      ∑ a : β, (L.map fun p => w p * f p a).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.mul_sum, ih, Finset.sum_add_distrib]

private lemma sum_arc_cross_src_eq_degIn {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (P : Fin n → ℕ) (v : Fin n) :
    (∑ a : Arc m, if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
      then c a.2 else 0) = degIn G c (CrossP G P) v := by
  classical
  unfold degIn CrossP
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  dsimp [aSrc, aDst]
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    by_cases hne : P (G.tail e) = P (G.head e) <;>
    simp [ht, hh, hne]
  all_goals
    try ring
  all_goals
    by_cases h : P (G.tail e) = P v
    · rw [if_pos h, if_pos h.symm]
    · have h' : ¬ P v = P (G.tail e) := fun hh => h hh.symm
      rw [if_neg h, if_neg h']

private lemma cutDemand_indicator_eq {n : ℕ} (a : Fin n) (wt : ℝ)
    (C : Finset (Fin n)) :
    cutDemand (fun u : Fin n => if a = u then wt else 0) C =
      if a ∈ C then wt else 0 := by
  unfold cutDemand
  rw [show (∑ u ∈ C, if a = u then wt else 0) =
      (∑ u ∈ C, if u = a then wt else 0) by
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : u = a
    · rw [if_pos h.symm, if_pos h]
    · have h' : ¬ a = u := fun hh => h hh.symm
      rw [if_neg h', if_neg h]]
  simp [Finset.sum_ite_eq']

private lemma cutDemand_decomp_zero {n m : ℕ} (G : Digraph n m) (P : Fin n → ℕ) :
    ∀ (M : List (Walk G × ℝ)),
      (∀ p ∈ M, P p.1.end = P p.1.start) →
      ∀ (C : Finset (Fin n)) (k : ℕ), (∀ u, u ∈ C ↔ P u = k) →
        cutDemand (fun v => decompStart M v - decompEnd M v) C = 0 := by
  intro M
  induction M with
  | nil =>
      intro hsame C k hC
      simp [decompStart, decompEnd, cutDemand]
  | cons p M ih =>
      intro hsame C k hC
      obtain ⟨W, wt⟩ := p
      have hWsame : P W.end = P W.start := hsame (W, wt) (by simp)
      have hM_same : ∀ q ∈ M, P q.1.end = P q.1.start := by
        intro q hq; exact hsame q (List.mem_cons_of_mem _ hq)
      have hih := ih hM_same C k hC
      have hfun : (fun v => decompStart ((W, wt) :: M) v - decompEnd ((W, wt) :: M) v) =
          fun v => ((if W.start = v then wt else 0) - (if W.end = v then wt else 0)) +
            (decompStart M v - decompEnd M v) := by
        funext v
        simp [decompStart, decompEnd, List.sum_cons]
        ring
      rw [hfun]
      have hlinear : cutDemand (fun v => ((if W.start = v then wt else 0) -
          (if W.end = v then wt else 0)) + (decompStart M v - decompEnd M v)) C =
          cutDemand (fun v => (if W.start = v then wt else 0) -
            (if W.end = v then wt else 0)) C +
          cutDemand (fun v => decompStart M v - decompEnd M v) C := by
        unfold cutDemand
        rw [Finset.sum_add_distrib]
      have hsub : cutDemand (fun v => (if W.start = v then wt else 0) -
          (if W.end = v then wt else 0)) C =
          cutDemand (fun v => if W.start = v then wt else 0) C -
          cutDemand (fun v => if W.end = v then wt else 0) C := by
        unfold cutDemand
        rw [Finset.sum_sub_distrib]
      rw [hlinear, hsub, cutDemand_indicator_eq, cutDemand_indicator_eq, hih]
      have hmem_iff : (W.start ∈ C) ↔ (W.end ∈ C) := by
        rw [hC W.start, hC W.end, hWsame]
      by_cases hmem : W.start ∈ C
      · have hmem2 : W.end ∈ C := hmem_iff.mp hmem
        simp [hmem, hmem2]
      · have hmem2 : W.end ∉ C := fun h => hmem (hmem_iff.mpr h)
        simp [hmem, hmem2]

-- Sketch: decompose into paths (sources x, sinks y') and cycles; replace each path starting in
-- cluster C by its prefix up to its first edge leaving C (new endpoints are tails of boundary
-- edges of C, carrying at most κ·c e in total over all paths through e); drop cycles. Each path
-- now starts and ends in the same cluster, so every cluster is balanced.
theorem x4h_truncate {κ : ℝ} (hκ : 0 ≤ κ) (hc : ∀ e, 0 < c e) (P : Fin n → ℕ)
    {x y' : Fin n → ℝ} (hx : ∀ v, 0 ≤ x v) (hy' : ∀ v, 0 ≤ y' v)
    (hf : Routable G c (fun v => y' v - x v) κ) :
    ∃ y : Fin n → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ y' v + κ * degIn G c (CrossP G P) v) ∧
      (∀ C : Clusters P, cutDemand (fun v => x v - y v) C.1 = 0) ∧
      Routable G c (fun v => y v - x v) κ := by
  rcases hf with ⟨f, hfdiv, hfb⟩
  let w : Arc m → ℝ := arcOfSigned f
  have hw : ∀ a, 0 ≤ w a := arcOfSigned_nonneg f
  have hdiv : ∀ v, arcInflow G w v = y' v - x v := by
    intro v
    rw [arcInflow_eq_inflow]
    have hsw : signedArc w = f := funext (signedArc_arcOfSigned f)
    rw [hsw]
    exact hfdiv v
  obtain ⟨L, hLw, hLarc, hLstart, hLend⟩ :=
    exists_walk_decomp_aux G
      (Finset.univ.filter fun a => w a ≠ 0).card w hw x y' hx hy' hdiv le_rfl
  let Lcut : List (Walk G × ℝ) := L.map fun p => (cutWalk G P p.1, p.2)
  let wnew : Arc m → ℝ := decompArc Lcut
  let y : Fin n → ℝ := decompEnd Lcut
  have hLcut_w : ∀ p ∈ Lcut, 0 ≤ p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hLw q hq
  have hwnew_nonneg : ∀ a, 0 ≤ wnew a := by
    intro a
    unfold wnew decompArc
    apply list_map_sum_nonneg
    intro p hp
    have hpw := hLcut_w p hp
    have hm : (0 : ℝ) ≤ (multArc p.1.arcs a : ℝ) := by exact_mod_cast Nat.zero_le _
    exact mul_nonneg hpw hm
  have hwnew_le : ∀ a, wnew a ≤ w a := by
    intro a
    calc
      wnew a ≤ decompArc L a := by
        unfold wnew decompArc
        have heq : (Lcut.map fun p : Walk G × ℝ =>
            p.2 * (multArc p.1.arcs a : ℝ)) =
            L.map fun p : Walk G × ℝ =>
              p.2 * (multArc (cutWalk G P p.1).arcs a : ℝ) := by
          simp [Lcut, List.map_map, Function.comp_def]
        rw [heq]
        change (L.map fun p : Walk G × ℝ =>
          p.2 * (multArc (cutWalk G P p.1).arcs a : ℝ)).sum ≤
          (L.map fun p : Walk G × ℝ =>
            p.2 * (multArc p.1.arcs a : ℝ)).sum
        apply list_map_sum_le
        intro p hp
        have hwt : 0 ≤ p.2 := hLw p hp
        have hcnt : (multArc (cutWalk G P p.1).arcs a : ℝ) ≤
            (multArc p.1.arcs a : ℝ) := by
          exact_mod_cast multArc_cutList_le G P p.1.arcs a
        exact mul_le_mul_of_nonneg_left hcnt hwt
      _ ≤ w a := hLarc a
  have hstart_cut : ∀ v, decompStart Lcut v = x v := by
    intro v
    have hmap : (Lcut.map fun p : Walk G × ℝ =>
        if p.1.start = v then p.2 else 0) =
        L.map fun p : Walk G × ℝ =>
          if p.1.start = v then p.2 else 0 := by
      simp [Lcut, cutWalk, mkWalk, List.map_map, Function.comp_def]
    unfold decompStart
    change (Lcut.map fun p : Walk G × ℝ =>
      if p.1.start = v then p.2 else 0).sum = x v
    rw [hmap]
    exact hLstart v
  have hy_nonneg : ∀ v, 0 ≤ y v := by
    intro v
    unfold y decompEnd
    apply list_map_sum_nonneg
    intro p hp
    by_cases h : p.1.end = v
    · simp [h, hLcut_w p hp]
    · simp [h]
  have hbound_term : ∀ (p : Walk G × ℝ) (hp : p ∈ L), ∀ v : Fin n,
      (if (cutWalk G P p.1).end = v then p.2 else 0) ≤
        (if p.1.end = v then p.2 else 0) + p.2 * crossCount G P p.1 v := by
    intro p hp v
    have hwt : 0 ≤ p.2 := hLw p hp
    by_cases hcut : (cutWalk G P p.1).end = v
    · rw [if_pos hcut]
      by_cases hold : p.1.end = v
      · rw [if_pos hold]
        have hcc := crossCount_nonneg G P p.1 v
        have hmul : 0 ≤ p.2 * crossCount G P p.1 v := mul_nonneg hwt hcc
        linarith
      · rw [if_neg hold]
        rcases cutList_property G P p.1.valid with ⟨hl, hend⟩ | ⟨a, haMem, haSrc, haCross⟩
        · have : p.1.end = v := by
            show walkEnd G p.1.start p.1.arcs = v
            rw [← hend]
            show walkEnd G p.1.start (cutList G P p.1.arcs) = v
            exact hcut
          exact absurd this hold
        · have haSrc' : aSrc G a = v := by
            rw [← hcut]
            exact haSrc
          have hge : 1 ≤ crossCount G P p.1 v :=
            crossCount_ge_one G P p.1 v a haMem haSrc' haCross
          have hwtc : p.2 ≤ p.2 * crossCount G P p.1 v := by
            calc
              p.2 = p.2 * 1 := by ring
              _ ≤ p.2 * crossCount G P p.1 v :=
                mul_le_mul_of_nonneg_left hge hwt
          linarith
    · rw [if_neg hcut]
      have hcc := crossCount_nonneg G P p.1 v
      have hmul : 0 ≤ p.2 * crossCount G P p.1 v := mul_nonneg hwt hcc
      by_cases hold : p.1.end = v
      · rw [if_pos hold]
        linarith
      · rw [if_neg hold]
        linarith
  have hy_le : ∀ v, y v ≤ y' v + κ * degIn G c (CrossP G P) v := by
    intro v
    have hy_eq : y v = (L.map fun p : Walk G × ℝ =>
        if (cutWalk G P p.1).end = v then p.2 else 0).sum := by
      unfold y decompEnd
      have heq : (Lcut.map fun p : Walk G × ℝ =>
          if p.1.end = v then p.2 else 0) =
          L.map fun p : Walk G × ℝ =>
            if (cutWalk G P p.1).end = v then p.2 else 0 := by
        simp [Lcut, List.map_map, Function.comp_def]
      rw [heq]
    have hsum_le := list_map_sum_le L
      (fun p : Walk G × ℝ => if (cutWalk G P p.1).end = v then p.2 else 0)
      (fun p : Walk G × ℝ => (if p.1.end = v then p.2 else 0) +
        p.2 * crossCount G P p.1 v)
      (hbound_term · · v)
    have hsum_rhs : (L.map fun p : Walk G × ℝ =>
        (if p.1.end = v then p.2 else 0) + p.2 * crossCount G P p.1 v).sum =
        (L.map fun p : Walk G × ℝ => if p.1.end = v then p.2 else 0).sum +
        (L.map fun p : Walk G × ℝ => p.2 * crossCount G P p.1 v).sum := by
      exact List.sum_map_add
    have hcross_swap : (L.map fun p : Walk G × ℝ =>
        p.2 * crossCount G P p.1 v).sum =
        (∑ a : Arc m, if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
          then decompArc L a else 0) := by
      have h1 : (L.map fun p : Walk G × ℝ =>
          p.2 * crossCount G P p.1 v).sum =
          (L.map fun p : Walk G × ℝ => p.2 * (∑ a : Arc m,
            if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
              then (multArc p.1.arcs a : ℝ) else 0)).sum := by
        rfl
      rw [h1, list_sum_mul_finset_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hcond : (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
      · rw [if_pos hcond]
        unfold decompArc
        congr 1
        apply List.map_congr_left
        intro p _
        rw [if_pos hcond]
      · simp [hcond]
    have hcross_le : (∑ a : Arc m,
        if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
          then decompArc L a else 0) ≤
        (∑ a : Arc m, if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
          then w a else 0) := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs
      · exact hLarc a
      · exact le_rfl
    have hcross_w : (∑ a : Arc m,
        if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
          then w a else 0) ≤ κ * degIn G c (CrossP G P) v := by
      have hw_bound : ∀ a : Arc m, w a ≤ κ * c a.2 := by
        intro a
        rcases a with ⟨b, e⟩
        cases b
        · have hmax : w (false, e) ≤ |f e| := by
            change max (f e) 0 ≤ |f e|
            exact max_le (le_abs_self _) (abs_nonneg _)
          exact le_trans hmax (hfb e)
        · have hmax : w (true, e) ≤ |f e| := by
            change max (-(f e)) 0 ≤ |f e|
            rw [← abs_neg (f e)]
            exact max_le (le_abs_self _) (abs_nonneg _)
          exact le_trans hmax (hfb e)
      have h1 : (∑ a : Arc m,
          if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
            then w a else 0) ≤
          (∑ a : Arc m,
            if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
              then κ * c a.2 else 0) := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs
        · exact hw_bound a
        · exact le_rfl
      have h2 : (∑ a : Arc m,
          if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
            then κ * c a.2 else 0) =
          κ * (∑ a : Arc m,
            if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
              then c a.2 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> ring
      rw [h2] at h1
      rw [sum_arc_cross_src_eq_degIn G c P v] at h1
      exact h1
    calc
      y v = (L.map fun p : Walk G × ℝ =>
          if (cutWalk G P p.1).end = v then p.2 else 0).sum := hy_eq
      _ ≤ (L.map fun p : Walk G × ℝ =>
          (if p.1.end = v then p.2 else 0) +
            p.2 * crossCount G P p.1 v).sum := hsum_le
      _ = (L.map fun p : Walk G × ℝ =>
          if p.1.end = v then p.2 else 0).sum +
          (L.map fun p : Walk G × ℝ => p.2 * crossCount G P p.1 v).sum := hsum_rhs
      _ = (L.map fun p : Walk G × ℝ =>
          if p.1.end = v then p.2 else 0).sum +
          (∑ a : Arc m, if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
            then decompArc L a else 0) := by rw [hcross_swap]
      _ = y' v + (∑ a : Arc m,
          if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
            then decompArc L a else 0) := by
        have h := hLend v
        unfold decompEnd at h
        rw [h]
      _ ≤ y' v + (∑ a : Arc m,
          if (P (aSrc G a) ≠ P (aDst G a) ∧ aSrc G a = v)
            then w a else 0) := by
        exact add_le_add (le_refl (y' v)) hcross_le
      _ ≤ y' v + κ * degIn G c (CrossP G P) v := by
        exact add_le_add (le_refl (y' v)) hcross_w
  have hcut_same : ∀ p ∈ Lcut, P p.1.end = P p.1.start := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have h := cutWalk_end_cluster G P q.1
    simpa [cutWalk_start] using h
  have hbal : ∀ C : Clusters P, cutDemand (fun v => x v - y v) C.1 = 0 := by
    intro C
    rcases C with ⟨Cf, v0, hv0⟩
    let k : ℕ := P v0
    have hCiff : ∀ u, u ∈ Cf ↔ P u = k := by
      intro u
      rw [hv0]
      simp [cluster, k]
    have hd : (fun v => x v - y v) =
        fun v => decompStart Lcut v - decompEnd Lcut v := by
      funext v
      rw [hstart_cut v]
    rw [hd]
    exact cutDemand_decomp_zero G P Lcut hcut_same Cf k hCiff
  refine ⟨y, fun v => ⟨hy_nonneg v, hy_le v⟩, hbal, ?_⟩
  refine ⟨signedArc wnew, ?_, ?_⟩
  · intro v
    rw [← arcInflow_eq_inflow, arcInflow_decomp, hstart_cut]
  · intro e
    have hleF : wnew (false, e) ≤ w (false, e) := hwnew_le _
    have hleB : wnew (true, e) ≤ w (true, e) := hwnew_le _
    have hwSum : w (false, e) + w (true, e) = |f e| := by
      change max (f e) 0 + max (-(f e)) 0 = |f e|
      by_cases h : 0 ≤ f e
      · rw [max_eq_left h]
        have hneg : -(f e) ≤ 0 := by linarith
        rw [max_eq_right hneg, abs_of_nonneg h]
        ring
      · have hf : f e ≤ 0 := le_of_not_ge h
        have hneg : 0 ≤ -(f e) := by linarith
        rw [max_eq_right hf, max_eq_left hneg, abs_of_nonpos hf]
        ring
    have habs : |wnew (false, e) - wnew (true, e)| ≤
        wnew (false, e) + wnew (true, e) := by
      rcases le_total (wnew (true, e)) (wnew (false, e)) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hwnew_nonneg (false, e), hwnew_nonneg (true, e)]
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hwnew_nonneg (false, e), hwnew_nonneg (true, e)]
    calc
      |signedArc wnew e| = |wnew (false, e) - wnew (true, e)| := rfl
      _ ≤ wnew (false, e) + wnew (true, e) := habs
      _ ≤ w (false, e) + w (true, e) := add_le_add hleF hleB
      _ = |f e| := hwSum
      _ ≤ κ * c e := hfb e

end BlockFlow.Approx.X4hAux
