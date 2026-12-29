import BlockFlow.Core.Graph
import Engine.Basic

/-!
# Maximum spanning forests and exact routing of demands

This module formalizes the graph-theoretic tool used in paper §6,
*Exact balance*.  Given an undirected weighted graph (represented as a
`BlockFlow.Digraph`, with orientation ignored) it provides:

* maximum spanning forests and their fundamental-cut property;
* exact routing of a demand whose total on every connected component is
  zero, supported only on the forest;
* the fundamental-cut identity: the value on a forest edge is the signed
  sum of the corrections across its fundamental cut, together with the
  resulting absolute-value bounds;
* an executable Kruskal + union-find forest construction and a linear-time
  forest routing procedure, with a framework work bound.

All mathematical statements are over an arbitrary ordered field `𝕜`.
-/

namespace BlockFlow
namespace Gen
namespace ForestRouting

open scoped BigOperators

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-! ## Forests, spanning forests and maximum spanning forests -/

section Mathematical

variable {n m : ℕ}

/-- Undirected adjacency using only edges in `S`.  Loops and parallel edges
are handled by the usual existential definition. -/
def adjIn (G : Digraph n m) (S : Finset (Fin m)) (u v : Fin n) : Prop :=
  ∃ e ∈ S, (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)

/-- Reachability in the undirected subgraph formed by the edge set `S`. -/
def reach (G : Digraph n m) (S : Finset (Fin m)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (adjIn G S) u v

/-- `S` is an undirected forest: every edge of `S` is a bridge.  In
particular, `S` contains no loops. -/
def IsForest (G : Digraph n m) (S : Finset (Fin m)) : Prop :=
  ∀ e ∈ S, ¬ reach G (S.erase e) (G.tail e) (G.head e)

/-- `S` spans every connected component of `G`. -/
def Spans (G : Digraph n m) (S : Finset (Fin m)) : Prop :=
  ∀ e : Fin m, reach G S (G.tail e) (G.head e)

/-- A maximum spanning forest of `G` with edge weights `w`. -/
def MaxSpanningForest (G : Digraph n m) (w : Fin m → 𝕜) (F : Finset (Fin m)) : Prop :=
  IsForest G F ∧ Spans G F ∧
    ∀ F' : Finset (Fin m), IsForest G F' → Spans G F' → ∑ e ∈ F', w e ≤ ∑ e ∈ F, w e

lemma adjIn_symm {G : Digraph n m} {S : Finset (Fin m)} {u v : Fin n}
    (h : adjIn G S u v) : adjIn G S v u := by
  rcases h with ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

lemma reach_symm {G : Digraph n m} {S : Finset (Fin m)} {u v : Fin n}
    (h : reach G S u v) : reach G S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head (adjIn_symm hadj) ih

lemma reach_mono {G : Digraph n m} {S T : Finset (Fin m)} (hST : S ⊆ T)
    {u v : Fin n} (h : reach G S u v) : reach G T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hadj with ⟨e, he, h'⟩
      exact ⟨e, hST he, h'⟩

lemma reach_trans {G : Digraph n m} {S : Finset (Fin m)} {u v z : Fin n}
    (huv : reach G S u v) (hvz : reach G S v z) : reach G S u z :=
  Relation.ReflTransGen.trans huv hvz

lemma reach_union_edge {G : Digraph n m} {T : Finset (Fin m)} {e : Fin m}
    (he : e ∉ T) {u v : Fin n} :
    reach G (insert e T) u v ↔
      reach G T u v ∨
      (reach G T u (G.tail e) ∧ reach G T (G.head e) v) ∨
      (reach G T u (G.head e) ∧ reach G T (G.tail e) v) := by
  let a := G.tail e
  let b := G.head e
  let P : Fin n → Prop := fun x =>
    reach G T u x ∨
      (reach G T u a ∧ reach G T b x) ∨
      (reach G T u b ∧ reach G T a x)
  have step : ∀ x y : Fin n, P x → adjIn G (insert e T) x y → P y := by
    intro x y hP hadj
    rcases hadj with ⟨g, hg, hgadj⟩
    by_cases hgT : g ∈ T
    · have hadjT : adjIn G T x y := ⟨g, hgT, hgadj⟩
      rcases hP with hx | ⟨hu, hx⟩ | ⟨hu, hx⟩
      · exact Or.inl (Relation.ReflTransGen.tail hx hadjT)
      · exact Or.inr (Or.inl ⟨hu, Relation.ReflTransGen.tail hx hadjT⟩)
      · exact Or.inr (Or.inr ⟨hu, Relation.ReflTransGen.tail hx hadjT⟩)
    · have hge : g = e := by
        rcases Finset.mem_insert.mp hg with h | h
        · exact h
        · exact absurd h hgT
      subst hge
      have hxy : (a = x ∧ b = y) ∨ (b = x ∧ a = y) := by
        rcases hgadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hP with hx | ⟨hu, hx⟩ | ⟨hu, hx⟩
        · exact Or.inr (Or.inl ⟨hx, Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inl ⟨hu, Relation.ReflTransGen.refl⟩)
        · exact Or.inl hu
      · rcases hP with hx | ⟨hu, hx⟩ | ⟨hu, hx⟩
        · exact Or.inr (Or.inr ⟨hx, Relation.ReflTransGen.refl⟩)
        · exact Or.inl hu
        · exact Or.inr (Or.inr ⟨hu, Relation.ReflTransGen.refl⟩)
  constructor
  · intro h
    change P v
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail hpath hadj ih => exact step _ _ ih hadj
  · rintro (hT | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact reach_mono (Finset.subset_insert e T) hT
    · have hua : reach G (insert e T) u a := reach_mono (Finset.subset_insert e T) hu
      have hab : reach G (insert e T) a b :=
        Relation.ReflTransGen.single
          ⟨e, Finset.mem_insert_self e T, Or.inl ⟨rfl, rfl⟩⟩
      have hbv : reach G (insert e T) b v := reach_mono (Finset.subset_insert e T) hv
      exact reach_trans hua (reach_trans hab hbv)
    · have hub : reach G (insert e T) u b := reach_mono (Finset.subset_insert e T) hu
      have hba : reach G (insert e T) b a :=
        Relation.ReflTransGen.single
          ⟨e, Finset.mem_insert_self e T, Or.inr ⟨rfl, rfl⟩⟩
      have hav : reach G (insert e T) a v := reach_mono (Finset.subset_insert e T) hv
      exact reach_trans hub (reach_trans hba hav)

lemma spans_erase_of_reach {G : Digraph n m} {S : Finset (Fin m)} {e : Fin m}
    (he : e ∈ S) (hreach : reach G (S.erase e) (G.tail e) (G.head e))
    (hspan : Spans G S) : Spans G (S.erase e) := by
  intro g
  have hg : reach G S (G.tail g) (G.head g) := hspan g
  have hS : S = insert e (S.erase e) := by
    rw [Finset.insert_erase he]
  rw [hS] at hg
  rw [reach_union_edge (e := e) (T := S.erase e) (Finset.notMem_erase e S)] at hg
  rcases hg with hT | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hT
  · exact reach_trans hu (reach_trans hreach hv)
  · exact reach_trans hu (reach_trans (reach_symm hreach) hv)

/-- A maximum spanning forest exists for every finite weighted graph (weights
need not be nonnegative). -/
theorem exists_maxSpanningForest (G : Digraph n m) (w : Fin m → 𝕜) :
    ∃ F : Finset (Fin m), MaxSpanningForest G w F := by
  classical
  have hspans_univ : Spans G Finset.univ := by
    intro e
    exact Relation.ReflTransGen.single
      ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
  let U : Finset (Finset (Fin m)) :=
    Finset.univ.powerset.filter (fun S => Spans G S)
  have hU : U.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hspans_univ⟩
  obtain ⟨F, hFU, hmin⟩ := Finset.exists_min_image U Finset.card hU
  have hFspan : Spans G F := (Finset.mem_filter.mp hFU).2
  have hFforest : IsForest G F := by
    intro e he hreach
    have hspan' : Spans G (F.erase e) := spans_erase_of_reach he hreach hFspan
    have hmem : F.erase e ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hspan'⟩
    have hle : F.card ≤ (F.erase e).card := hmin (F.erase e) hmem
    have hlt : (F.erase e).card < F.card := Finset.card_erase_lt_of_mem he
    omega
  let V : Finset (Finset (Fin m)) := U.filter (fun S => IsForest G S)
  have hV : V.Nonempty := by
    refine ⟨F, ?_⟩
    exact Finset.mem_filter.mpr ⟨hFU, hFforest⟩
  obtain ⟨M, hMV, hmax⟩ :=
    Finset.exists_max_image V (fun S => ∑ e ∈ S, w e) hV
  refine ⟨M, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp hMV).2
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hMV).1).2
  · intro F' hF'forest hF'spans
    have hmem : F' ∈ V := by
      refine Finset.mem_filter.mpr ⟨?_, hF'forest⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hF'spans⟩
    exact hmax F' hmem

/-! ## Fundamental cuts -/

/-- The vertex set on the tail side of the fundamental cut of the forest
edge `f`: the vertices reachable from `tail f` using `F.erase f`. -/
noncomputable def fundamentalCut (G : Digraph n m) (F : Finset (Fin m)) (f : Fin m) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => reach G (F.erase f) (G.tail f) v

theorem fundamentalCut_tail_mem (G : Digraph n m) (F : Finset (Fin m)) (f : Fin m) :
    G.tail f ∈ fundamentalCut G F f := by
  classical
  simp only [fundamentalCut, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

-- Sketch: Membership means reach (F.erase f) (tail f) (head f), contradicting IsForest at f.
theorem fundamentalCut_head_not_mem
    (G : Digraph n m) (F : Finset (Fin m)) (f : Fin m)
    (hforest : IsForest G F) (hf : f ∈ F) :
    G.head f ∉ fundamentalCut G F f := by
  classical
  intro h
  simp only [fundamentalCut, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact hforest f hf h

lemma mem_fundamentalCut {G : Digraph n m} {F : Finset (Fin m)} {f : Fin m}
    {v : Fin n} :
    v ∈ fundamentalCut G F f ↔ reach G (F.erase f) (G.tail f) v := by
  classical
  simp [fundamentalCut]

lemma fundamentalCut_closed {G : Digraph n m} {F : Finset (Fin m)} {f : Fin m}
    {u v : Fin n} (hu : u ∈ fundamentalCut G F f)
    (hadj : adjIn G (F.erase f) u v) : v ∈ fundamentalCut G F f := by
  rw [mem_fundamentalCut] at hu ⊢
  exact reach_trans hu (Relation.ReflTransGen.single hadj)

lemma fundamentalCut_not_crosses
    (G : Digraph n m) {F : Finset (Fin m)} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F) {g : Fin m}
    (hg : g ∈ F) (hgf : g ≠ f) :
    ¬ G.Crosses (fundamentalCut G F f) g := by
  classical
  intro hcross
  have hg' : g ∈ F.erase f := Finset.mem_erase.mpr ⟨hgf, hg⟩
  rcases hcross with ⟨ht, hv⟩ | ⟨ht, hv⟩
  · have hadj : adjIn G (F.erase f) (G.tail g) (G.head g) :=
      ⟨g, hg', Or.inl ⟨rfl, rfl⟩⟩
    exact hv (fundamentalCut_closed ht hadj)
  · have hadj : adjIn G (F.erase f) (G.head g) (G.tail g) :=
      ⟨g, hg', Or.inr ⟨rfl, rfl⟩⟩
    exact ht (fundamentalCut_closed hv hadj)

lemma not_reach_erase_of_crosses {G : Digraph n m} {F : Finset (Fin m)} {f : Fin m}
    {e : Fin m} (hcross : G.Crosses (fundamentalCut G F f) e) :
    ¬ reach G (F.erase f) (G.tail e) (G.head e) := by
  intro h
  rcases hcross with ⟨ht, hv⟩ | ⟨ht, hv⟩
  · have h1 : reach G (F.erase f) (G.tail f) (G.head e) :=
      reach_trans (mem_fundamentalCut.mp ht) h
    exact hv (mem_fundamentalCut.mpr h1)
  · have h1 : reach G (F.erase f) (G.tail f) (G.tail e) :=
      reach_trans (mem_fundamentalCut.mp hv) (reach_symm h)
    exact ht (mem_fundamentalCut.mpr h1)

lemma reach_cut_component {G : Digraph n m} {F : Finset (Fin m)} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F) {u v : Fin n}
    (hu : u ∈ fundamentalCut G F f) (huv : reach G F u v)
    (hv : v ∉ fundamentalCut G F f) :
    reach G (F.erase f) (G.head f) v := by
  have hu' : reach G (F.erase f) (G.tail f) u := mem_fundamentalCut.mp hu
  have htv : reach G F (G.tail f) v :=
    reach_trans (reach_mono (Finset.erase_subset f F) hu') huv
  have hF : F = insert f (F.erase f) := (Finset.insert_erase hf).symm
  rw [hF, reach_union_edge (Finset.notMem_erase f F)] at htv
  rcases htv with h1 | ⟨_, h2⟩ | ⟨hcontra, _⟩
  · exact absurd (mem_fundamentalCut.mpr h1) hv
  · exact h2
  · exact absurd hcontra (hforest f hf)

lemma cut_tail_head_connected {G : Digraph n m} {F : Finset (Fin m)} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F) (hspans : Spans G F) {e : Fin m}
    (hcross : G.Crosses (fundamentalCut G F f) e) :
    reach G (insert e (F.erase f)) (G.tail f) (G.head f) := by
  let T := F.erase f
  let S := fundamentalCut G F f
  have hTsub : T ⊆ insert e T := Finset.subset_insert e T
  have hedge : adjIn G (insert e T) (G.tail e) (G.head e) :=
    ⟨e, Finset.mem_insert_self e T, Or.inl ⟨rfl, rfl⟩⟩
  have hedge' : adjIn G (insert e T) (G.head e) (G.tail e) := adjIn_symm hedge
  rcases hcross with ⟨ht, hv⟩ | ⟨ht, hv⟩
  · have h1 : reach G T (G.tail f) (G.tail e) := mem_fundamentalCut.mp ht
    have h2 : reach G T (G.head f) (G.head e) :=
      reach_cut_component hforest hf ht (hspans e) hv
    exact reach_trans (reach_mono hTsub h1)
      (reach_trans (Relation.ReflTransGen.single hedge)
        (reach_mono hTsub (reach_symm h2)))
  · have h1 : reach G T (G.tail f) (G.head e) := mem_fundamentalCut.mp hv
    have h2 : reach G T (G.head f) (G.tail e) :=
      reach_cut_component hforest hf hv (reach_symm (hspans e)) ht
    exact reach_trans (reach_mono hTsub h1)
      (reach_trans (Relation.ReflTransGen.single hedge')
        (reach_mono hTsub (reach_symm h2)))

lemma spans_insert_erase {G : Digraph n m} {F : Finset (Fin m)} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F) (hspans : Spans G F) {e : Fin m}
    (hcross : G.Crosses (fundamentalCut G F f) e) :
    Spans G (insert e (F.erase f)) := by
  have hfh : reach G (insert e (F.erase f)) (G.tail f) (G.head f) :=
    cut_tail_head_connected hforest hf hspans hcross
  intro g
  have hg := hspans g
  have hF : F = insert f (F.erase f) := (Finset.insert_erase hf).symm
  rw [hF, reach_union_edge (Finset.notMem_erase f F)] at hg
  have hsub : F.erase f ⊆ insert e (F.erase f) := Finset.subset_insert e (F.erase f)
  rcases hg with h1 | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact reach_mono hsub h1
  · exact reach_trans (reach_mono hsub hu)
      (reach_trans hfh (reach_mono hsub hv))
  · exact reach_trans (reach_mono hsub hu)
      (reach_trans (reach_symm hfh) (reach_mono hsub hv))

lemma forest_insert_erase {G : Digraph n m} {F : Finset (Fin m)} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F) {e : Fin m}
    (hcross : G.Crosses (fundamentalCut G F f) e) :
    IsForest G (insert e (F.erase f)) := by
  have he_notFerase : e ∉ F.erase f := by
    intro he
    rcases Finset.mem_erase.mp he with ⟨hef, heF⟩
    exact fundamentalCut_not_crosses G hforest hf heF hef hcross
  intro g hg
  rcases Finset.mem_insert.mp hg with hge | hgT
  · rw [hge]
    have heq : (insert e (F.erase f)).erase e = F.erase f :=
      Finset.erase_insert he_notFerase
    rw [heq]
    exact not_reach_erase_of_crosses hcross
  · have hge_ne : g ≠ e := by
      intro h
      exact he_notFerase (by simpa [h] using hgT)
    have hgF : g ∈ F := (Finset.mem_erase.mp hgT).2
    let T0 := (F.erase f).erase g
    have hT0F : T0 ⊆ F := by
      intro x hx
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hT0T : T0 ⊆ F.erase f := Finset.erase_subset g (F.erase f)
    have hT0g : T0 ⊆ F.erase g := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxg, hxT⟩
      rcases Finset.mem_erase.mp hxT with ⟨hxf, hxF⟩
      exact Finset.mem_erase.mpr ⟨hxg, hxF⟩
    have he_not : e ∉ T0 := by
      intro h
      exact he_notFerase (hT0T h)
    have heq : (insert e (F.erase f)).erase g = insert e T0 :=
      Finset.erase_insert_of_ne (Ne.symm hge_ne)
    intro hreach
    rw [heq, reach_union_edge (T := T0) he_not] at hreach
    rcases hreach with h1 | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hforest g hgF (reach_mono hT0g h1)
    · have htail : reach G (F.erase f) (G.tail g) (G.tail e) := reach_mono hT0T hu
      have hhead : reach G (F.erase f) (G.head e) (G.head g) := reach_mono hT0T hv
      have hgpath : reach G (F.erase f) (G.tail g) (G.head g) :=
        Relation.ReflTransGen.single ⟨g, hgT, Or.inl ⟨rfl, rfl⟩⟩
      have hepath : reach G (F.erase f) (G.tail e) (G.head e) :=
        reach_trans (reach_symm htail) (reach_trans hgpath (reach_symm hhead))
      exact not_reach_erase_of_crosses hcross hepath
    · have htail : reach G (F.erase f) (G.tail g) (G.head e) := reach_mono hT0T hu
      have hhead : reach G (F.erase f) (G.tail e) (G.head g) := reach_mono hT0T hv
      have hgpath : reach G (F.erase f) (G.tail g) (G.head g) :=
        Relation.ReflTransGen.single ⟨g, hgT, Or.inl ⟨rfl, rfl⟩⟩
      have hepath : reach G (F.erase f) (G.tail e) (G.head e) :=
        reach_trans hhead (reach_trans (reach_symm hgpath) htail)
      exact not_reach_erase_of_crosses hcross hepath

/-- The maximum-spanning-forest cut property: every edge crossing the
fundamental cut of a forest edge has weight at most the weight of that forest
edge. -/
theorem MaxSpanningForest.cut_weight_le
    (G : Digraph n m) {w : Fin m → 𝕜} {F : Finset (Fin m)}
    (hmax : MaxSpanningForest G w F) {f : Fin m} (hf : f ∈ F) :
    ∀ e : Fin m, G.Crosses (fundamentalCut G F f) e → w e ≤ w f := by
  intro e hcross
  by_cases hef : e = f
  · subst hef
    exact le_rfl
  · have hforest : IsForest G F := hmax.1
    have hspans : Spans G F := hmax.2.1
    have heF : e ∉ F := by
      intro heF
      exact fundamentalCut_not_crosses G hforest hf heF hef hcross
    let F' := insert e (F.erase f)
    have hF'forest : IsForest G F' := forest_insert_erase hforest hf hcross
    have hF'spans : Spans G F' := spans_insert_erase hforest hf hspans hcross
    have hle : ∑ x ∈ F', w x ≤ ∑ x ∈ F, w x :=
      hmax.2.2 F' hF'forest hF'spans
    have he_not_erase : e ∉ F.erase f := by
      intro h
      exact heF (Finset.mem_of_mem_erase h)
    have hsumF' : ∑ x ∈ F', w x = ∑ x ∈ F.erase f, w x + w e := by
      dsimp [F']
      rw [Finset.sum_insert he_not_erase]
      ring
    have hsumF : ∑ x ∈ F, w x = ∑ x ∈ F.erase f, w x + w f := by
      conv_lhs => rw [← Finset.insert_erase hf]
      rw [Finset.sum_insert (Finset.notMem_erase f F)]
      ring
    rw [hsumF', hsumF] at hle
    linarith

/-! ## Demands and routing on a forest -/

/-- Signed net flow entering `S`.  This is the cut form of
`∑ v ∈ S, (G.inflow h v)`. -/
def cutFlow (G : Digraph n m) (S : Finset (Fin n)) (h : Fin m → 𝕜) : 𝕜 :=
  ∑ e : Fin m,
    if G.tail e ∈ S ∧ G.head e ∉ S then -h e
    else if G.tail e ∉ S ∧ G.head e ∈ S then h e
    else 0

lemma sum_ite_single {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (S : Finset α) (x : α) (c : R) :
    ∑ u ∈ S, (if x = u then c else 0) = if x ∈ S then c else 0 := by
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro b _ hb
      have h : ¬ x = b := fun h => hb h.symm
      simp [h]
    · intro hnot
      exact absurd hx hnot
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro u hu
    have hxu : ¬ x = u := fun h => hx (h ▸ hu)
    simp [hxu]

/-- The sum of `G.inflow h` over a vertex set equals `cutFlow`. -/
theorem sum_inflow_eq_cutFlow (G : Digraph n m) (S : Finset (Fin n))
    (h : Fin m → 𝕜) :
    ∑ v ∈ S, G.inflow h v = cutFlow G S h := by
  unfold cutFlow Digraph.inflow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  have hhead : ∑ v ∈ S, (if G.head e = v then h e else 0) =
      if G.head e ∈ S then h e else 0 := sum_ite_single S (G.head e) (h e)
  have htail : ∑ v ∈ S, (if G.tail e = v then h e else 0) =
      if G.tail e ∈ S then h e else 0 := sum_ite_single S (G.tail e) (h e)
  rw [hhead, htail]
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
    simp [ht, hh]

/-- `x` routes `d` on the forest `F`: it is supported on `F` and its net
inflow is the demand `d`. -/
def Routes (G : Digraph n m) (F : Finset (Fin m)) (d : Fin n → 𝕜)
    (x : Fin m → 𝕜) : Prop :=
  (∀ e, e ∉ F → x e = 0) ∧ G.inflow x = d

/-- `S` is the connected component of `v` in the undirected graph `G`. -/
def IsComponent (G : Digraph n m) (v : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ u : Fin n, u ∈ S ↔ reach G Finset.univ v u

/-- A demand has zero total on every connected component of `G`. -/
def ZeroSumPerComponent (G : Digraph n m) (d : Fin n → 𝕜) : Prop :=
  ∀ v : Fin n, ∀ S : Finset (Fin n), IsComponent G v S → ∑ u ∈ S, d u = 0

lemma reach_empty_iff (G : Digraph n m) {u v : Fin n} :
    reach G (∅ : Finset (Fin m)) u v ↔ u = v := by
  constructor
  · intro h
    refine Relation.ReflTransGen.trans_induction_on h ?_ ?_ ?_
    · intro a; exact rfl
    · intro a b hadj
      rcases hadj with ⟨e, he, _⟩
      exact absurd he (Finset.notMem_empty e)
    · intro a b c _ _ ih1 ih2
      exact ih1.trans ih2
  · rintro rfl
    exact Relation.ReflTransGen.refl

lemma reach_univ_imp_reach_of_spans (G : Digraph n m) {F : Finset (Fin m)}
    (hspans : Spans G F) {u v : Fin n}
    (h : reach G Finset.univ u v) : reach G F u v := by
  refine Relation.ReflTransGen.trans_induction_on h ?_ ?_ ?_
  · intro a; exact Relation.ReflTransGen.refl
  · intro a b hadj
    rcases hadj with ⟨g, _, hgadj⟩
    rcases hgadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [h1, h2] using hspans g
    · simpa [h1, h2] using reach_symm (hspans g)
  · intro a b c _ _ ih1 ih2
    exact reach_trans ih1 ih2

lemma reach_univ_iff_reach_of_spans (G : Digraph n m) {F : Finset (Fin m)}
    (hspans : Spans G F) {u v : Fin n} :
    reach G F u v ↔ reach G Finset.univ u v :=
  ⟨reach_mono (Finset.subset_univ F), reach_univ_imp_reach_of_spans G hspans⟩

lemma inflow_edgeFlow (G : Digraph n m) (f : Fin m) (c : 𝕜) (v : Fin n) :
    G.inflow (fun e => if e = f then c else 0) v =
      (if G.head f = v then c else 0) - (if G.tail f = v then c else 0) := by
  unfold Digraph.inflow
  rw [Finset.sum_eq_single f]
  · simp
  · intro e _ he
    simp [he]
  · intro hnot
    exact absurd (Finset.mem_univ f) hnot

lemma reach_insert_f_iff (G : Digraph n m) {F : Finset (Fin m)} {f : Fin m}
    (hforest : IsForest G (insert f F)) (hf : f ∉ F) {u : Fin n} :
    reach G (insert f F) (G.tail f) u ↔
      reach G F (G.tail f) u ∨ reach G F (G.head f) u := by
  have hhead_not : ¬ reach G F (G.tail f) (G.head f) := by
    intro h
    exact hforest f (Finset.mem_insert_self f F) (by rwa [Finset.erase_insert hf])
  rw [reach_union_edge (T := F) hf]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨hcontra, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hcontra hhead_not
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, h⟩)

private theorem exists_routes_on_forest
    (G : Digraph n m) : ∀ (F : Finset (Fin m)) (d : Fin n → 𝕜),
    IsForest G F →
    (∀ (v : Fin n) (S : Finset (Fin n)), (∀ u, u ∈ S ↔ reach G F v u) → ∑ u ∈ S, d u = 0) →
    ∃ x : Fin m → 𝕜, (∀ e, e ∉ F → x e = 0) ∧ G.inflow x = d := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
      intro d hforest hd
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro e he; simp
      · funext v
        have hcomp : ∀ u : Fin n,
            u ∈ ({v} : Finset (Fin n)) ↔ reach G (∅ : Finset (Fin m)) v u := by
          intro u
          constructor
          · intro hu
            rw [Finset.mem_singleton.mp hu]
            exact Relation.ReflTransGen.refl
          · intro h
            rw [Finset.mem_singleton]
            exact ((reach_empty_iff G).mp h).symm
        have hzero : d v = 0 := by
          have hsum := hd v {v} hcomp
          simpa using hsum
        simp [Digraph.inflow, hzero]
  | insert f F hf ih =>
      intro d hforest hd
      have hFforest : IsForest G F := by
        intro e he hreach
        have hsub : F.erase e ⊆ (insert f F).erase e := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxe, hxF⟩
          exact Finset.mem_erase.mpr ⟨hxe, Finset.mem_insert_of_mem hxF⟩
        exact hforest e (Finset.mem_insert_of_mem he) (reach_mono hsub hreach)
      let A : Finset (Fin n) :=
        Finset.univ.filter (fun u => reach G F (G.tail f) u)
      let B : Finset (Fin n) :=
        Finset.univ.filter (fun u => reach G F (G.head f) u)
      have haA : G.tail f ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hbB : G.head f ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hnotAB : ¬ reach G F (G.tail f) (G.head f) := by
        intro h
        exact hforest f (Finset.mem_insert_self f F) (by rwa [Finset.erase_insert hf])
      have hbA : G.head f ∉ A := by
        intro hb
        exact hnotAB (Finset.mem_filter.mp hb).2
      have haB : G.tail f ∉ B := by
        intro ha
        exact hnotAB (reach_symm (Finset.mem_filter.mp ha).2)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro u huA huB
        have hau := (Finset.mem_filter.mp huA).2
        have hbu := (Finset.mem_filter.mp huB).2
        exact hnotAB (reach_trans hau (reach_symm hbu))
      let c : 𝕜 := -∑ u ∈ A, d u
      let eFlow : Fin n → 𝕜 := fun v =>
        (if G.head f = v then c else 0) - (if G.tail f = v then c else 0)
      let d' : Fin n → 𝕜 := fun v => d v - eFlow v
      have sum_eFlow (S : Finset (Fin n)) :
          ∑ u ∈ S, eFlow u =
            (if G.head f ∈ S then c else 0) - (if G.tail f ∈ S then c else 0) := by
        dsimp [eFlow]
        rw [Finset.sum_sub_distrib, sum_ite_single S (G.head f) c,
          sum_ite_single S (G.tail f) c]
      have hd' : ∀ (v : Fin n) (S : Finset (Fin n)),
          (∀ u, u ∈ S ↔ reach G F v u) → ∑ u ∈ S, d' u = 0 := by
        intro v S hS
        have hsumdiff : ∑ u ∈ S, d' u = ∑ u ∈ S, d u - ∑ u ∈ S, eFlow u := by
          dsimp [d']
          rw [Finset.sum_sub_distrib]
        by_cases hvA : reach G F (G.tail f) v
        · have hSA : S = A := by
            ext u
            constructor
            · intro hu
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ u, reach_trans hvA ((hS u).mp hu)⟩
            · intro hu
              apply (hS u).mpr
              exact reach_trans (reach_symm hvA) (Finset.mem_filter.mp hu).2
          rw [hsumdiff, hSA, sum_eFlow A]
          simp [hbA, haA]
          dsimp [c]
          ring
        · by_cases hvB : reach G F (G.head f) v
          · have hSB : S = B := by
              ext u
              constructor
              · intro hu
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ u, reach_trans hvB ((hS u).mp hu)⟩
              · intro hu
                apply (hS u).mpr
                exact reach_trans (reach_symm hvB) (Finset.mem_filter.mp hu).2
            have hC : ∀ u, u ∈ A ∪ B ↔ reach G (insert f F) (G.tail f) u := by
              intro u
              dsimp [A, B]
              rw [reach_insert_f_iff G hforest hf]
              simp [Finset.mem_filter]
            have hsumC : ∑ u ∈ A ∪ B, d u = 0 := hd (G.tail f) (A ∪ B) hC
            have hsumB : ∑ u ∈ B, d u = c := by
              rw [Finset.sum_union hdisj] at hsumC
              dsimp [c]
              linarith
            rw [hsumdiff, hSB, sum_eFlow B, hsumB]
            simp [haB, hbB]
          · have hSinsert : ∀ u, u ∈ S ↔ reach G (insert f F) v u := by
              intro u
              constructor
              · intro hu
                exact reach_mono (Finset.subset_insert f F) ((hS u).mp hu)
              · intro huv
                rw [reach_union_edge (T := F) hf] at huv
                rcases huv with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩
                · exact (hS u).mpr h1
                · exact absurd (reach_symm h2a) hvA
                · exact absurd (reach_symm h3a) hvB
            have hsum0 : ∑ u ∈ S, d u = 0 := hd v S hSinsert
            have haS : G.tail f ∉ S := by
              intro ha
              exact hvA (reach_symm ((hS (G.tail f)).mp ha))
            have hbS : G.head f ∉ S := by
              intro hb
              exact hvB (reach_symm ((hS (G.head f)).mp hb))
            rw [hsumdiff, hsum0, sum_eFlow S]
            simp [haS, hbS]
      obtain ⟨x', hx'supp, hx'inflow⟩ := ih d' hFforest hd'
      let y : Fin m → 𝕜 := fun e => if e = f then c else 0
      refine ⟨x' + y, ?_, ?_⟩
      · intro e he
        rw [Pi.add_apply]
        have heF : e ∉ F := by
          intro h
          exact he (Finset.mem_insert_of_mem h)
        have hef : e ≠ f := by
          intro h
          exact he (by rw [h]; exact Finset.mem_insert_self f F)
        have hx0 : x' e = 0 := hx'supp e heF
        simp [y, hef, hx0]
      · funext v
        rw [G.inflow_add x' y v, hx'inflow]
        have hy : G.inflow y v = eFlow v := by
          dsimp [y, eFlow]
          exact inflow_edgeFlow G f c v
        have hd'v : d' v = d v - eFlow v := rfl
        rw [hy, hd'v]
        ring

lemma route_eq_cut_helper
    (G : Digraph n m) {F : Finset (Fin m)} {d : Fin n → 𝕜}
    {x h : Fin m → 𝕜} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F)
    (hx : Routes G F d x) (hh : G.inflow h = d) :
    x f = -cutFlow G (fundamentalCut G F f) h := by
  classical
  let S := fundamentalCut G F f
  have ht : G.tail f ∈ S := fundamentalCut_tail_mem G F f
  have hv : G.head f ∉ S := fundamentalCut_head_not_mem G F f hforest hf
  have hcutx : cutFlow G S x = -x f := by
    unfold cutFlow
    rw [Finset.sum_eq_single f]
    · simp [S, ht, hv]
    · intro e _ hef
      by_cases heF : e ∈ F
      · have hnc := fundamentalCut_not_crosses G hforest hf heF hef
        have hnot := not_or.mp hnc
        simp [S, hnot.1, hnot.2]
      · have hx0 : x e = 0 := hx.1 e heF
        simp [hx0]
    · intro hnot
      exact absurd (Finset.mem_univ f) hnot
  have hsumeq : cutFlow G S x = cutFlow G S h := by
    rw [← sum_inflow_eq_cutFlow G S x, ← sum_inflow_eq_cutFlow G S h]
    apply Finset.sum_congr rfl
    intro v _
    rw [hx.2, hh]
  rw [hcutx] at hsumeq
  linarith

/-- A zero-sum-per-component demand is exactly the net inflow of some flow. -/
-- Sketch: (←) Σ over a component of inflow h = cutFlow = 0 since no edge crosses a component (sum_inflow_eq_cutFlow; an edge with one endpoint in the component has the other in it by reach). (→) Take a spanning forest F (exists_maxSpanningForest with w = 0) and use exists_unique_routes.
theorem zeroSumPerComponent_iff_exists_inflow (G : Digraph n m) (d : Fin n → 𝕜) :
    ZeroSumPerComponent G d ↔ ∃ h : Fin m → 𝕜, G.inflow h = d := by
  constructor
  · intro hd
    classical
    obtain ⟨F, hmax⟩ := exists_maxSpanningForest G (fun _ : Fin m => (0 : 𝕜))
    have hforest : IsForest G F := hmax.1
    have hspans : Spans G F := hmax.2.1
    have hdF : ∀ (v : Fin n) (S : Finset (Fin n)),
        (∀ u, u ∈ S ↔ reach G F v u) → ∑ u ∈ S, d u = 0 := by
      intro v S hS
      apply hd v S
      intro u
      rw [hS u]
      exact reach_univ_iff_reach_of_spans G hspans
    obtain ⟨x, _, hxinflow⟩ := exists_routes_on_forest G F d hforest hdF
    exact ⟨x, hxinflow⟩
  · rintro ⟨h, hh⟩ v S hS
    have hsum : ∑ u ∈ S, d u = ∑ u ∈ S, G.inflow h u := by rw [hh]
    rw [hsum, sum_inflow_eq_cutFlow]
    unfold cutFlow
    apply Finset.sum_eq_zero
    intro e _
    have hnocross : ¬ G.Crosses S e := by
      intro hcross
      rcases hcross with ⟨ht, hv⟩ | ⟨ht, hv⟩
      · have htS : reach G Finset.univ v (G.tail e) := (hS (G.tail e)).mp ht
        have hadj : adjIn G Finset.univ (G.tail e) (G.head e) :=
          ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
        have hhead : reach G Finset.univ v (G.head e) :=
          reach_trans htS (Relation.ReflTransGen.single hadj)
        exact hv ((hS (G.head e)).mpr hhead)
      · have htS : reach G Finset.univ v (G.head e) := (hS (G.head e)).mp hv
        have hadj : adjIn G Finset.univ (G.tail e) (G.head e) :=
          ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
        have htail : reach G Finset.univ v (G.tail e) :=
          reach_trans htS (Relation.ReflTransGen.single (adjIn_symm hadj))
        exact ht ((hS (G.tail e)).mpr htail)
    have hnot := not_or.mp hnocross
    simp [hnot.1, hnot.2]

/-- On a spanning forest, every zero-sum-per-component demand has a unique
routing supported on the forest. -/
theorem exists_unique_routes
    (G : Digraph n m) {F : Finset (Fin m)} {d : Fin n → 𝕜}
    (hforest : IsForest G F) (hspans : Spans G F)
    (hd : ZeroSumPerComponent G d) :
    ∃! x : Fin m → 𝕜, Routes G F d x := by
  have hdF : ∀ (v : Fin n) (S : Finset (Fin n)),
      (∀ u, u ∈ S ↔ reach G F v u) → ∑ u ∈ S, d u = 0 := by
    intro v S hS
    apply hd v S
    intro u
    rw [hS u]
    exact reach_univ_iff_reach_of_spans G hspans
  obtain ⟨x, hxsupp, hxinflow⟩ := exists_routes_on_forest G F d hforest hdF
  have hx : Routes G F d x := ⟨hxsupp, hxinflow⟩
  refine ⟨x, hx, ?_⟩
  intro y hy
  funext f
  by_cases hf : f ∈ F
  · rw [route_eq_cut_helper G hforest hf hy hx.2,
      route_eq_cut_helper G hforest hf hx hx.2]
  · rw [hy.1 f hf, hxsupp f hf]

/-- The canonical routed flow on a forest (chosen when it exists). -/
noncomputable def routeOnForest (G : Digraph n m) (F : Finset (Fin m))
    (d : Fin n → 𝕜) : Fin m → 𝕜 := by
  classical
  exact if h : ∃ x : Fin m → 𝕜, Routes G F d x then Classical.choose h else 0

-- Sketch: `Classical.choose_spec` of exists_unique_routes (unfold routeOnForest).
theorem routeOnForest_routes
    (G : Digraph n m) {F : Finset (Fin m)} {d : Fin n → 𝕜}
    (hforest : IsForest G F) (hspans : Spans G F)
    (hd : ZeroSumPerComponent G d) :
    Routes G F d (routeOnForest G F d) := by
  classical
  have hex := (exists_unique_routes G hforest hspans hd).exists
  simp only [routeOnForest, dif_pos hex]
  exact Classical.choose_spec hex

-- Sketch: Uniqueness part of exists_unique_routes.
theorem routeOnForest_unique
    (G : Digraph n m) {F : Finset (Fin m)} {d : Fin n → 𝕜} {x : Fin m → 𝕜}
    (hforest : IsForest G F) (hspans : Spans G F)
    (hd : ZeroSumPerComponent G d) (hx : Routes G F d x) :
    x = routeOnForest G F d := by
  have huniq := exists_unique_routes G hforest hspans hd
  have hspec := routeOnForest_routes G hforest hspans hd
  exact huniq.unique hx hspec

/-! ## Fundamental-cut corrections -/

/-- On a forest edge `f`, any routing supported on `F` equals minus the
signed correction across the fundamental cut of `f`. -/
-- Sketch: S := fundamentalCut. Σ_{v∈S} inflow x v = Σ_{v∈S} d v = Σ_{v∈S} inflow h v. Left side = cutFlow S x (sum_inflow_eq_cutFlow) = −x f, because x vanishes off F and the only F-edge crossing S is f (tail f ∈ S, head f ∉ S; any other g ∈ F with an endpoint in S has both endpoints in S, since S is a reach-class of F.erase f). Right side = cutFlow S h.
theorem route_eq_fundamentalCut
    (G : Digraph n m) {F : Finset (Fin m)} {d : Fin n → 𝕜}
    {x h : Fin m → 𝕜} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F)
    (hx : Routes G F d x) (hh : G.inflow h = d) :
    x f = -cutFlow G (fundamentalCut G F f) h :=
  route_eq_cut_helper G hforest hf hx hh

lemma abs_cutFlow_le (G : Digraph n m) (S : Finset (Fin n)) (h : Fin m → 𝕜) :
    |cutFlow G S h| ≤ ∑ e with G.Crosses S e, |h e| := by
  unfold cutFlow
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro e _
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
    simp [Digraph.Crosses, ht, hh]

/-- Absolute-value form of the fundamental-cut identity: the change on a
forest edge is bounded by the sum of the absolute corrections of all edges
crossing its fundamental cut. -/
theorem abs_route_le_fundamentalCut
    (G : Digraph n m) {F : Finset (Fin m)} {d : Fin n → 𝕜}
    {x h : Fin m → 𝕜} {f : Fin m}
    (hforest : IsForest G F) (hf : f ∈ F)
    (hx : Routes G F d x) (hh : G.inflow h = d) :
    |x f| ≤
      ∑ e with G.Crosses (fundamentalCut G F f) e, |h e| := by
  rw [route_eq_fundamentalCut G hforest hf hx hh]
  simp only [abs_neg]
  exact abs_cutFlow_le G (fundamentalCut G F f) h

/-- Weighted bound: if the correction on every edge is at most `ρ w e`,
then the change on a forest edge is at most `ρ` times the total crossing
weight of its fundamental cut. -/
-- Sketch: abs_route_le_fundamentalCut and hbound termwise (`Finset.sum_le_sum`, `Finset.mul_sum`).
theorem abs_route_le_weightedCut
    (G : Digraph n m) {w : Fin m → 𝕜} {F : Finset (Fin m)}
    {d : Fin n → 𝕜} {x h : Fin m → 𝕜} {f : Fin m} {ρ : 𝕜}
    (hmax : MaxSpanningForest G w F) (hf : f ∈ F)
    (hρ : 0 ≤ ρ) (hbound : ∀ e : Fin m, |h e| ≤ ρ * w e)
    (hx : Routes G F d x) (hh : G.inflow h = d) :
    |x f| ≤ ρ * ∑ e with G.Crosses (fundamentalCut G F f) e, w e := by
  have h1 : |x f| ≤ ∑ e with G.Crosses (fundamentalCut G F f) e, |h e| :=
    abs_route_le_fundamentalCut G hmax.1 hf hx hh
  refine h1.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  exact hbound e

/-- Paper §6 consequence: every crossing edge has weight at most the forest
edge, so the correction on a forest edge is at most `m ρ w f`. -/
theorem abs_route_le_card
    (G : Digraph n m) {w : Fin m → 𝕜} {F : Finset (Fin m)}
    {d : Fin n → 𝕜} {x h : Fin m → 𝕜} {f : Fin m} {ρ : 𝕜}
    (hmax : MaxSpanningForest G w F) (hf : f ∈ F)
    (hρ : 0 ≤ ρ) (hwf : 0 ≤ w f)
    (hbound : ∀ e : Fin m, |h e| ≤ ρ * w e)
    (hx : Routes G F d x) (hh : G.inflow h = d) :
    |x f| ≤ (m : 𝕜) * ρ * w f := by
  let S := fundamentalCut G F f
  have h1 : |x f| ≤ ρ * ∑ e with G.Crosses S e, w e :=
    abs_route_le_weightedCut G hmax hf hρ hbound hx hh
  have hwle : ∀ e : Fin m, G.Crosses S e → w e ≤ w f :=
    MaxSpanningForest.cut_weight_le G hmax hf
  let T := Finset.univ.filter (fun e : Fin m => G.Crosses S e)
  have hsumT : ∑ e ∈ T, w e ≤ T.card • w f :=
    Finset.sum_le_card_nsmul T w (w f) (fun e he => hwle e (Finset.mem_filter.mp he).2)
  have hcard : T.card ≤ m := by
    have h := Finset.card_filter_le Finset.univ (fun e : Fin m => G.Crosses S e)
    simpa [T] using h
  have hcardk : (T.card : 𝕜) ≤ (m : 𝕜) := by exact_mod_cast hcard
  have hTmul : (T.card : 𝕜) * w f ≤ (m : 𝕜) * w f :=
    mul_le_mul_of_nonneg_right hcardk hwf
  have hsumle : ∑ e with G.Crosses S e, w e ≤ (m : 𝕜) * w f := by
    have hsumT' : ∑ e ∈ T, w e ≤ (T.card : 𝕜) * w f := by
      simpa [nsmul_eq_mul] using hsumT
    exact hsumT'.trans hTmul
  have h2 : ρ * ∑ e with G.Crosses S e, w e ≤ ρ * ((m : 𝕜) * w f) :=
    mul_le_mul_of_nonneg_left hsumle hρ
  have h3 : ρ * ((m : 𝕜) * w f) = (m : 𝕜) * ρ * w f := by ring
  exact h1.trans (h2.trans h3.le)

end Mathematical

end ForestRouting
end Gen
end BlockFlow
