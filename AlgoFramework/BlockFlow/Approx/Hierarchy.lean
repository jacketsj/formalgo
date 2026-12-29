import BlockFlow.Gen.CutCoords

/-!
# I1(i): partitions with mixing and boundary routing give a congestion approximator (task X1)

Li–Rao–Wang (SODA 2025), Section 4: Theorem 4.1 and its algorithmic form Lemma 4.2. Source text
(definitions, statements and proofs) in `briefs/sources/LRW25_sec3_4.tex.txt`.

Setting: a capacitated undirected graph, given as a `Digraph` with capacities `c > 0` (orientation
is irrelevant: congestion bounds `|f e| ≤ α c e`). A partition of the vertices is a labelling
`P : Fin n → ℕ` (clusters are the fibres). Levels `P 0, …, P (L-1)`; `P 0` is the singleton
partition. `R≥i` is the common refinement of levels `i, …, L-1`; `cutFamily` is the union of all
`R≥i` (as a set of vertex sets).

This module holds the definitions. The proof is split as in LRW: `Approx/HierRefine.lean`
(Claims 4.3–4.4), `Approx/FlowFacts.lean` (Subclaims 4.9/4.11, general), `Approx/HierPush.lean`
(Subclaim 4.10), `Approx/HierBalance.lean` (Claim 4.8), `Approx/HierStep.lean` (Lemma 4.6),
`Approx/HierMain.lean` (Lemmas 4.7/4.5, Lemma 4.2, Theorem 4.1, bridge to G5).

Frozen (manager-written, PLAN D14 / §3C).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- `b` is routable with congestion `α`. -/
def Routable (b : Fin n → ℝ) (α : ℝ) : Prop :=
  ∃ f : Fin m → ℝ, (∀ v, G.inflow f v = b v) ∧ ∀ e, |f e| ≤ α * c e

/-- Weighted degree of `v` in the edge set `F`: total capacity of the edges of `F` with exactly
one endpoint `v` (self-loops never count). -/
noncomputable def degIn (F : Fin m → Prop) [DecidablePred F] (v : Fin n) : ℝ :=
  ∑ e with F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)), c e

/-- Edge `e` crosses partition `P`. -/
def CrossP (P : Fin n → ℕ) (e : Fin m) : Prop := P (G.tail e) ≠ P (G.head e)

/-- Edge `e` crosses the vertex set `C`. -/
def CrossS (C : Finset (Fin n)) (e : Fin m) : Prop := G.Crosses C e

instance (P : Fin n → ℕ) (e : Fin m) : Decidable (CrossP G P e) := by
  unfold CrossP; infer_instance

instance (C : Finset (Fin n)) (e : Fin m) : Decidable (CrossS G C e) := by
  unfold CrossS; infer_instance

/-- The cluster of `v` in partition `P`. -/
def cluster (P : Fin n → ℕ) (v : Fin n) : Finset (Fin n) := univ.filter fun u => P u = P v

/-- A family of vertex weightings mixes simultaneously with congestion `α`. -/
def MixesSimul {ι : Type} [Fintype ι] (d : ι → Fin n → ℝ) (α : ℝ) : Prop :=
  ∀ b : ι → Fin n → ℝ, (∀ i, ZeroSum (b i) ∧ ∀ v, |b i v| ≤ d i v) →
    Routable G c (fun v => ∑ i, b i v) α

/-- The weighting `deg_{∂P_i ∪ ∂C}|_C` for the cluster `C` (of the next level). -/
noncomputable def mixWeight (Pi : Fin n → ℕ) (C : Finset (Fin n)) (v : Fin n) : ℝ := by
  classical
  exact if v ∈ C then degIn G c (fun e => CrossP G Pi e ∨ CrossS G C e) v else 0

/-- Clusters of a partition, as an index type. -/
abbrev Clusters (P : Fin n → ℕ) := {C : Finset (Fin n) // ∃ v, C = cluster P v}

noncomputable instance (P : Fin n → ℕ) : Fintype (Clusters P) := by
  classical
  exact Fintype.ofFinset ((univ : Finset (Fin n)).image (cluster P)) (by
    intro C; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩)

/-- The common refinement `R≥i` of levels `i, …, L-1`: the cluster of `v`. -/
def refCluster (P : ℕ → Fin n → ℕ) (L i : ℕ) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => ∀ j, i ≤ j → j < L → P j u = P j v

/-- The union of all refinements: the cut family. -/
def cutFamily (P : ℕ → Fin n → ℕ) (L : ℕ) : Finset (Finset (Fin n)) :=
  (range L ×ˢ (univ : Finset (Fin n))).image fun iv => refCluster P L iv.1 iv.2

/-- The hypotheses of LRW Theorem 4.1 / Lemma 4.2 (levels `0, …, L-1`). -/
structure Hyp (P : ℕ → Fin n → ℕ) (L : ℕ) (α β : ℝ) : Prop where
  one_le_α : 1 ≤ α
  one_le_β : 1 ≤ β
  pos_L : 0 < L
  singletons : Function.Injective (P 0)
  /-- (2) mixing of `deg_{∂P_i ∪ ∂C}|_C` over the clusters `C` of level `i+1`. -/
  mixing : ∀ i, i + 1 < L →
    MixesSimul G c (fun C : Clusters (P (i + 1)) => mixWeight G c (P i) C.1) α
  /-- (3) each vertex sends `deg_{∂P_{i+1}}` and receives at most `½ deg_{∂P_i}`. -/
  routing : ∀ i, i + 1 < L → ∃ t : Fin n → ℝ,
    (∀ v, 0 ≤ t v ∧ t v ≤ degIn G c (CrossP G (P i)) v / 2) ∧
    Routable G c (fun v => t v - degIn G c (CrossP G (P (i + 1))) v) β

/-- Edge `e` crosses the refinement `R≥i` (it separates its endpoints at some level `j ≥ i`). -/
def CrossR (P : ℕ → Fin n → ℕ) (L i : ℕ) (e : Fin m) : Prop :=
  ∃ j ∈ Finset.Ico i L, P j (G.tail e) ≠ P j (G.head e)

instance (P : ℕ → Fin n → ℕ) (L i : ℕ) (e : Fin m) : Decidable (CrossR G P L i e) := by
  unfold CrossR; infer_instance

end BlockFlow.Approx
