import Mathlib

set_option linter.all false

/-!
# Directed Cuts, Mixed Capacities, and Shadow Graphs

Pure-mathematics foundation for the unified directed cut setting of Spalding-Jamieson,
*Almost-Linear Time Convex Flows and Directed Spectral Cuts* (§1.2, §2, §7).

A directed multigraph `G` on `Fin n` with `m` arcs carries a positive probability measure
`π : Fin n → ℝ` (contained weights) and vertex/arc capacities `c : V ∪ E → (0, ∞]`
satisfying `min {c(uv), c(v)} < ∞` for every arc `uv`. Specializing to `c_V = π, c_E = ∞`
recovers directed vertex expansion, and specializing to `π_ω = d_ω / vol_ω`,
`c_E = ω / vol_ω, c_V = ∞` recovers directed edge conductance.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Extended Capacities in `(0, ∞]` -/

/-- A capacity in `(0, ∞]`, where `none` represents `∞` and `some r` represents
a finite real capacity `r`. -/
abbrev Cap := Option ℝ

namespace Cap

/-- Infinite capacity `∞`. -/
def inf : Cap := none

/-- Finite capacity `r`. -/
def fin (r : ℝ) : Cap := some r

/-- Real value of a finite capacity, defaulting to `0` for `∞`. -/
def toReal (c : Cap) : ℝ := c.getD 0

/-- A capacity is positive if it is `∞` or `some r` with `0 < r`. -/
def isPos (c : Cap) : Prop :=
  match c with
  | none => True
  | some r => 0 < r

/-- A capacity is nonnegative if it is `∞` or `some r` with `0 ≤ r`. -/
def isNonneg (c : Cap) : Prop :=
  match c with
  | none => True
  | some r => 0 ≤ r

/-- A real number `x` is bounded above by capacity `c`. -/
def leReal (x : ℝ) (c : Cap) : Prop :=
  match c with
  | none => True
  | some r => x ≤ r

/-- Minimum of two capacities in `(0, ∞]`. -/
def min (a b : Cap) : Cap :=
  match a, b with
  | none, b => b
  | a, none => a
  | some x, some y => some (Min.min x y)

/-- Strict inequality `<` on capacities in `[0, ∞]`. -/
def lt (a b : Cap) : Prop :=
  match a, b with
  | some x, some y => x < y
  | some _, none => True
  | none, _ => False

open Classical in
/-- Sum of capacities over a `Finset`: `∞` if any summand is `∞`, otherwise the
finite sum of the real values. The empty sum is `some 0`. -/
noncomputable def sum {ι : Type*} (s : Finset ι) (f : ι → Cap) : Cap :=
  if ∀ i ∈ s, (f i).isSome then
    some (∑ i ∈ s, (f i).toReal)
  else
    none

@[simp]
theorem toReal_some (r : ℝ) : toReal (some r) = r := rfl

@[simp]
theorem toReal_none : toReal none = 0 := rfl

theorem isNonneg_of_isPos {c : Cap} (hc : c.isPos) : c.isNonneg := by
  cases c with
  | none => trivial
  | some r => exact le_of_lt hc

theorem toReal_nonneg {c : Cap} (hc : c.isNonneg) : 0 ≤ c.toReal := by
  cases c with
  | none => exact le_rfl
  | some r => exact hc

theorem leReal_zero_of_isNonneg {c : Cap} (hc : c.isNonneg) : leReal 0 c := by
  cases c with
  | none => trivial
  | some r => exact hc

theorem leReal_of_le {x y : ℝ} {c : Cap} (hxy : x ≤ y) (hy : leReal y c) : leReal x c := by
  cases c with
  | none => trivial
  | some r => exact hxy.trans hy

theorem leReal_min {x : ℝ} {a b : Cap} (ha : leReal x a) (hb : leReal x b) :
    leReal x (Cap.min a b) := by
  cases a with
  | none => exact hb
  | some r =>
    cases b with
    | none => exact ha
    | some s => exact le_min ha hb

theorem le_toReal_of_leReal {x : ℝ} {c : Cap} (hc : c.isSome) (h : leReal x c) :
    x ≤ c.toReal := by
  cases c with
  | none => simp at hc
  | some r => exact h

theorem min_isSome_left {a b : Cap} (ha : a.isSome) : (Cap.min a b).isSome := by
  cases a with
  | none => simp at ha
  | some r =>
    cases b with
    | none => rfl
    | some s => rfl

theorem min_isSome_right {a b : Cap} (hb : b.isSome) : (Cap.min a b).isSome := by
  cases b with
  | none => simp at hb
  | some s =>
    cases a with
    | none => rfl
    | some r => rfl

theorem min_isNonneg {a b : Cap} (ha : a.isNonneg) (hb : b.isNonneg) :
    (Cap.min a b).isNonneg := by
  cases a with
  | none => exact hb
  | some r =>
    cases b with
    | none => exact ha
    | some s => exact le_min ha hb

theorem toReal_min_le_left {a b : Cap} (ha : a.isSome) :
    (Cap.min a b).toReal ≤ a.toReal := by
  cases a with
  | none => simp at ha
  | some r =>
    cases b with
    | none => exact le_rfl
    | some s => exact min_le_left r s

theorem toReal_min_le_right {a b : Cap} (hb : b.isSome) :
    (Cap.min a b).toReal ≤ b.toReal := by
  cases b with
  | none => simp at hb
  | some s =>
    cases a with
    | none => exact le_rfl
    | some r => exact min_le_right r s

theorem sum_empty {ι : Type*} (f : ι → Cap) : Cap.sum (∅ : Finset ι) f = some 0 := by
  classical
  simp [Cap.sum]

theorem sum_eq_some {ι : Type*} {s : Finset ι} {f : ι → Cap}
    (h : ∀ i ∈ s, (f i).isSome) :
    Cap.sum s f = some (∑ i ∈ s, (f i).toReal) := by
  unfold Cap.sum
  exact if_pos h

theorem sum_eq_none {ι : Type*} {s : Finset ι} {f : ι → Cap}
    {i : ι} (hi : i ∈ s) (h : f i = none) :
    Cap.sum s f = none := by
  have hnot : ¬ ∀ j ∈ s, (f j).isSome := by
    intro hall
    have := hall i hi
    simp [h] at this
  unfold Cap.sum
  exact if_neg hnot

theorem sum_isNonneg {ι : Type*} {s : Finset ι} {f : ι → Cap}
    (h : ∀ i ∈ s, (f i).isNonneg) : (Cap.sum s f).isNonneg := by
  classical
  unfold Cap.sum
  split_ifs with hall
  · exact Finset.sum_nonneg (fun i hi => toReal_nonneg (h i hi))
  · trivial

theorem sum_leReal {ι : Type*} {s : Finset ι} {x : ι → ℝ} {f : ι → Cap}
    (h : ∀ i ∈ s, leReal (x i) (f i)) :
    leReal (∑ i ∈ s, x i) (Cap.sum s f) := by
  classical
  unfold Cap.sum
  split_ifs with hall
  · exact Finset.sum_le_sum (fun i hi => le_toReal_of_leReal (hall i hi) (h i hi))
  · trivial

end Cap

/-! ## Directed Multigraphs, Vertex Measures, and Mixed Capacities -/

/-- A directed multigraph on vertex set `Fin n` with `m` indexed arcs `Fin m`. -/
structure Digraph (n m : ℕ) where
  /-- Source (tail) vertex of each arc. -/
  tail : Fin m → Fin n
  /-- Target (head) vertex of each arc. -/
  head : Fin m → Fin n

namespace Digraph

variable {n m : ℕ} (G : Digraph n m)

/-- The set `δ⁻_G(v)` of arcs entering vertex `v`. -/
def inArcs (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.head e = v)

/-- The set `δ⁺_G(v)` of arcs leaving vertex `v`. -/
def outArcs (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.tail e = v)

/-- The set `E(A, B)` of arcs with tail in `A` and head in `B`. -/
def arcsBetween (A B : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.tail e ∈ A ∧ G.head e ∈ B)

/-- The set `E(S, v)` of arcs with tail in `S` and head `v`. -/
def arcsTo (S : Finset (Fin n)) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e = v)

/-- The out-boundary `∂⁺ S = {v ∈ Sᶜ : ∃ u ∈ S, uv ∈ E}` of a vertex set `S`. -/
def outBoundary (S : Finset (Fin n)) : Finset (Fin n) :=
  Sᶜ.filter (fun v => ∃ e : Fin m, G.tail e ∈ S ∧ G.head e = v)

theorem arcsTo_subset_inArcs (S : Finset (Fin n)) (v : Fin n) :
    G.arcsTo S v ⊆ G.inArcs v := by
  intro e he
  simp only [arcsTo, inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.2

theorem sum_arcsBetween_eq_sum_arcsTo (S : Finset (Fin n)) (f : Fin m → ℝ) :
    ∑ e ∈ G.arcsBetween S Sᶜ, f e = ∑ v ∈ Sᶜ, ∑ e ∈ G.arcsTo S v, f e := by
  calc
    ∑ e ∈ G.arcsBetween S Sᶜ, f e
        = ∑ e : Fin m, if G.tail e ∈ S ∧ G.head e ∈ Sᶜ then f e else 0 := by
          rw [arcsBetween, Finset.sum_filter]
    _ = ∑ e : Fin m, ∑ v ∈ Sᶜ, if G.tail e ∈ S ∧ G.head e = v then f e else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases ht : G.tail e ∈ S
          · by_cases hh : G.head e ∈ Sᶜ
            · rw [if_pos ⟨ht, hh⟩, Finset.sum_eq_single (G.head e)]
              · simp [ht]
              · intro v _ hv
                simp [Ne.symm hv]
              · intro h
                exact absurd hh h
            · rw [if_neg (fun h => hh h.2)]
              symm
              apply Finset.sum_eq_zero
              intro v hv
              have hne : G.head e ≠ v := fun heq => hh (heq ▸ hv)
              simp [hne]
          · rw [if_neg (fun h => ht h.1)]
            symm
            apply Finset.sum_eq_zero
            intro v _
            simp [ht]
    _ = ∑ v ∈ Sᶜ, ∑ e : Fin m, if G.tail e ∈ S ∧ G.head e = v then f e else 0 :=
          Finset.sum_comm
    _ = ∑ v ∈ Sᶜ, ∑ e ∈ G.arcsTo S v, f e := by
          apply Finset.sum_congr rfl
          intro v _
          rw [arcsTo, Finset.sum_filter]

end Digraph

/-- A strictly positive probability measure `π : Fin n → ℝ` on `Fin n`. -/
structure ProbMeasure (n : ℕ) where
  /-- Probability mass at each vertex. -/
  weight : Fin n → ℝ
  /-- Every vertex carries strictly positive mass. -/
  pos : ∀ v, 0 < weight v
  /-- Total probability mass equals `1`. -/
  sum_eq_one : ∑ v : Fin n, weight v = 1

instance {n : ℕ} : CoeFun (ProbMeasure n) (fun _ => Fin n → ℝ) where
  coe π := π.weight

namespace ProbMeasure

variable {n : ℕ}

theorem pos_n (π : ProbMeasure n) : 0 < n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have h0 := π.sum_eq_one
  simp at h0

theorem nonempty (π : ProbMeasure n) : Nonempty (Fin n) := ⟨⟨0, π.pos_n⟩⟩

variable (π : ProbMeasure n)

/-- Measure `π(S) = ∑ v ∈ S, π(v)` of a vertex subset `S`. -/
def measure (S : Finset (Fin n)) : ℝ :=
  ∑ v ∈ S, π v

theorem measure_nonneg (S : Finset (Fin n)) : 0 ≤ π.measure S :=
  Finset.sum_nonneg (fun v _ => le_of_lt (π.pos v))

theorem measure_pos_of_nonempty {S : Finset (Fin n)} (hS : S.Nonempty) :
    0 < π.measure S :=
  Finset.sum_pos (fun v _ => π.pos v) hS

theorem measure_univ : π.measure Finset.univ = 1 := π.sum_eq_one

theorem measure_add_compl (S : Finset (Fin n)) :
    π.measure S + π.measure Sᶜ = 1 := by
  unfold measure
  rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  exact π.sum_eq_one

theorem measure_compl (S : Finset (Fin n)) :
    π.measure Sᶜ = 1 - π.measure S := by
  linarith [π.measure_add_compl S]

theorem measure_le_one (S : Finset (Fin n)) : π.measure S ≤ 1 := by
  linarith [π.measure_add_compl S, π.measure_nonneg Sᶜ]

theorem le_one (v : Fin n) : π v ≤ 1 := by
  have h := π.measure_le_one {v}
  simpa [measure] using h

end ProbMeasure

/-- Vertex and arc capacities `c : V ∪ E → (0, ∞]` satisfying the finiteness
assumption `min {c(uv), c(v)} < ∞` for every arc `uv ∈ E` (§1.2). -/
structure Capacities {n m : ℕ} (G : Digraph n m) where
  /-- Vertex capacities `c(v) ∈ (0, ∞]`. -/
  cV : Fin n → Cap
  /-- Arc capacities `c(e) ∈ (0, ∞]`. -/
  cE : Fin m → Cap
  /-- Vertex capacities are positive (or `∞`). -/
  cV_pos : ∀ v, (cV v).isPos
  /-- Arc capacities are positive (or `∞`). -/
  cE_pos : ∀ e, (cE e).isPos
  /-- Every arc has finite effective capacity: `c(e) < ∞` or `c(head e) < ∞`. -/
  arc_finite : ∀ e, (cE e).isSome ∨ (cV (G.head e)).isSome

/-! ## Cut Cost, Expansion, Effective Boundary Capacities, and Shadow Graph -/

/-- Effective boundary contribution `min {c(v), c(E(S, v))}` of vertex `v` for cut `S`. -/
noncomputable def vertexCutCap {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (S : Finset (Fin n)) (v : Fin n) : Cap :=
  Cap.min (c.cV v) (Cap.sum (G.arcsTo S v) c.cE)

theorem vertexCutCap_isSome {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (S : Finset (Fin n)) (v : Fin n) :
    (vertexCutCap G c S v).isSome := by
  unfold vertexCutCap
  cases hv : c.cV v with
  | some r => exact Cap.min_isSome_left rfl
  | none =>
    have hall : ∀ e ∈ G.arcsTo S v, (c.cE e).isSome := by
      intro e he
      simp only [Digraph.arcsTo, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases c.arc_finite e with hce | hcv
      · exact hce
      · rw [he.2, hv] at hcv
        simp at hcv
    rw [Cap.sum_eq_some hall]
    exact Cap.min_isSome_right rfl

theorem vertexCutCap_isNonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (S : Finset (Fin n)) (v : Fin n) :
    (vertexCutCap G c S v).isNonneg :=
  Cap.min_isNonneg (Cap.isNonneg_of_isPos (c.cV_pos v))
    (Cap.sum_isNonneg (fun e _ => Cap.isNonneg_of_isPos (c.cE_pos e)))

theorem vertexCutCap_toReal_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (S : Finset (Fin n)) (v : Fin n) :
    0 ≤ (vertexCutCap G c S v).toReal :=
  Cap.toReal_nonneg (vertexCutCap_isNonneg G c S v)

/-- Directed cut cost `cut_c(S) := ∑_{v ∈ Sᶜ} min {c(v), c(E(S, v))}`. -/
noncomputable def cutCost {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (S : Finset (Fin n)) : ℝ :=
  ∑ v ∈ Sᶜ, (vertexCutCap G c S v).toReal

theorem cutCost_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (S : Finset (Fin n)) :
    0 ≤ cutCost G c S :=
  Finset.sum_nonneg (fun v _ => vertexCutCap_toReal_nonneg G c S v)

/-- Directed expansion `ψ⃗_{π,c}(S) := min(cut_c(S), cut_c(Sᶜ)) / min(π(S), π(Sᶜ))`. -/
noncomputable def expansion {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (S : Finset (Fin n)) : ℝ :=
  min (cutCost G c S) (cutCost G c Sᶜ) / min (π.measure S) (π.measure Sᶜ)

theorem expansion_compl {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (S : Finset (Fin n)) :
    expansion G π c Sᶜ = expansion G π c S := by
  unfold expansion
  rw [compl_compl, min_comm (cutCost G c Sᶜ), min_comm (π.measure Sᶜ)]

theorem expansion_nonneg {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (S : Finset (Fin n)) :
    0 ≤ expansion G π c S := by
  unfold expansion
  exact div_nonneg (le_min (cutCost_nonneg G c S) (cutCost_nonneg G c Sᶜ))
    (le_min (π.measure_nonneg S) (π.measure_nonneg Sᶜ))

/-- Minimum directed expansion `ψ⃗(G, π, c)` over nonempty proper subsets `S ⊊ V`. -/
noncomputable def minExpansion {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) : ℝ :=
  sInf { r : ℝ | ∃ S : Finset (Fin n),
    S.Nonempty ∧ Sᶜ.Nonempty ∧ r = expansion G π c S }

/-- `α`-balanced directed expansion `ψ⃗_α(G, π, c)` over subsets with
`π(S) ≥ α` and `π(Sᶜ) ≥ α`. -/
noncomputable def balancedExpansion {n m : ℕ} (α : ℝ) (G : Digraph n m)
    (π : ProbMeasure n) (c : Capacities G) : ℝ :=
  sInf { r : ℝ | ∃ S : Finset (Fin n),
    α ≤ π.measure S ∧ α ≤ π.measure Sᶜ ∧ r = expansion G π c S }

/-- Effective boundary capacity `b_c(v) := min {c(v), c(E(V, v))}` of vertex `v`. -/
noncomputable def bCap {n m : ℕ} (G : Digraph n m) (c : Capacities G) (v : Fin n) : ℝ :=
  (Cap.min (c.cV v) (Cap.sum (G.inArcs v) c.cE)).toReal

theorem bCap_isSome {n m : ℕ} (G : Digraph n m) (c : Capacities G) (v : Fin n) :
    (Cap.min (c.cV v) (Cap.sum (G.inArcs v) c.cE)).isSome := by
  cases hv : c.cV v with
  | some r => exact Cap.min_isSome_left rfl
  | none =>
    have hall : ∀ e ∈ G.inArcs v, (c.cE e).isSome := by
      intro e he
      simp only [Digraph.inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases c.arc_finite e with hce | hcv
      · exact hce
      · rw [he, hv] at hcv
        simp at hcv
    rw [Cap.sum_eq_some hall]
    exact Cap.min_isSome_right rfl

theorem bCap_nonneg {n m : ℕ} (G : Digraph n m) (c : Capacities G) (v : Fin n) :
    0 ≤ bCap G c v :=
  Cap.toReal_nonneg <| Cap.min_isNonneg (Cap.isNonneg_of_isPos (c.cV_pos v))
    (Cap.sum_isNonneg (fun e _ => Cap.isNonneg_of_isPos (c.cE_pos e)))

theorem bCap_le_cV {n m : ℕ} (G : Digraph n m) (c : Capacities G) (v : Fin n)
    (hv : (c.cV v).isSome) :
    bCap G c v ≤ (c.cV v).toReal :=
  Cap.toReal_min_le_left hv

open Classical in
/-- The set `H_c := {v ∈ V : c(v) < c(E(V, v))}` of vertex-bottlenecked vertices. -/
noncomputable def bottleneckSet {n m : ℕ} (G : Digraph n m) (c : Capacities G) :
    Finset (Fin n) :=
  Finset.univ.filter (fun v => Cap.lt (c.cV v) (Cap.sum (G.inArcs v) c.cE))

/-- Maximum boundary-to-contained weight ratio `M_{c/π} := max_{v ∈ V} b_c(v) / π(v)`. -/
noncomputable def capRatioMax {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr π.nonempty) (fun v => bCap G c v / π v)

theorem le_capRatioMax {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (v : Fin n) :
    bCap G c v / π v ≤ capRatioMax G π c :=
  Finset.le_sup' (fun u => bCap G c u / π u) (Finset.mem_univ v)

theorem capRatioMax_le {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {M : ℝ} (h : ∀ v : Fin n, bCap G c v / π v ≤ M) :
    capRatioMax G π c ≤ M :=
  Finset.sup'_le _ _ (fun v _ => h v)

theorem capRatioMax_nonneg {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) :
    0 ≤ capRatioMax G π c := by
  obtain ⟨v⟩ := π.nonempty
  exact (div_nonneg (bCap_nonneg G c v) (le_of_lt (π.pos v))).trans
    (le_capRatioMax G π c v)

/-- The undirected shadow graph `Γ_c` on `Fin n`, whose edges are
`{{u, v} : uv ∈ E, v ∈ H_c, u ≠ v}` (§1.2, §7). -/
def shadowGraph {n m : ℕ} (G : Digraph n m) (c : Capacities G) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel
    (fun u v => ∃ e : Fin m, G.tail e = u ∧ G.head e = v ∧ v ∈ bottleneckSet G c)

/-! ## Core Specializations -/

/-! ### 1. Directed Vertex Expansion (`c_V = π, c_E = ∞`) -/

/-- Vertex-capacitated instance `c_V = π`, `c_E = ∞` for directed vertex expansion. -/
def vertexCapacities {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n) : Capacities G where
  cV v := some (π v)
  cE _ := none
  cV_pos v := π.pos v
  cE_pos _ := trivial
  arc_finite _ := Or.inr rfl

theorem cutCost_vertexCapacities {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (S : Finset (Fin n)) :
    cutCost G (vertexCapacities G π) S = π.measure (G.outBoundary S) := by
  classical
  unfold cutCost ProbMeasure.measure Digraph.outBoundary
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  unfold vertexCutCap vertexCapacities
  dsimp only
  split_ifs with h
  · obtain ⟨e, ht, hh⟩ := h
    have he : e ∈ G.arcsTo S v := by
      simp [Digraph.arcsTo, ht, hh]
    rw [Cap.sum_eq_none he rfl]
    rfl
  · have hemp : G.arcsTo S v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [Digraph.arcsTo, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact h ⟨e, he.1, he.2⟩
    rw [hemp, Cap.sum_empty]
    change min (π v) 0 = 0
    exact min_eq_right (le_of_lt (π.pos v))

/-- Directed vertex expansion
`ψ⃗_π(S) = min(π(∂⁺ S), π(∂⁺ Sᶜ)) / min(π(S), π(Sᶜ))`. -/
noncomputable def directedVertexExpansion {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (S : Finset (Fin n)) : ℝ :=
  min (π.measure (G.outBoundary S)) (π.measure (G.outBoundary Sᶜ)) /
    min (π.measure S) (π.measure Sᶜ)

theorem expansion_vertexCapacities {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (S : Finset (Fin n)) :
    expansion G π (vertexCapacities G π) S = directedVertexExpansion G π S := by
  unfold expansion directedVertexExpansion
  rw [cutCost_vertexCapacities, cutCost_vertexCapacities]

theorem bCap_vertexCapacities_le {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (v : Fin n) :
    bCap G (vertexCapacities G π) v ≤ π v :=
  bCap_le_cV G (vertexCapacities G π) v rfl

theorem capRatioMax_vertexCapacities_le_one {n m : ℕ} (G : Digraph n m)
    (π : ProbMeasure n) :
    capRatioMax G π (vertexCapacities G π) ≤ 1 := by
  apply capRatioMax_le
  intro v
  exact (div_le_one (π.pos v)).mpr (bCap_vertexCapacities_le G π v)

theorem mem_bottleneckSet_vertexCapacities {n m : ℕ} (G : Digraph n m)
    (π : ProbMeasure n) (v : Fin n) :
    v ∈ bottleneckSet G (vertexCapacities G π) ↔ (G.inArcs v).Nonempty := by
  classical
  simp only [bottleneckSet, Finset.mem_filter, Finset.mem_univ, true_and, vertexCapacities]
  constructor
  · intro h
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Cap.sum_empty] at h
    exact not_lt_of_gt (π.pos v) h
  · rintro ⟨e, he⟩
    rw [Cap.sum_eq_none he rfl]
    trivial

theorem shadowGraph_vertexCapacities_adj {n m : ℕ} (G : Digraph n m)
    (π : ProbMeasure n) (u v : Fin n) :
    (shadowGraph G (vertexCapacities G π)).Adj u v ↔
      u ≠ v ∧ ((∃ e, G.tail e = u ∧ G.head e = v) ∨
        (∃ e, G.tail e = v ∧ G.head e = u)) := by
  simp only [shadowGraph, SimpleGraph.fromRel_adj, mem_bottleneckSet_vertexCapacities]
  constructor
  · rintro ⟨hne, ⟨e, ht, hh, _⟩ | ⟨e, ht, hh, _⟩⟩
    · exact ⟨hne, Or.inl ⟨e, ht, hh⟩⟩
    · exact ⟨hne, Or.inr ⟨e, ht, hh⟩⟩
  · rintro ⟨hne, ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩⟩
    · refine ⟨hne, Or.inl ⟨e, ht, hh, ⟨e, ?_⟩⟩⟩
      simp [Digraph.inArcs, hh]
    · refine ⟨hne, Or.inr ⟨e, ht, hh, ⟨e, ?_⟩⟩⟩
      simp [Digraph.inArcs, hh]

/-! ### 2. Directed Edge Conductance (`π_ω = d_ω / vol_ω`, `c_E = ω / vol_ω`, `c_V = ∞`) -/

/-- Weighted total degree `d_ω(v) = ω(δ⁻(v)) + ω(δ⁺(v))` for arc weights `ω`. -/
def weightedDeg {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ) (v : Fin n) : ℝ :=
  (∑ e ∈ G.inArcs v, ω e) + (∑ e ∈ G.outArcs v, ω e)

/-- Weighted volume `vol_ω(S) = ∑_{v ∈ S} d_ω(v)` of a vertex set `S`. -/
def weightedVol {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ v ∈ S, weightedDeg G ω v

theorem weightedVol_univ_pos {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hdeg : ∀ v, 0 < weightedDeg G ω v) :
    0 < weightedVol G ω Finset.univ :=
  Finset.sum_pos (fun v _ => hdeg v) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)

/-- Normalized degree measure `π_ω(v) = d_ω(v) / vol_ω(V)`. -/
noncomputable def edgeMeasure {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hdeg : ∀ v, 0 < weightedDeg G ω v) : ProbMeasure n where
  weight v := weightedDeg G ω v / weightedVol G ω Finset.univ
  pos v := div_pos (hdeg v) (weightedVol_univ_pos G ω hn hdeg)
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (weightedVol_univ_pos G ω hn hdeg))

/-- Normalized arc capacities `c_ω(e) = ω(e) / vol_ω(V)` (with `c_V = ∞`). -/
noncomputable def edgeCapacities {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v) : Capacities G where
  cV _ := none
  cE e := some (ω e / weightedVol G ω Finset.univ)
  cV_pos _ := trivial
  cE_pos e := div_pos (hω e) (weightedVol_univ_pos G ω hn hdeg)
  arc_finite _ := Or.inl rfl

theorem cutCost_edgeCapacities {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v)
    (S : Finset (Fin n)) :
    cutCost G (edgeCapacities G ω hn hω hdeg) S =
      (∑ e ∈ G.arcsBetween S Sᶜ, ω e) / weightedVol G ω Finset.univ := by
  unfold cutCost
  have hterm : ∀ v ∈ Sᶜ,
      (vertexCutCap G (edgeCapacities G ω hn hω hdeg) S v).toReal =
        ∑ e ∈ G.arcsTo S v, ω e / weightedVol G ω Finset.univ := by
    intro v _
    unfold vertexCutCap edgeCapacities
    dsimp only
    rw [Cap.sum_eq_some (fun _ _ => rfl)]
    rfl
  rw [Finset.sum_congr rfl hterm, ← G.sum_arcsBetween_eq_sum_arcsTo S, Finset.sum_div]

/-- Directed edge conductance
`φ⃗_ω(S) = min(ω(E(S, Sᶜ)), ω(E(Sᶜ, S))) / min(vol_ω(S), vol_ω(Sᶜ))`. -/
noncomputable def directedEdgeConductance {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  min (∑ e ∈ G.arcsBetween S Sᶜ, ω e) (∑ e ∈ G.arcsBetween Sᶜ S, ω e) /
    min (weightedVol G ω S) (weightedVol G ω Sᶜ)

theorem expansion_edgeCapacities {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v)
    (S : Finset (Fin n)) :
    expansion G (edgeMeasure G ω hn hdeg) (edgeCapacities G ω hn hω hdeg) S =
      directedEdgeConductance G ω S := by
  have hvol : 0 < weightedVol G ω Finset.univ := weightedVol_univ_pos G ω hn hdeg
  have hvol_ne : weightedVol G ω Finset.univ ≠ 0 := ne_of_gt hvol
  unfold expansion directedEdgeConductance
  rw [cutCost_edgeCapacities, cutCost_edgeCapacities, compl_compl]
  have hmS : (edgeMeasure G ω hn hdeg).measure S =
      weightedVol G ω S / weightedVol G ω Finset.univ := by
    simp [ProbMeasure.measure, edgeMeasure, weightedVol, Finset.sum_div]
  have hmSc : (edgeMeasure G ω hn hdeg).measure Sᶜ =
      weightedVol G ω Sᶜ / weightedVol G ω Finset.univ := by
    simp [ProbMeasure.measure, edgeMeasure, weightedVol, Finset.sum_div]
  rw [hmS, hmSc]
  rw [min_div_div_right (le_of_lt hvol), min_div_div_right (le_of_lt hvol)]
  exact div_div_div_cancel_right₀ hvol_ne _ _

theorem bottleneckSet_edgeCapacities {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v) :
    bottleneckSet G (edgeCapacities G ω hn hω hdeg) = ∅ := by
  classical
  ext v
  simp [bottleneckSet, edgeCapacities, Cap.lt]

theorem bCap_edgeCapacities_le {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v)
    (v : Fin n) :
    bCap G (edgeCapacities G ω hn hω hdeg) v ≤ (edgeMeasure G ω hn hdeg) v := by
  have hvol : 0 < weightedVol G ω Finset.univ := weightedVol_univ_pos G ω hn hdeg
  unfold bCap edgeCapacities edgeMeasure weightedDeg
  dsimp only
  rw [Cap.sum_eq_some (fun _ _ => rfl)]
  change (∑ e ∈ G.inArcs v, ω e / weightedVol G ω Finset.univ) ≤
    ((∑ e ∈ G.inArcs v, ω e) + (∑ e ∈ G.outArcs v, ω e)) / weightedVol G ω Finset.univ
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt hvol)
  have hout : 0 ≤ ∑ e ∈ G.outArcs v, ω e :=
    Finset.sum_nonneg (fun e _ => le_of_lt (hω e))
  linarith

theorem capRatioMax_edgeCapacities_le_one {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v) :
    capRatioMax G (edgeMeasure G ω hn hdeg) (edgeCapacities G ω hn hω hdeg) ≤ 1 := by
  apply capRatioMax_le
  intro v
  exact (div_le_one ((edgeMeasure G ω hn hdeg).pos v)).mpr
    (bCap_edgeCapacities_le G ω hn hω hdeg v)

theorem shadowGraph_edgeCapacities {n m : ℕ} (G : Digraph n m) (ω : Fin m → ℝ)
    (hn : 0 < n) (hω : ∀ e, 0 < ω e) (hdeg : ∀ v, 0 < weightedDeg G ω v) :
    shadowGraph G (edgeCapacities G ω hn hω hdeg) = ⊥ := by
  ext u v
  simp [shadowGraph, bottleneckSet_edgeCapacities]

end Formalgo.Algorithms.DirectedSpectralCuts.Math
