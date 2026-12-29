import BlockFlow.Approx.HierMain

/-!
# Auxiliary graph: shared definitions (task X2-defs)

Part of LRW Lemma 5.5 (`briefs/sources/LRW25_sec5_6.tex.txt`, §5.1); assembled in
`Approx/AuxGraph.lean`. Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- The auxiliary digraph: original edges, then `x`-, `s`-, `t`-edges for every vertex. -/
def auxGraph (G : Digraph n m) : Digraph (n + 3) (m + (n + (n + n))) where
  tail := Fin.addCases (fun e => Fin.castAdd 3 (G.tail e))
    (Fin.addCases (fun _ => Fin.natAdd n 0) (Fin.addCases (fun _ => Fin.natAdd n 1)
      (fun _ => Fin.natAdd n 2)))
  head := Fin.addCases (fun e => Fin.castAdd 3 (G.head e))
    (Fin.addCases (fun v => Fin.castAdd 3 v) (Fin.addCases (fun v => Fin.castAdd 3 v)
      (fun v => Fin.castAdd 3 v)))

/-- Capacities of `G[A, γ, s, t]`. -/
noncomputable def auxCap (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ) (A : Finset (Fin n))
    (γ : ℝ) (sw tw : Fin n → ℝ) : Fin (m + (n + (n + n))) → ℝ := by
  classical
  exact Fin.addCases (fun e => if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0)
    (Fin.addCases (fun v => if v ∈ A then γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v
        else 0)
      (Fin.addCases (fun v => if v ∈ A then sw v else 0) (fun v => if v ∈ A then tw v else 0)))

/-- Total capacity of the three terminal edges at `v`. -/
noncomputable def termCap (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ) (A : Finset (Fin n))
    (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) : ℝ := by
  classical
  exact if v ∈ A then γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v + sw v + tw v
    else 0

/-- A vertex demand on `G`, placed on the original vertices of the auxiliary graph. -/
def liftD (d : Fin n → ℝ) : Fin (n + 3) → ℝ := Fin.addCases d (fun _ => 0)

/-- The demand `a` at the vertex `x`. -/
def atX (a : ℝ) : Fin (n + 3) → ℝ := Fin.addCases (fun _ => 0) (fun k => if k = 0 then a else 0)

/-- The approximator family on the auxiliary graph. -/
noncomputable def auxFamily (P : ℕ → Fin n → ℕ) (L : ℕ) (A : Finset (Fin n)) :
    Finset (Finset (Fin (n + 3))) := by
  classical
  exact ((cutFamily P L).image fun C => (C ∩ A).map (Fin.castAddEmb 3)) ∪
    {{Fin.natAdd n 0}, {Fin.natAdd n 1}, {Fin.natAdd n 2}} ∪
    ((univ.filter fun v => v ∉ A).image fun v => ({Fin.castAdd 3 v} : Finset (Fin (n + 3))))

end BlockFlow.Approx
