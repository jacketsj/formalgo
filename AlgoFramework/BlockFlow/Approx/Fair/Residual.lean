import BlockFlow.Approx.FairPair

/-!
# L8: a residual flow or cut on fixed capacities

Adapted from Li and Li, *A Simple and Fast Algorithm for Fair Cuts*,
§2 (arXiv:2411.19098). D26 uses the original graph's cut family.
The extra row for S controls the progress of an augmentation on
the mutable edges of the current cut.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- A signed edge flow h is constrained by −back ≤ h ≤ fwd. -/
structure Box (m : ℕ) where
  fwd : Fin m → ℝ
  back : Fin m → ℝ

/-- Feasible augmentations include zero and move at most twice
the original capacity in either direction. -/
structure Box.Valid (u : Box m) (c : Fin m → ℝ) : Prop where
  fwd : ∀ e, 0 ≤ u.fwd e
  back : ∀ e, 0 ≤ u.back e
  bound : ∀ e, u.fwd e + u.back e ≤ 2 * c e

/-- A feasible vector in the directed residual box. -/
def Box.Fits (u : Box m) (h : Fin m → ℝ) : Prop :=
  ∀ e, -u.back e ≤ h e ∧ h e ≤ u.fwd e

/-- Half the total available range on each edge. This is the
original capacity on mutable edges and zero on frozen edges. -/
noncomputable def Box.width (u : Box m) (e : Fin m) : ℝ :=
  (u.fwd e + u.back e) / 2

variable (G : Digraph n m)

/-- Directed residual capacity leaving X, counting both orientations. -/
noncomputable def residual (u : Box m) (X : Finset (Fin n)) : ℝ :=
  ∑ e, ((if G.tail e ∈ X ∧ G.head e ∉ X then u.fwd e else 0) +
    (if G.head e ∈ X ∧ G.tail e ∉ X then u.back e else 0))

/-- Desired net inflow at each vertex. -/
noncomputable def target (s t : Fin n) (τ : ℝ) (v : Fin n) : ℝ :=
  (if v = t then τ else 0) - (if v = s then τ else 0)

/-- Keep the error on a cut small relative to its reference capacity. -/
def Accurate (b : Fin n → ℝ) (h c : Fin m → ℝ) (C : Finset (Fin n)) (η : ℝ) : Prop :=
  |cutDemand (fun v => b v - G.inflow h v) C| ≤ η * G.boundary c C

/-- The fixed rows certify global repairability. The extra S row
is measured only on mutable edges, independently of frozen capacity. -/
structure Augments (c : Fin m → ℝ) (cuts : List (Finset (Fin n))) (u : Box m)
    (S : Finset (Fin n)) (b : Fin n → ℝ) (η : ℝ) (h : Fin m → ℝ) : Prop where
  fits : u.Fits h
  fixed : ∀ C ∈ cuts, Accurate G b h c C η
  progress : Accurate G b h u.width S η

/-- Alternative outputs of a residual call. -/
def Reply (c : Fin m → ℝ) (cuts : List (Finset (Fin n))) (u : Box m)
    (S : Finset (Fin n)) (s t : Fin n) (τ η : ℝ) :
    Finset (Fin n) ⊕ (Fin m → ℝ) → Prop
  | .inl X => s ∈ X ∧ t ∉ X ∧ residual G u X < τ
  | .inr h => Augments G c cuts u S (target s t τ) η h

end BlockFlow.Approx.Fair
