import BlockFlow.Impl.BuildRat.Crossing

/-!
# Rational load entries

The two load sweeps use the same coordinate and group references.
The first extends rows and columns, the second also writes the
load residual to the corresponding slot in the offset vector.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

variable (r : Rows ℚ (m + (m + J)) (L + J))
variable (c : Cols ℚ (L + J) (m + (m + K)))

variable (z t : ℚ)

theorem flow (e : Fin m) :
    Mapped pair (l3a_flowLoadEntry x z t r c e)
      (l3a_flowLoadEntry x.real z t (rowsOf r) (colsOf c) e) := by
  unfold l3a_flowLoadEntry
  refine (mul t (x.load (x.group e))).bind fun d => ?_
  refine (mul (x.flow e) (x.coeff e)).bind fun p => ?_
  refine (div p d).bind fun q => ?_
  refine (sub z q).bind fun v => ?_
  refine (abs v).bind fun a => ?_
  exact extend r c (l3a_cFlow e) (l3a_pLoad (x.group e)) (l3a_bFlow e) v a

theorem flows (es : List (Fin m)) :
    Mapped pair (l3a_flowLoadLoop x z t es r c)
      (l3a_flowLoadLoop x.real z t es (rowsOf r) (colsOf c)) := by
  induction es generalizing r c with
  | nil => exact Mapped.pure _
  | cons e es ih =>
    rw [l3a_flowLoadLoop, l3a_flowLoadLoop]
    exact (flow x r c z t e).bind fun y => ih y.1 y.2

variable (v : ℚ) (l : Fin J → ℚ) (g : Fin (L + J) → ℚ)

theorem entry (j : Fin J) :
    Mapped state (l3a_loadEntry x t v l r c g j)
      (l3a_loadEntry x.real t v (tableMap liftQ l) (rowsOf r)
        (colsOf c) (tableMap liftQ g) j) := by
  unfold l3a_loadEntry
  refine (abs v).bind fun a => ?_
  refine (mul t (x.load j)).bind fun d => ?_
  refine (div (l j) d).bind fun u => ?_
  refine (div u x.h).bind fun y => ?_
  unfold Mapped
  apply RatLink.pure
  simp only [state, rowsOf, colsOf, tableMap_update, List.map_append, List.map_cons, List.map_nil]
  rfl

theorem loads (js : List (Fin J)) :
    Mapped state (l3a_loadLoop x t v l js r c g)
      (l3a_loadLoop x.real t v (tableMap liftQ l) js
        (rowsOf r) (colsOf c) (tableMap liftQ g)) := by
  induction js generalizing r c g with
  | nil => exact Mapped.pure _
  | cons j js ih =>
    rw [l3a_loadLoop, l3a_loadLoop]
    exact (entry x r c t v l g j).bind fun y => ih y.1 y.2.1 y.2.2

end BlockFlow.Impl.BuildRat
