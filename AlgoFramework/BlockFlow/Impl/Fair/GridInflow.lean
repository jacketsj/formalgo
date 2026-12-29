import BlockFlow.Impl.Fair.GridActions
import BlockFlow.Impl.Fair.Remainder

/-!
# Signed inflow on the common capacity grid

The incidence scan and the final demand subtraction are additive.
A loop updates the same cell twice and still preserves its grid.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

open BlockFlow.Impl.CMGPrep

def VectorOn (D : ℕ) (x : Vector ℚ n) := On D (Method.readVector x)

theorem VectorOn.set {x : Vector ℚ n} (h : VectorOn D x) (i : Fin n)
    {a : ℚ} (ha : Denom D a) : VectorOn D (x.set i.val a) := by
  unfold VectorOn
  rw [Method.readVector_set]
  intro j
  by_cases he : j = i
  · simpa [he] using ha
  · simpa [he] using h j

theorem VectorOn.replicate (n : ℕ) : VectorOn D (Vector.replicate n 0) := by
  intro i
  simp only [Method.readVector, Vector.getElem_replicate]
  exact Denom.zero _

variable (G : Digraph n m) {f : Fin m → ℚ} (h : On D f)
include h

theorem endpoint (e : Fin m) {x : Vector ℚ n} (hx : VectorOn D x) :
    RatPost (inflowStep G f x e) (VectorOn D) := by
  unfold inflowStep
  refine (sub (hx (G.tail e)) (h e)).bind fun a ha => ?_
  have hy := hx.set (G.tail e) ha
  refine (add (hy (G.head e)) (h e)).bind fun b hb => ?_
  exact RatPost.pure (hy.set (G.head e) hb)

theorem inflow : RatPost (inflowM G f) (On D) := by
  unfold inflowM
  refine RatPost.atValue (0 : ℚ) rfl ?_
  refine (RatPost.fold (step := inflowStep G f) (fun _ e hx => endpoint G h e hx)
    (VectorOn.replicate n) (List.finRange m)).bind fun _ hx => ?_
  exact RatPost.pure hx

theorem remainder {b : Fin n → ℚ} (hb : On D b) :
    RatPost (remainderM G b f) (On D) := by
  unfold remainderM
  exact (inflow G h).bind fun _ hy => gather fun i => sub (hb i) (hy i)

end BlockFlow.Impl.Fair.Grid
