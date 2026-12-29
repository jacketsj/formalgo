import BlockFlow.Impl.Layout.Frame

/-!
# The sparse frame satisfies the refinement input contract

The endpoint and group transposes work for arbitrary loops and group
sizes. Singleton load blocks provide exactly the bijective inverse.
-/

namespace BlockFlow.Impl.Layout

open Engine

variable {I : BlockInstance}

/-- Instantiate the method input at given arrays, without choosing
any enumeration of incidence sets or preimages. -/
def frame (hb : Function.Bijective I.block) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    {L : ℕ} (rows : Vector (List (Fin (I.n + I.m))) L) (α h μ : ℝ) :=
  fill (base I w) (build I.G.tail I.G.head I.group I.block hb.2)
    (stage I st) (point I X y) rows α h μ

-- Sketch: Read the stored group lengths, block representatives and
-- incident rows. All numerical fields are projections.
theorem frame_rep (hb : Function.Bijective I.block) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    {cs : List (Finset (Fin (I.n + I.m)))}
    {rows : Vector (List (Fin (I.n + I.m))) cs.length} (hc : Rows cs rows)
    (α h μ : ℝ) : (frame hb X y st w rows α h μ).Rep I X y st w cs α h μ := by
  exact ⟨rfl, rfl, rfl, funext (sizes I.G.tail I.G.head I.group I.block hb.2), rfl,
    Fibers.right _ hb.2, Fibers.left _ hb, incidence I.G.tail I.G.head I.group _ hb.2,
    incidence_nodup I.G.tail I.G.head I.group _ hb.2, Fibers.mem I.group, Fibers.nodup I.group,
    hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BlockFlow.Impl.Layout
