import BlockFlow.MaxFlow.Public.SizeSearch

/-! # Total charged program at an enlarged reserve

The portable program is chosen once. Its budget includes the
original graph packing, the explicit tape, all actual search calls
and the residual verifier, independently of the reserve choice.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Formalgo Formalgo.Lib.IR Engine MachineKit.Control
open WordFlow

-- Sketch: The original labels enter only through the radix passes.
-- The remaining boundary work is affine in the sparse edge and tape
-- counts, and one additional unit is reserved by the extraction.
theorem boundary_work (a : ℕ) :
    Linear (fun P => boundaryCost P (tapeLength P a) + 1) := by
  have hlabel : Small (fun P => P.n.log2 + 1) :=
    (PolynomialIn.identity Pack.labelBits).mono fun P => le_max_left _ _
  have hm : Linear (fun P => P.m) := liftLinear Input.Resource.edges
  have x := Linear.left hlabel ((hm.scale 10).add (fixed 28))
  exact (((((x.add (hm.scale 70)).add (fixed 120)).add (liftLinear (tape_linear a))).add (fixed 1))).mono
    fun P => le_rfl

-- Sketch: Apply the actual boundary and installed-search bound to
-- the full charged source program, keeping the encoded tape length.
theorem budget_bound (a : ℕ) {W : Input → ℕ} (hw : Small W)
    (hres : ∀ P, reserve P a ≤ W P) :
    ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
      total (charge Installed.search.plan) (WordFlow.input P a (2^W P) xs) + 1 ≤
        C * (P.m + 1) * (Pack.labelBits P + 1)^d := by
  obtain ⟨B, hB, hb⟩ := priced a hw hres
  obtain ⟨C, d, hc⟩ := ((boundary_work a).add hB).bound
  refine ⟨C, d, fun P xs hlen => ?_⟩
  have hp := total_bound P a (2^W P) xs Installed.search.plan
  have h := hb P xs hlen
  have hq := hc P
  rw [hlen] at hp
  omega

end BlockFlow.MaxFlow.Public.Size
