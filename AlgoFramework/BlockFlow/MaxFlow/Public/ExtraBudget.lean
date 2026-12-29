import BlockFlow.MaxFlow.Public.ExtraSearch
import BlockFlow.MaxFlow.Public.SizeBudget

/-! # Overall charge for an arbitrary linear tape allowance

The original encoding and boundary traversals now receive the full
public tape length, as do the search and its refinement calls.
The actual compiled program is unchanged.
-/
namespace BlockFlow.MaxFlow.Public.Extra

open Formalgo Formalgo.Lib.IR Engine MachineKit.Control
open WordFlow

-- Sketch: Charge all supplied digits in the public boundary.
theorem boundary_work (a : ℕ) {N : Input → ℕ} (hn : Size.Linear N) :
    Size.Linear (fun P => boundaryCost P (N P) + 1) := by
  refine ((Size.boundary_work a).add hn).mono fun P => ?_
  unfold boundaryCost
  omega

-- Sketch: Combine the actual charged boundary with the ranked
-- search at the enlarged reserve and sufficient tape length.
theorem budget_bound (a : ℕ) {W N : Input → ℕ} (hw : Size.Small W)
    (hres : ∀ P, WordFlow.reserve P a ≤ W P) (hn : Size.Linear N)
    (ht : ∀ P, WordFlow.tapeLength P a ≤ N P) :
    ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length = N P →
      total (WordFlow.charge WordFlow.Installed.search.plan) (WordFlow.input P a (2^W P) xs) + 1 ≤
        C * (P.m + 1) * (Pack.labelBits P + 1)^d := by
  obtain ⟨B, hB, hb⟩ := priced a hw hres hn ht
  obtain ⟨C, d, hc⟩ := ((boundary_work a hn).add hB).bound
  refine ⟨C, d, fun P xs hlen => ?_⟩
  have hp := total_bound P a (2^W P) xs Installed.search.plan
  have h := hb P xs hlen
  have hq := hc P
  rw [hlen] at hp
  omega

end BlockFlow.MaxFlow.Public.Extra
