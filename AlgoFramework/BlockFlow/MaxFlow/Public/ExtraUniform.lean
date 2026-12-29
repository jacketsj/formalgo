import BlockFlow.MaxFlow.Public.ExtraBudget
import BlockFlow.MaxFlow.Public.ExtraUniformCore

/-! The concrete installed search has a uniform sparse budget
for the padded external tape. Specialize the common sizing
construction to that actual budget. -/
namespace BlockFlow.MaxFlow.Public.Extra

open Formalgo.Lib.IR WordFlow

-- Sketch: The pad, reserve, width and clock are fixed monomials
-- in the public label scale. The actual portable program and
-- its compiler extraction are independent of all sampled bits.
theorem sized_funded :
    ∃ p : Prog, ∀ a : ℕ, ∃ A b R r D j : ℕ, ∀ P : Input,
      let v := Pack.labelBits P+1
      let N := (P.m+1)*(A*v^b)
      let W := R*v^r
      let L := D*v^j
      let T := (P.m+1)*L
      reserve P a≤W ∧ W<L ∧ tapeLength P a≤N ∧ N≤T ∧
      ∀ xs : List (Fin 2), xs.length=N → Size.SizedRun p P a W L T xs :=
  sized_funded_of_budget (fun a _ _ hw hr hn ht => budget_bound a hw hr hn ht)

end BlockFlow.MaxFlow.Public.Extra
