import BlockFlow.MaxFlow.Seed.Decode
import BlockFlow.MaxFlow.Front.Result
import BlockFlow.MaxFlow.Online.Threshold

/-!
# Entering the numerical loop from the compiled preprocessing kernels

Read the eight header fields from the front end and the shared edge
array from the threshold seed kernel. Only the demand, zero lower
bounds and denominator are built locally. The scalar service receives
the same initialization sequence for every possible reply path.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

/-- Threshold data read from the indexed table of the seed program. -/
def unpackSetup (F bits grid : ℕ) (f : ℕ → Seed.Row) : P.Setup :=
  let den := (powerTwoPlan grid).value
  ⟨bits, ⟨Seed.endpoints P f, den, (P.demandPlan den F).value,
    Vector.replicate P.redEdges 0, Seed.upper P f, Seed.costs P f⟩⟩

-- Sketch: Each of the three arrays recovered from machine words
-- is the corresponding component of the exact setup plan.
theorem unpackSetup_eq (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    {r : Seed.Result} (hr : Seed.Ready P F hcap r) :
    P.unpackSetup F (scaleBits P.decisionScale) (100 * scaleBits P.decisionScale)
        (Seed.indexed r) = (P.setupPlan P.endpoints P.capacities F).value := by
  simp only [unpackSetup, Seed.endpoints_eq P F hcap r hr, Seed.upper_eq P F hcap r hr,
    Seed.costs_eq P F hcap r hr, setupPlan, Charged.thenDo_value, Charged.map_value,
    P.bitsPlan_eq _ P.capacities_eq]
  rfl

/-- Numerical action using the supplied front-end header and seed reply. -/
def seededThreshold {V : Type} [Inhabited V] (hCost k F : ℕ)
    (h : Front.Header) (r : Seed.Result) : Method (Reply V) (Option P.Answer) := do
  let f := Seed.indexed r
  let b := P.unpackSetup F h.2.2.2.1 h.2.2.2.2.2.2.2 f
  let t := h.2.2.2.2
  let l : Limits := ⟨t.1, t.2.1, t.2.2.1⟩
  let x ← (seed P.n b.data.upper (Seed.numerators P f) (r.2 : ℤ)).link scalar
  StopTape.online (P.onlineStep hCost k P.endpoints F b) none l.fuel (first l x)

-- Sketch: Identify the starting objective by its common cast, then
-- substitute the integer arrays. The three stage counts agree by
-- definition of the front-end header.
theorem seededThreshold_eq {V : Type} [Inhabited V] (hCost k F : ℕ)
    (hcap : ∀ e, 0 < P.cap e) {r : Seed.Result} (hr : Seed.Ready P F hcap r) :
    P.seededThreshold (V := V) hCost k F (Front.expected P) r =
      P.onlineThreshold hCost k P.endpoints P.capacities F := by
  have he := P.startCost_eq F hcap _ (P.startPlan_entry _ _ P.endpoints_eq P.capacities_eq F)
  have ho : (r.2 : ℤ) =
      (P.startCost (P.startPlan P.endpoints P.capacities F).value).value := by
    exact_mod_cast hr.objective.trans he.symm
  simp only [seededThreshold, Front.expected, P.unpackSetup_eq F hcap hr, ho,
    Seed.numerators_eq P F hcap r hr]
  have hb := (P.setupPlan_rep P.endpoints P.capacities F P.endpoints_eq P.capacities_eq).bits
  rw [← hb]
  rfl

end BlockFlow.MaxFlow.Input
