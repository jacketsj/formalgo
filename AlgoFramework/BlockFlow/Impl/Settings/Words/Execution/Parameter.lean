import BlockFlow.Impl.Settings.Words.Growth
import MachineKit.Retain

/-! Materialize the intermediate fraction operands of the public
parameter computation before the following arithmetic comparison.
Each operation has fixed arity and is a separate charged action. -/
namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library MachineKit.Control
local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

abbrev PInput := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev PFrame := (ℕ × ℕ × Q × Q) × PInput
abbrev GammaFrame := (Q × Q) × PFrame
abbrev CandidateFrame := (Q × Q × Q × Q × Q) × PFrame

-- Two independent divisions have only fixed products as operands.
def pStart (x : PInput) : PFrame :=
  let A := 4+4*x.2.2.1
  let E := q x.2.2.2.1
  ((A,x.2.2.2.1,q 7 /q q x.2.2.2.2,(1,10000) /q (q A *q cube E)),x)
def pGamma (z : PFrame) : GammaFrame :=
  let M := q z.2.1
  let h := z.1.2.2.1
  ((M *q sq h /q q 4, M *q h /q q 2),z)
def pCandidates (z : GammaFrame) : CandidateFrame :=
  let f := z.2
  let h := f.1.2.2.1
  let mu := f.1.2.2.2
  let α := q f.1.1
  let M := q f.2.1
  let E := q f.1.2.1
  let N := q (dim f.2.1 f.2.2.1)
  let Q := q f.2.2.2.1
  ((mu /q q 2,
    z.1.1 /q (q 20 *q α *q sq h *q (N +q q 300 *q M)),
    mu /q (N +q q 300 *q M),
    z.1.2 /q (q 8 *q α *q h *q (q 3 *q M +q h *q (q 1300 *q M *q E))),
    (1,1000000) /q (q 4 +q q 4 *q Q)),f)
abbrev P4 := (Q × Q × Q × Q) × PFrame
abbrev P3 := (Q × Q × Q) × PFrame
abbrev P2 := (Q × Q) × PFrame
def pMin4 (z : CandidateFrame) : P4 :=
  ((z.1.1,z.1.2.1,z.1.2.2.1,lower z.1.2.2.2.1 z.1.2.2.2.2),z.2)
def pMin3 (z : P4) : P3 := ((z.1.1,z.1.2.1,lower z.1.2.2.1 z.1.2.2.2),z.2)
def pMin2 (z : P3) : P2 := ((z.1.1,lower z.1.2.1 z.1.2.2),z.2)
def pFinish (z : P2) : Param := (z.2.1.1,z.2.1.2.1,z.2.1.2.2.1,z.2.1.2.2.2,lower z.1.1 z.1.2)

def parameterOutput (x : PInput) := pFinish (pMin2 (pMin3 (pMin4 (pCandidates (pGamma (pStart x))))))

-- Sketch: Expanding the seven constant-size blocks recovers
-- precisely the original unreduced natural-fraction pairs.
theorem parameterOutput_eq (x : PInput) :
    parameterOutput x=parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by rfl

def parameterPlan : Algorithm parameterOutput :=
  ((((((Algorithm.act pStart).thenDo (Algorithm.act pGamma)).thenDo
    (Algorithm.act pCandidates)).thenDo (Algorithm.act pMin4)).thenDo
    (Algorithm.act pMin3)).thenDo (Algorithm.act pMin2)).map pFinish

theorem parameterPlan_cost (x : PInput) : parameterPlan.cost x=7 := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
noncomputable def parameterTree : InvariantProgram parameterPlan.kernel := .infer _
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
noncomputable def parameterCode := compile_invariant_region(parameterTree)

end BlockFlow.Impl.Settings.Words.Execution
