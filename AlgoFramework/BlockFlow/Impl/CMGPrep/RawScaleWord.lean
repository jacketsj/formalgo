import BlockFlow.Impl.CMGPrep.RationalRawBound
import Engine.RationalRegistersFixed
import Engine.RationalRegistersExact

/-! The physical raw-flow scale is a two-instruction guarded
rational tape, evaluated once before any edge is visited.
Its canonical numerator and denominator determine the
shared integer grid of all subsequent matching amounts. -/

namespace BlockFlow.Impl.CMGPrep.RawScaleWord

open Engine Engine.RationalWords MachineKit.Control BlockFlow.Gen

abbrev Input := Nat × Words

def cap (x : Input) : Nat := x.1

def reg (x : Input) (i : Nat) : Words :=
  if i = 0 then x.2 else if i = 1 then ((12,0),1) else if i = 2 then ((1,0),1) else zero

def instruction (i : Nat) : Registers.Instruction := if i = 0 then (3,3,1,0) else (4,4,2,3)

def output (x : Input) : Registers.Input := Registers.output (Registers.Fixed.seed cap 2 5 instruction reg x)

def plan : Algorithm output := Registers.Fixed.program cap 2 5 instruction reg

def work (x : Input) : Nat := Registers.Fixed.charge cap 2 5 x

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := Registers.Fixed.program_solves cap 2 5 instruction reg

def scale (x : Registers.Input) : Nat × Words := (x.2.1,Coordinates.read x.2.2 4)

-- Sketch: Literal twelve and one, followed by one product
-- and one quotient, produce exactly the represented raw scale.
theorem scale_exact (C : Nat) (φ : ℚ)
    (hφ : Guard.within C (encode φ)) (h12 : Guard.within C (encode (12:ℚ)))
    (h1 : Guard.within C (encode (1:ℚ))) (hden : Guard.within C (encode (12*φ)))
    (hs : Guard.within C (encode (rawScale φ))) :
    scale (output (C,encode φ)) = (1,encode (rawScale φ)) := by
  let p : Registers.Param := (C,2,(List.range 2).map instruction)
  let rs : List ℚ := [φ,12,1,0,0]
  have hseed : Registers.Fixed.seed cap 2 5 instruction reg (C,encode φ) = (p,1,rs.map encode) := by
    simp [Registers.Fixed.seed,cap,reg,rs,p,List.range_succ]
    exact ⟨rfl,rfl,rfl⟩
  have hs' : Guard.within C (encode (φ⁻¹ * 12⁻¹)) := by simpa [rawScale] using hs
  have hfits : ∀ i < p.2.1, Registers.StepFits p (Registers.partialRegs p rs i) i := by
    intro i hi
    change i < 2 at hi
    interval_cases i <;> constructor <;> simp [Registers.instruction,Registers.partialRegs,Registers.ratStep,
      Registers.operation,p,rs,instruction,Coordinates.read,List.range_succ,rawScale] <;> first | exact hφ | exact h12 | exact h1 | exact hden | exact hs'
  unfold output
  rw [hseed,Registers.output_exact p rs hfits]
  simp [scale,Registers.partialRegs,Registers.ratStep,Registers.instruction,Registers.operation,Coordinates.read,p,rs,instruction,List.range_succ,rawScale]

instance : Growth work := by unfold work Registers.Fixed.charge cap Guard.work Guard.cap; dsimp only; infer_instance
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel := Registers.Fixed.tree cap 2 5 instruction reg

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGPrep.RawScaleWord
