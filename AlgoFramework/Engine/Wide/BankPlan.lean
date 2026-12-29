import Engine.Wide.Bits
import Engine.Coordinates
import Engine.PlanAllocation
import Engine.RetainedFold
import MachineKit.VerifiedRegion
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Flat fixed-stride binary word storage

A bank holds N words of L binary cells in one contiguous owned
array. A read gathers exactly one word and returns the retained bank.
A write traverses one word's reserved cells in place. The plan does
not materialize a copy of the other words. Allocation of a fresh
zero bank pays for every allocated cell.
-/
namespace Engine.Wide.Bank

open Engine MachineKit.Control

/-- Representation of a logical bank indexed by its natural address. -/
def Rep (L N : Nat) (f : Nat → Nat) (xs : List Nat) : Prop :=
  xs.length=N*L ∧ ∀ i, i < N → (xs.drop (i*L)).take L = Bits.encode L (f i)

abbrev ReadInput := Nat × Nat × List Nat
abbrev ReadOutput := List Nat × List Nat
abbrev WriteInput := Nat × Nat × List Nat × List Nat
abbrev ZeroInput := Nat × Nat

def readCell (x : ReadInput) (j : Nat) := Coordinates.read x.2.2 (x.2.1*x.1+j)

def read (x : ReadInput) : ReadOutput := (Coordinates.tabulate x.1 (readCell x),x.2.2)

def readPlan : Algorithm read :=
  (Algorithm.fillRows (fun x : ReadInput => x.1) readCell).map (fun z => (z.2,z.1.2.2))
def readWork (x : ReadInput) := 3*x.1+5

theorem read_cost (x : ReadInput) : readPlan.cost x=readWork x := by
  change x.1+1+(2*x.1+3)+1=_
  unfold readWork
  omega

instance : Growth readWork := by unfold readWork; infer_instance

abbrev WriteHeader := Nat × List Nat

def writeCell (p : WriteHeader) (xs : List Nat) (j : Nat) :=
  xs.set (p.1+j) (Coordinates.read p.2 j)

def writePrepare (x : WriteInput) : Nat × WriteHeader × List Nat :=
  (x.1,(x.2.1*x.1,x.2.2.1),x.2.2.2)

def write (x : WriteInput) : List Nat :=
  (List.range x.1).foldl (writeCell (x.2.1*x.1,x.2.2.1)) x.2.2.2

def writePlan : Algorithm write := (Algorithm.rangeFoldWith writeCell).prepare writePrepare
def writeWork (x : WriteInput) := 2*x.1+5

theorem write_cost (x : WriteInput) : writePlan.cost x=writeWork x := by
  change 1+(2*x.1+3+1)=_
  unfold writeWork
  omega

instance : Growth writeWork := by unfold writeWork; infer_instance

/-- The order of the scalar dimensions agrees with read/write:
word width first, then the number of represented words. -/
def zero (x : ZeroInput) : List Nat := List.replicate (x.1*x.2) 0

def zeroPlan : Algorithm zero := Algorithm.replicateNat (fun x : ZeroInput => x.1*x.2) (fun _ => 0)
def zeroWork (x : ZeroInput) := x.1*x.2+2

theorem zero_cost (x : ZeroInput) : zeroPlan.cost x=zeroWork x := by
  change x.1*x.2+1+1=_
  unfold zeroWork
  omega

instance : Growth zeroWork := by unfold zeroWork; infer_instance

noncomputable def readTree : InvariantProgram readPlan.kernel := .infer _
noncomputable def writeTree : InvariantProgram writePlan.kernel := .infer _
noncomputable def zeroTree : InvariantProgram zeroPlan.kernel := .infer _

-- Each plan is lowered by the existing typed region compiler.
noncomputable def readCode := compile_invariant_region(readTree)
noncomputable def writeCode := compile_invariant_region(writeTree)
noncomputable def zeroCode := compile_invariant_region(zeroTree)

noncomputable def readRegion : VerifiedRegion read :=
  VerifiedRegion.ofBound readPlan readCode readWork (fun x => (read_cost x).le)

noncomputable def writeRegion : VerifiedRegion write :=
  VerifiedRegion.ofBound writePlan writeCode writeWork (fun x => (write_cost x).le)

noncomputable def zeroRegion : VerifiedRegion zero :=
  VerifiedRegion.ofBound zeroPlan zeroCode zeroWork (fun x => (zero_cost x).le)

build_word readCompiled from (Mobile.certificate readCode (readPlan.correct.bound (fun x => (read_cost x).le)))
build_word writeCompiled from (Mobile.certificate writeCode (writePlan.correct.bound (fun x => (write_cost x).le)))
build_word zeroCompiled from (Mobile.certificate zeroCode (zeroPlan.correct.bound (fun x => (zero_cost x).le)))

end Engine.Wide.Bank
