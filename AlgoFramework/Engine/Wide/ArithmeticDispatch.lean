import Engine.Wide.ArithmeticBase
import MachineKit.VerifiedRegionWork

/-! # Verified operation dispatch

Each operation is a separately verified region. The scalar probes
choose one actual branch, so the meter charges only the selected
arithmetic call and its fixed framing actions. The final width
clamp is applied to every branch, including copying and equality.
-/
namespace Engine.Wide.VM

open Engine MachineKit.Control

def literalReply (x : Args) : Reply := withFlag (Bank.encodeScalar (literalArgs x))
def operandReply (f : Bits.Pair → List Nat) (x : Args) : Reply := withFlag (f (arithmeticPair x))
def equalityReply (x : Args) : Reply := equalReply (arithmeticPair x)
def copyReply (x : Args) : Reply := (x.2.2.2.2,0)

noncomputable def arithmeticPairRegion : VerifiedRegion arithmeticPair := verified_action(arithmeticPair)
noncomputable def literalArgsRegion : VerifiedRegion literalArgs := verified_moving_action(literalArgs)
noncomputable def withFlagRegion : VerifiedRegion withFlag := verified_action(withFlag)
noncomputable def copyRegion : VerifiedRegion copyReply := verified_moving_action(copyReply)

noncomputable def literalRegion : VerifiedRegion literalReply :=
  (literalArgsRegion.thenDo Bank.encodeRegion).thenDo withFlagRegion
noncomputable def operandRegion {f : Bits.Pair → List Nat} (a : VerifiedRegion f) :
    VerifiedRegion (operandReply f) := (arithmeticPairRegion.thenDo a).thenDo withFlagRegion
noncomputable def equalityRegion : VerifiedRegion equalityReply := arithmeticPairRegion.thenDo equalRegion

noncomputable def probe0 := compile_checked_probe(fun x : Args => x.1=0)
noncomputable def probe1 := compile_checked_probe(fun x : Args => x.1=1)
noncomputable def probe2 := compile_checked_probe(fun x : Args => x.1=2)
noncomputable def probe3 := compile_checked_probe(fun x : Args => x.1=3)
noncomputable def probe4 := compile_checked_probe(fun x : Args => x.1=4)
noncomputable def probe5 := compile_checked_probe(fun x : Args => x.1=5)
noncomputable def probe11 := compile_checked_probe(fun x : Args => x.1=11)

def rawDispatch (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) (x : Args) : Reply :=
  if x.1=0 then literalReply x
  else if x.1=1 then operandReply Bits.add x
  else if x.1=2 then operandReply Bits.sub x
  else if x.1=3 then operandReply mul.out x
  else if x.1=4 then operandReply div.out x
  else if x.1=5 then operandReply Bits.less x
  else if x.1=11 then equalityReply x
  else copyReply x

noncomputable def dispatchRegion (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) :
    VerifiedRegion (rawDispatch mul div) :=
  VerifiedRegion.branch (fun x : Args => x.1=0) probe0 literalRegion
    (VerifiedRegion.branch (fun x : Args => x.1=1) probe1 (operandRegion Bits.addRegion)
      (VerifiedRegion.branch (fun x : Args => x.1=2) probe2 (operandRegion Bits.subRegion)
        (VerifiedRegion.branch (fun x : Args => x.1=3) probe3 (operandRegion mul.code)
          (VerifiedRegion.branch (fun x : Args => x.1=4) probe4 (operandRegion div.code)
            (VerifiedRegion.branch (fun x : Args => x.1=5) probe5 (operandRegion Bits.lessRegion)
              (VerifiedRegion.branch (fun x : Args => x.1=11) probe11 equalityRegion copyRegion))))))

def preserveWidth (x : Args) : Args × Nat := (x,x.2.2.1)

noncomputable def preserveWidthRegion : VerifiedRegion preserveWidth := verified_action(preserveWidth)

def dispatch (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) (x : Args) : Reply :=
  clamp (rawDispatch mul div x,x.2.2.1)

noncomputable def code (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) :
    VerifiedRegion (dispatch mul div) :=
  (preserveWidthRegion.thenDo ((dispatchRegion mul div).first Nat)).thenDo clampRegion

theorem dispatch_safe (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) (x : Args) :
    ∀ v∈(dispatch mul div x).1,v ≤ 1 := clamp_safe _

theorem dispatch_width (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) (x : Args) :
    (dispatch mul div x).1.length=x.2.2.1 := clamp_length _

theorem dispatch_flag (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) (x : Args) :
    (dispatch mul div x).2 ≤ 1 := clamp_flag _

theorem literal_region_work (x : Args) : literalRegion.plan.cost x=3*x.2.2.1+9 := by
  simp [literalRegion,literalArgsRegion,withFlagRegion,literalArgs,Bank.encode_region_work]
  omega

theorem operand_region_work {f : Bits.Pair → List Nat} (a : VerifiedRegion f) (x : Args) :
    (operandRegion a).plan.cost x=1+a.plan.cost (arithmeticPair x)+1 := by
  simp [operandRegion,arithmeticPairRegion,withFlagRegion]

theorem equality_region_work (x : Args) :
    equalityRegion.plan.cost x=2*x.2.2.2.1.length+7 := by
  simp [equalityRegion,arithmeticPairRegion,equalRegion,arithmeticPair,equalWork]
  omega

theorem copy_region_work (x : Args) : copyRegion.plan.cost x=1 := rfl

theorem dispatch_work (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·)) (x : Args) :
    (code mul div).plan.cost x=1+(dispatchRegion mul div).plan.cost x+(3*x.2.2.1+5) := by
  simp [code,preserveWidthRegion,preserveWidth,clampRegion,clampWork]

end Engine.Wide.VM
