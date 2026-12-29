import CompilerLab.ScalarRAM
import CompilerLab.Accuracy
import CompilerLab.Sparse
import CompilerLab.Replay
import CompilerLab.Retry
import CompilerLab.Sample
import CompilerLab.Work
open CompilerLab Formalgo
example : (realRAM [.add, .mul]).semantics.SolvableWithin
    (scalarSpec energy (Arith.eval (V := ℝ))) (fun _ => 8) := scalarReal_correct energy
example : (integerRAM [.add, .mul]).semantics.SolvableWithin
    (scalarSpec dot (Arith.eval (V := ℤ))) (fun _ => 4) := scalarInteger_correct dot
#print axioms Word.linear
#print axioms Sparse.linear_dot
#print axioms scalarInteger_correct
#print axioms scalarReal_correct
#print axioms ApproxEval.sound
#print axioms Coin.replay
#print axioms Coin.failure_retry
#print axioms Coin.expectedCost_retry_succ
#print axioms Coin.sampleBelow_probability
#print axioms Job.Refines.batch_spec
#print axioms Job.loop_spec
open CompilerLab.Word Formalgo.Lib.IR
example : target dot = [.less, .add, .sub, .mul] := by
  let code := compileNat (compileBlock (NatStream.prog (lower dot)))
  have hm : uses .mul code = true := by decide +kernel
  have hd : uses .div code = false := by decide +kernel
  change operations code = _
  simp [operations, hm, hd]
example : target (.app .add .left .right) = [.less, .add, .sub] := by
  let code := compileNat (compileBlock (NatStream.prog (lower (.app .add .left .right))))
  have hm : uses .mul code = false := by decide +kernel
  have hd : uses .div code = false := by decide +kernel
  change operations code = _
  simp [operations, hm, hd]
