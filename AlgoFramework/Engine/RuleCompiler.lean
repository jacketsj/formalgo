import Engine.RuleQuote
import Engine.RuleSpec

namespace Engine.RuleQuote
open Lean Access

@[machine_frontend Engine.Rule.spec]
def compileRule : MachineKit.Frontend := fun s => do
  let f := s.appArg!
  let (t,h) ← reflect f false
  return mkApp3 (mkConst ``ruleCompiled) f t h

@[machine_frontend Engine.Sweep.spec]
def compileSweep : MachineKit.Frontend := fun s => do
  let f := s.appArg!
  let (b,hb) ← reflectRequest (mkConst ``Offline.beginRequest)
  let (t,ht) ← reflect f true
  let (e,he) ← reflectRequest (mkConst ``Offline.endRequest)
  return mkApp7 (mkConst ``sweepCompiled) f b t e hb ht he

end Engine.RuleQuote
