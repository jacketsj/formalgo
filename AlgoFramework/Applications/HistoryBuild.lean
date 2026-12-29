import Applications.History
import Engine.ProtocolCompiler

namespace History
open Engine

def exactValue : Provider Reply Unit := .stateless fun n => .event 1 ⟨n,le_rfl⟩
def capped : Provider Reply Nat where
  setup := .event 1 10
  serve n old := .event 1 (⟨min n old,min_le_left _ _⟩,n)

compile_object plain from correct using exactValue
compile_object limited from correct using capped

def twice : Method.Reduction Reply Reply := fun n => do
  let a ← Method.ask n
  let b ← Method.ask a.val
  return ⟨b.val,le_trans b.property a.property⟩

compile_object linked from (correct.link twice) using capped
end History
