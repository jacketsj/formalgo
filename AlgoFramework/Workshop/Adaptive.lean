import Engine.AccessCompiler

namespace Workshop.Adaptive
open Engine.Access

def exchange : Request := fun _ i x => do
  let a ← read i
  let b ← read x
  write i b
  write x a
  return a

def redirect : Request := fun n i x => do
  let p ← read i
  if p < n then
    let old ← read p
    write p x
    return old
  else
    write i 0
    return p

def indirect : Request := fun _ i x => do
  write i x
  let j ← read i
  read j

derive_machine fast for spec exchange
derive_machine through for spec redirect
derive_machine follow for spec indirect

end Workshop.Adaptive
