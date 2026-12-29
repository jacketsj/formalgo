import Engine.WalkFacts

namespace Engine.Access.Offline

def beginRequest : Request := fun _ i x => do
  let flag ← read 0
  if flag = 0 then
    if x = 0 then pure i
    else if i = 0 then pure 0
    else do
      write i x
      pure 0
  else pure 0

def endRequest : Request := fun _ i x =>
  if x = 0 then do
    write 0 1
    pure i
  else read x

def program (f : Request) : Traversal := ⟨beginRequest, f, endRequest⟩

end Engine.Access.Offline
