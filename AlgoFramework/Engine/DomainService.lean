import Engine.DomainTraversal
import Engine.ServiceKernel

/-! Recoding a batch preserves the closed service when its initial
private state and final replies use the corresponding encodings. -/

namespace Engine.Kernel.Recode

variable {S T I J O P : Type}
  {p : Kernel (S × I) (S × O)} {q : Kernel (T × J) (T × P)}

/-- Transport a closed service through a recoding of its batch. -/
theorem viaServe (state : Domain S T) (input : Domain (List I) (List J))
    (output : Domain (List O) (List P)) (start : S)
    (body : Recode (fun x => (input.encode x.1, state.encode x.2))
      (fun y => (output.encode y.1, state.encode y.2)) p.batch q.batch) :
    Recode input.encode output.encode (p.serve start) (q.serve (state.encode start)) := by
  have prepare := action input.encode
    (fun x : List I × S => (input.encode x.1, state.encode x.2))
    (fun xs => (xs, start)) (fun xs => (xs, state.encode start)) (fun _ => rfl)
  have finish := action
    (fun y : List O × S => (output.encode y.1, state.encode y.2))
    output.encode Prod.fst Prod.fst (fun _ => rfl)
  exact (prepare.thenDo body).thenDo finish

end Engine.Kernel.Recode

