import Engine.Automatic

namespace Workshop.Implicit
open Engine

derive_machine sums for Table.spec ([] : List ℕ) (fun _ x xs => x :: xs)
  (fun xs => (xs.map (fun x => x*x)).sum)

derive_machine folded for Table.spec ([] : List (ℕ × ℕ)) (fun i x xs => (i,x) :: xs)
  (List.foldr (fun p old => if old < p.1 then p.2 + old + p.1 else old) 0)

def sample := Table.spec ([] : List ℕ) (fun _ x xs => x :: xs)
  (fun xs => (xs.map (fun x => x*x)).sum)

derive_machine named for sample

end Workshop.Implicit
