import Engine.Overwrite

/-! Simultaneous updates of a vector inside a larger state. Each new
coordinate can read the complete old state. Which temporary values stay
live is internal to the plan. -/
namespace Engine

variable {S T : Type}

/-- Give a subroutine an initialized scratch vector, then forget only
that vector. Its charge includes the allocation and all calls in the body. -/
def Algorithm.withScratch (len init : S → Nat)
    {f : S × List Nat → T × List Nat} (body : Algorithm f) :
    Algorithm (fun s => (f (s, List.replicate (len s) (init s))).1) where
  kernel := Kernel.localArray len init body.kernel
  cost s := len s + 1 + body.cost (s, List.replicate (len s) (init s))
  correct := by
    intro s
    apply Kernel.Meets.localArray
    exact (body.correct _).weaken (fun _ h => congrArg Prod.fst h) le_rfl

/-- Compute an arbitrary new value at every old index. Changes affecting
one index are invisible to the evaluation of every other index. -/
def Focus.rebuild (dst : Focus S (List Nat)) (entry : S → Nat → Nat)
    (inner : Algorithm (fun z : S × Nat => entry z.1 z.2)) :
    Algorithm (fun s => dst.put s ((List.range (dst.get s).length).map (entry s))) := by
  let n (s : S) := (dst.get s).length
  let fill := Algorithm.fillEntries n entry inner
  let both := fill.thenDo dst.overwrite
  let run := Algorithm.withScratch n (fun _ => 0) both
  refine run.congr ?_
  intro s
  let ys := (List.range (n s)).foldl (fun xs i => xs.set i (entry s i))
    (List.replicate (n s) 0)
  change dst.put s ((List.range (n s)).map fun i => (ys[i]?).getD 0) =
    dst.put s ((List.range (n s)).map (entry s))
  have hy : ys = (List.range (n s)).map (entry s) := by
    unfold ys
    rw [Kernel.fold_range_set _ _ _ (by simp)]
    simp
  rw [hy, Focus.copy_eq (by simp)]

end Engine
