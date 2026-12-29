import Engine.RationalHalfSum

/-! Entrywise specification independent of the source magnitude invariant. -/

namespace Engine.RationalWords.HalfSum

variable {n cap : Nat} (a b s c : Fin n → Words)

-- Sketch: Compose successful additions and divisions at each index.
theorem output_of_run
    (ha : ∀ i, Guard.run (cap,1,a i,b i) = Service.scalar (s i))
    (hd : ∀ i, Guard.run (cap,4,s i,two) = Service.scalar (c i)) :
    output (cap,n,List.ofFn a,List.ofFn b) = (1,List.ofFn c) := by
  have h := ZipFold.output_of_run s (fun _ => two) c hd
  rw [List.ofFn_const] at h
  change (ZipFold.output ((cap,n,4,List.replicate n two),
    (ZipFold.output ((cap,n,1,List.ofFn b),1,List.ofFn a)).2)).2 = _
  rw [ZipFold.output_of_run a b s ha]
  exact h

end Engine.RationalWords.HalfSum
