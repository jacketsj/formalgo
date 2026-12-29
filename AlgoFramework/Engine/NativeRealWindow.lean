import Engine.NativeRealLocal

/-! # Inline a smaller register program into a larger bank

The prefix can be reused between calls. A caller keeps persistent
state in the remaining registers, which are physically untouched. -/
namespace Engine.NativeReal.LocalCode

variable {n m : ℕ} {k : ℕ} {p : Block}

def prefixBank (h : n ≤ m) (s : Bank m) : Bank n := fun i => s (i.castLE h)

def replacePrefix (s : Bank m) (t : Bank n) : Bank m :=
  fun i => if hi : i.val < n then t ⟨i.val,hi⟩ else s i

-- Sketch: both banks have the same base. The inner frame
-- preserves the suffix and every cell outside the caller.
theorem Runs.widen {s : Bank m} {t : Bank n} (h : n ≤ m)
    (hr : Runs p (prefixBank h s) t k) :
    Runs p s (replacePrefix s t) k := by
  intro r u hu
  obtain ⟨v,hv,ht,hf⟩ := hr r u (fun i => hu (i.castLE h))
  refine ⟨v,hv,?_,hf.mono ?_⟩
  · intro i
    unfold replacePrefix
    split
    next hi => exact ht ⟨i.val,hi⟩
    next hi =>
      refine (hf _ ?_).trans (hu i)
      change ¬ (r ≤ r+i.val ∧ r+i.val < r+n)
      omega
  · intro i hi
    change r ≤ i ∧ i < r+n at hi
    change r ≤ i ∧ i < r+m
    omega

end Engine.NativeReal.LocalCode
