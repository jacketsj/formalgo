import Engine.RationalMaxQuotient

/-! Aligned quotients including a negative left value and a zero maximum. -/

namespace Engine.RationalWords.MaxQuotient

variable {n : Nat} (C : Nat) (q : ℚ) (a b : Fin n → ℚ)

def input : Input :=
  (C,encode q,n,List.ofFn (fun i => (1,encode (a i))),List.ofFn (fun i => (1,encode (b i))))

def denominator (i : Fin n) := max |a i| (b i)

theorem rows_eq :
    (List.range n).map (row (input C q a b)) = List.ofFn (encode ∘ denominator a b) := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hn : i < n := by simpa using hi
    simp [row,input,Coordinates.read,hn,larger_encode,denominator]

def value (i : Fin n) := q / denominator a b i

-- Sketch: The fixed-width comparison picks an existing reduced
-- operand. Each successful division therefore stores a reduced result.
theorem exact_output (hq : Guard.within C (encode q))
    (hd : ∀ i, Guard.within C (encode (denominator a b i)))
    (hv : ∀ i, Guard.within C (encode (value q a b i))) :
    output (input C q a b) = (1,List.ofFn (encode ∘ value q a b)) := by
  have he (i : Fin n) :
      Guard.run (C,4,encode q,encode (denominator a b i)) =
        Service.scalar (encode (value q a b i)) := by
    have hh : Service.reply (4,encode q,encode (denominator a b i)) =
        Service.scalar (encode (value q a b i)) := by simp [Service.reply,value,div_encode]
    refine (Guard.run_exact (x := (C,4,encode q,encode (denominator a b i)))
      hq (hd i) ?_).trans hh
    rw [hh]
    exact hv i
  have ho := ZipFold.output_of_run (fun _ => encode q) (encode ∘ denominator a b)
    (encode ∘ value q a b) (cap := C) (tag := 4) he
  rw [List.ofFn_const] at ho
  change (ZipFold.output ((C,n,4,(List.range n).map (row (input C q a b))),
    1,List.replicate n (encode q))).2 = _
  rw [rows_eq]
  exact ho

end Engine.RationalWords.MaxQuotient
