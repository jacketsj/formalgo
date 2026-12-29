import Engine.NativeRealProgram.Basic

/-! Initialization by explicitly charged literal instructions.
A table can be reset between successive calls using the same program,
even when its initial contents are arbitrary.
-/
namespace Engine.NativeReal.RegisterProgram

variable {N : Nat}

def literalProgram (xs : List (Fin N × ℝ)) : Program N :=
  xs.map (fun p => Step.literal p.1 p.2)

theorem literalProgram_frame (xs : List (Fin N × ℝ)) (reg : Fin N → ℝ) (a : Fin N)
    (h : ∀ p ∈ xs, a ≠ p.1) : run (literalProgram xs) reg a = reg a := by
  induction xs generalizing reg with
  | nil => rfl
  | cons p ps ih =>
    change run (literalProgram ps) ((Step.literal p.1 p.2).run reg) a = _
    rw [ih _ (fun q hq => h q (List.mem_cons_of_mem p hq))]
    exact Function.update_of_ne (h p (by simp)) _ _

theorem literalProgram_value (xs : List (Fin N × ℝ)) (reg : Fin N → ℝ)
    (a : Fin N) (z : ℝ) (hm : (a,z) ∈ xs)
    (h : ∀ p ∈ xs, p.1 = a → p.2 = z) :
    run (literalProgram xs) reg a = z := by
  induction xs generalizing reg with
  | nil => simp at hm
  | cons p ps ih =>
    change run (literalProgram ps) ((Step.literal p.1 p.2).run reg) a = _
    by_cases htail : (a,z) ∈ ps
    · apply ih _ htail
      exact fun q hq => h q (List.mem_cons_of_mem p hq)
    · have he : (a,z) = p := (List.mem_cons.mp hm).resolve_right htail
      subst p
      rw [literalProgram_frame]
      · simp [Step.run,Step.target,Step.value]
      · intro q hq he
        have hz := h q (List.mem_cons_of_mem _ hq) he.symm
        have hpair : q = (a,z) := Prod.ext he.symm hz
        exact htail (hpair ▸ hq)

def fill {n : Nat} (addr : Fin n → Fin N) (v : Fin n → ℝ) : Program N :=
  literalProgram (List.ofFn (fun i => (addr i,v i)))

theorem fill_length {n : Nat} (addr : Fin n → Fin N) (v : Fin n → ℝ) :
    (fill addr v).length = n := by simp [fill,literalProgram]

theorem fill_exact {n : Nat} (addr : Fin n → Fin N) (v : Fin n → ℝ)
    (hi : Function.Injective addr) (reg : Fin N → ℝ) (i : Fin n) :
    run (fill addr v) reg (addr i) = v i := by
  apply literalProgram_value
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro p hp he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    have hj : j = i := hi he
    subst j
    rfl

theorem fill_frame {n : Nat} (addr : Fin n → Fin N) (v : Fin n → ℝ)
    (reg : Fin N → ℝ) (a : Fin N) (h : ∀ i, a ≠ addr i) :
    run (fill addr v) reg a = reg a := by
  apply literalProgram_frame
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact h i

end Engine.NativeReal.RegisterProgram
