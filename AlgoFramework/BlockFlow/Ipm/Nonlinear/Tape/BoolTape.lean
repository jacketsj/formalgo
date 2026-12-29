import BlockFlow.Ipm.Nonlinear.Tape.Solve
import BlockFlow.Ipm.Nonlinear.Tape.Backend

/-! # Uniform Boolean tapes and their machine bit encoding

The Bool and Fin 2 versions of the finite independent tape law
agree after pointwise conversion. The raw numerical input uses
the natural encoding of the bits, exactly as in binary replay.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine Engine.Independent BlockFlow.Gen BinaryReplay

theorem uniform_tape_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (N : ℕ) :
    (tapePMF (Law.uniform A) N).map (List.map e) = tapePMF (Law.uniform B) N := by
  induction N with
  | zero => simp [tapePMF, PMF.pure_map]
  | succ N ih =>
      rw [tapePMF, PMF.map_bind, tapePMF, ← uniform_lawPMF, ← uniform_lawPMF,
        ← uniform_equiv e, PMF.bind_map]
      congr 1
      funext a
      rw [PMF.map_comp]
      have he : List.map e ∘ List.cons a = List.cons (e a) ∘ List.map e := by
        funext xs
        rfl
      rw [he, ← PMF.map_comp, ih]
      rfl

def boolWord (b : Bool) : ℕ := (finTwoEquiv.symm b).val

theorem boolWord_eq (b : Bool) : boolWord b = b.toNat := by cases b <;> rfl

variable {I : BlockInstance}

/-- Uniform Booleans encoded as the machine's natural tape cells
produce exactly the successful-result law of capped saddle retries. -/
theorem callM_boolLaw {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (k t N : ℕ) (h : allowance c k t ≤ N) :
    (tapePMF (Law.uniform Bool) N).map
      (fun xs => (run (xs.map boolWord) (callM c k t) 0).1) = Cap.attemptLaw c k t := by
  rw [← callM_tapeLaw c k t N h, ← uniform_tape_equiv finTwoEquiv.symm N, PMF.map_comp]
  congr 1
  funext xs
  simp only [Function.comp_def, List.map_map]
  rfl

theorem solveTape_boolLaw (d : Problem I) (a N : ℕ) (h : totalBudget d a ≤ N) :
    (tapePMF (Law.uniform Bool) N).map (fun xs => (solveTape d a (xs.map boolWord) 0).1) =
      solveLaw d a := by
  rw [← solveTape_law d a N h, ← uniform_tape_equiv finTwoEquiv.symm N, PMF.map_comp]
  congr 1
  funext xs
  simp only [Function.comp_def, List.map_map]
  rfl

theorem solveTape_boolAlmost (d : Problem I) (a N : ℕ)
    (h : totalBudget d a ≤ N) :
    Almost (tapePMF (Law.uniform Bool) N)
      (fun xs => (solveTape d a (xs.map boolWord) 0).1 ≠ none)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  have hf := solveLaw_failure d a
  rw [← solveTape_boolLaw d a N h, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hf
  simpa [Almost, Set.preimage] using hf

end BlockFlow.Ipm.Nonlinear.Tape
