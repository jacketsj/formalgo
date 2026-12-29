import Formalgo.Core.TDAlgorithm

/-! An execution halted at a certified time has the same output
as any other witnessed halting execution. This applies to every
TD machine, hence also to the compiled portable word RAM. -/
namespace Formalgo

namespace Program
variable {PC I O Memory : Type*} [Fintype PC] [Fintype O]

-- Sketch: The first halted instruction terminates the run
-- independently of its unused step allowance. A running
-- first instruction reduces the statement to the smaller run.
theorem halted_mono (p : Program PC I O) (m : Semantics I O Memory)
    {n k : ℕ} {x y : Program.State PC Memory} (h : p.run m n x=.halted y) (hkn : n≤ k) :
    p.run m k x=.halted y := by
  induction n generalizing k x with
  | zero => simp [Program.run] at h
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Program.run] at h ⊢
      cases hs : p.step m x with
      | halted z => simpa only [hs] using h
      | running z =>
        simp only [hs] at h ⊢
        exact ih h (Nat.le_of_succ_le_succ hkn)

-- Sketch: The status map preserves both running and completed
-- constructors. Use the underlying halted-run theorem.
theorem halted_map_mono {Z : Type*} (p : Program PC I O) (m : Semantics I O Memory)
    (f : Program.State PC Memory → Z) {n k : ℕ} {x : Program.State PC Memory} {y : Z}
    (h : (p.run m n x).map f=.halted y) (hkn : n≤ k) : (p.run m k x).map f=.halted y := by
  cases hs : p.run m n x with
  | running z => simp [hs,Status.map] at h
  | halted z =>
    rw [halted_mono p m hs hkn,←hs]
    exact h
end Program

namespace TDAlgorithm
variable {Instruction Memory Address Value : ℕ → Type*} {PC Input Output : Type*} [Fintype PC]
  [∀ w, TapeMemory (Memory w) (Address w) (Value w)]
  [∀ w, NatCast (Address w)] [∀ w, DecidableEq (Address w)]
  [∀ w, Inhabited (Value w)] [∀ w, Code ℕ (Value w)] [∀ w, Code Input (Value w)]
  [∀ w, Code Output (Value w)]
variable (algorithm : TDAlgorithm Instruction PC Input Output) (machine : TDMachine Instruction Memory)

-- Sketch: The input determines the word size independently
-- of the step allowance. Both statuses are the same mapped
-- ordinary program run at that selected size.
theorem status_halted_mono {x : Input} {n k : ℕ} {s : Σ w, Program.State PC (Memory w)}
    (h : (Runnable.run algorithm machine).status x n=.halted s) (hn : n≤ k) :
    (Runnable.run algorithm machine).status x k=.halted s := by
  let w := algorithm.wordSize x
  let p := algorithm.atWordSize machine w le_sup_left
  change (p.program.run (machine.semantics w) n ⟨p.program.init, TapeMemory.init (p.tapeCoding.encode (w,x))⟩).map (fun z=>⟨w,z⟩)=.halted s at h
  change (p.program.run (machine.semantics w) k ⟨p.program.init, TapeMemory.init (p.tapeCoding.encode (w,x))⟩).map (fun z=>⟨w,z⟩)=.halted s
  exact Program.halted_map_mono p.program (machine.semantics w) _ h hn

/-- At the certified time the actual execution is halted with
the witnessed output. The state itself is the same whichever
halting allowance was used. -/
-- Sketch: Compare the witness's halting time with the supplied
-- allowance. Monotonicity transports the earlier halted state
-- to the later time, and constructor injectivity identifies it.
theorem output_at_time {x : Input} {y : Output} {t : ℕ}
    (hout : Outputs algorithm machine x y) (ht : HaltsWithin algorithm machine x t) :
    ∃ state, (Runnable.run algorithm machine).status x t=.halted state ∧
      (Runnable.run algorithm machine).output state=y := by
  obtain ⟨j,s,hs,hy⟩ := hout
  obtain ⟨u,hu⟩ := ht
  rcases le_total j t with h|h
  · exact ⟨s,status_halted_mono algorithm machine hs h,hy⟩
  · have h' := status_halted_mono algorithm machine hu h
    rw [hs] at h'
    obtain rfl := Status.halted.inj h'
    exact ⟨s,hu,hy⟩

end TDAlgorithm
end Formalgo
