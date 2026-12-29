import BlockFlow.MaxFlow.Bridge.WideSemantics
import BlockFlow.MaxFlow.Bridge.WideDensity
import BlockFlow.MaxFlow.Bridge.WordReliability

/-! # Charge and observe one fixed logarithmic-word machine

The interpreter loads the entire encoded input. Its frame
holds all the space used by the underlying run. Width,
clock and tape length are independent of the sampled bits.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed
open Engine Engine.Wide Engine.Independent Formalgo Formalgo.Lib.IR
open MachineKit.Control

variable {pc : Type} [Fintype pc] {p : Prog}
    (m : SmallProgram pc) {H K d : ℕ}

-- Sketch: Add the loader's complete word count before
-- applying the compiler constant. Monotonicity of halting
-- transports the result to the same public time on all paths.
theorem at_time
    (ht : ∀ x, HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic)
      x (H*total MachineKit.Wide.machine.plan.cost x))
    (x : VM.State) (L T s t : ℕ)
    (hcost : MachineKit.Wide.machine.plan.cost x ≤ T*(VM.fee K d L+2)+2)
    (hsize : (Code.encode (Value := ℕ) x).length ≤ s)
    (hb : H*(T*(VM.fee K d L+2)+2+s+1) ≤ t) :
    HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic) x t := by
  obtain ⟨state,h⟩ := ht x
  exact ⟨state,m.status_halted_mono _ h
    ((Nat.mul_le_mul_left H (Nat.add_le_add_right (Nat.add_le_add hcost hsize) 1)).trans hb)⟩

theorem run_bound
    {scale : ℕ} (hbits : ∀ x, m.wordBits x ≤ scale * TDMachine.logInputSize x)
    (hs : Solves m (tdWordRAM MachineKit.Portable.wordArithmetic)
      ⟨fun x y => y = MachineKit.Wide.simulate x⟩)
    (ht : ∀ x, HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic)
      x (H*total MachineKit.Wide.machine.plan.cost x))
    (ha : VM.Priced VM.binaryArithmetic K d)
    (P : Input) (a L M s z : ℕ)
    (htape : tapeLength P a ≤ (P.m+1)*L)
    (hsize : ∀ xs, inputMetric (smallInput p P a L ((P.m+1)*L) xs) ≤
        2^(M*(Pack.labelBits P+1)) ∧
      (Code.encode (Value := ℕ) (smallInput p P a L ((P.m+1)*L) xs)).length ≤ (P.m+1)*s)
    (hrep : ∀ xs : List (Fin 2), xs.length = tapeLength P a → SizedRun p P a L ((P.m+1)*L) xs)
    (hz : density L s K d H ≤ z) :
    Runs m p P a L ((P.m+1)*L) ((P.m+1)*z)
      ((m.width+scale*(M+1))*(Pack.labelBits P+1)) := by
  obtain ⟨htime,hlen,hbudget⟩ := density_bounds (m := P.m) hz
  let T := (P.m+1)*L
  let t := (P.m+1)*z
  have he (xs : List (Fin 2)) (hx : xs.length = tapeLength P a) :
      HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic)
        (smallInput p P a L T xs) t ∧
      observe m p P a L T t xs = Return.result P (output call (funded P a xs)) := by
    obtain ⟨ho,hc⟩ := (hrep xs hx).execute ha
    have hh := at_time m ht _ L T _ t hc (hsize xs).2 hbudget
    exact ⟨hh,observe_eq m p P a L T t xs hs hh ho⟩
  refine ⟨htape.trans htime,fun xs hx => ⟨(hsize xs).2.trans hlen,?_,(he xs hx).1,?_⟩,?_⟩
  · exact (WordMetric.wordSize_le m hbits _ (hsize xs).1).trans (selector_scale _ _ _ _)
  · intro o ho
    exact sound P a (2^reserve P a) xs o ((he xs hx).2.symm.trans ho)
  · refine le_trans ?_ (failure P a _ le_rfl)
    apply Law.probability_mono
    intro xs hx ho
    exact (he xs hx).2.symm.trans ho

end BlockFlow.MaxFlow.WordFlow.Installed
