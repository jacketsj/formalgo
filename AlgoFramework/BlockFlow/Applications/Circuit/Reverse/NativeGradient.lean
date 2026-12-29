import BlockFlow.Applications.Circuit.Reverse.NativeForward
import BlockFlow.Applications.Circuit.Reverse.NativeBackward
import BlockFlow.Applications.Circuit.Reverse.Gradient
import Engine.NativeRealProgram.Initialize

/-! A complete reusable register program for the circuit value/gradient
service. The adjoint and gradient arrays are explicitly reset on each
invocation. Its forward table is retained for the reverse pass.
-/
namespace BlockFlow.Applications.Circuit.Reverse.Native
open Engine.NativeReal.RegisterProgram
open BlockFlow.Spec

variable {J N : Nat}

def seedAdj (c : Circuit J) : Fin c.size → ℝ :=
  fun i => if i = c.out then 1 else 0

def gradientProgram (c : Circuit J) (input : Fin J → Fin N)
    (slot : Slot J c.size → Fin N) : Program N :=
  forwardProgram c.dag input (slot ∘ Slot.val) ++
  fill (slot ∘ Slot.adj) (seedAdj c) ++
  fill (slot ∘ Slot.grad) (fun _ => 0) ++
  reverseProgram c.dag slot

theorem gradient_length (c : Circuit J) (input : Fin J → Fin N)
    (slot : Slot J c.size → Fin N) :
    (gradientProgram c input slot).length ≤ 7*c.size+J := by
  simp only [gradientProgram,List.length_append,forward_length,fill_length]
  have h := reverse_length c.dag slot
  omega

/-- The generated program is valid even if all non-input cells
contain arbitrary old values from previous service invocations. -/
theorem gradient_exact (c : Circuit J) (input : Fin J → Fin N)
    (slot : Slot J c.size → Fin N) (hi : Function.Injective slot)
    (hd : ∀ j i, input j ≠ slot (.val i))
    (x : Fin J → ℝ) (reg : Fin N → ℝ) (hx : ∀ j, reg (input j) = x j) :
    let u := run (gradientProgram c input slot) reg
    let y := evalExact (valueGradientM c id x)
    u (slot (.val c.out)) = y.1 ∧ ∀ j : Fin J, u (slot (.grad j)) = y.2[j.val] := by
  let f := run (forwardProgram c.dag input (slot ∘ Slot.val)) reg
  let a := run (fill (slot ∘ Slot.adj) (seedAdj c)) f
  let b := run (fill (slot ∘ Slot.grad) (fun _ => 0)) a
  have hva : ∀ i : Fin c.size, f (slot (.val i)) = (c.dag.values x)[i.val] :=
    (forward_exact c.dag input (slot ∘ Slot.val) reg x hx hd
      (fun i j h => by simpa using hi h)).1
  have hvb : ∀ i : Fin c.size, b (slot (.val i)) = (c.dag.values x)[i.val] := by
    intro i
    change run (fill (slot ∘ Slot.grad) (fun _ => 0)) a (slot (.val i)) = _
    rw [fill_frame _ _ _ _ (fun j h => by cases hi h)]
    change run (fill (slot ∘ Slot.adj) (seedAdj c)) f (slot (.val i)) = _
    rw [fill_frame _ _ _ _ (fun j h => by cases hi h)]
    exact hva i
  have hab : ∀ i : Fin c.size, b (slot (.adj i)) =
      ((Vector.replicate c.size (0 : ℝ)).set c.out.val 1)[i.val] := by
    intro i
    change run (fill (slot ∘ Slot.grad) (fun _ => 0)) a (slot (.adj i)) = _
    rw [fill_frame _ _ _ _ (fun j h => by cases hi h)]
    change run (fill (slot ∘ Slot.adj) (seedAdj c)) f ((slot ∘ Slot.adj) i) = _
    rw [fill_exact _ _ (fun i j h => by simpa using hi h)]
    simp [seedAdj,Vector.getElem_set,Fin.ext_iff,eq_comm]
  have hbb : ∀ j : Fin J, b (slot (.grad j)) = (Vector.replicate J (0 : ℝ))[j.val] := by
    intro j
    change run (fill (slot ∘ Slot.grad) (fun _ => 0)) a ((slot ∘ Slot.grad) j) = _
    rw [fill_exact _ _ (fun i j h => by simpa using hi h)]
    simp
  simp only [gradientProgram,run_append,valueGradientM,evalExact_bind,forwardM_exact,
    evalExact_ask,BlockFlow.Spec.evalOp,evalExact_pure,Rat.cast_zero,Rat.cast_one]
  change run (reverseProgram c.dag slot) b (slot (.val c.out)) =
    (c.dag.values x)[c.out.val] ∧ _
  refine ⟨(reverse_keeps_value c.dag slot hi b c.out).trans (hvb c.out),?_⟩
  exact reverse_exact c.dag slot hi b _ _ _ hvb hab hbb

end BlockFlow.Applications.Circuit.Reverse.Native
