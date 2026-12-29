import BlockFlow.Applications.Circuit.Reverse.NativeGradient
import Engine.NativeRealProgram.Layout

/-! Native execution of the actual cost and gradient callback. The
physical stream is reusable on every invocation. Explicit register
updates implement both passes and every reset, and the result remains
in the caller's register bank for subsequent computation.
-/
namespace BlockFlow.Applications.Circuit.Reverse.Native
open Engine.NativeReal
open Engine.NativeReal.RegisterProgram
open BlockFlow.Spec Gen.Curvature Formalgo

variable {J N : Nat}

theorem forward_frame {n : Nat} (d : DAG J n) (input : Fin J → Fin N)
    (values : Fin n → Fin N) (reg : Fin N → ℝ) (a : Fin N)
    (ha : ∀ i, a ≠ values i) :
    run (forwardProgram d input values) reg a = reg a := by
  induction d with
  | empty => rfl
  | @snoc n d g ih =>
    rw [forward_snoc,run_append]
    simp only [run_cons,run_nil,Step.run,gateStep_target]
    rw [Function.update_of_ne (ha (Fin.last n))]
    exact ih _ (fun i => ha i.castSucc)

theorem gradient_frame (c : Circuit J) (input : Fin J → Fin N)
    (slot : Slot J c.size → Fin N) (reg : Fin N → ℝ) (a : Fin N)
    (ha : ∀ s, a ≠ slot s) :
    run (gradientProgram c input slot) reg a = reg a := by
  simp only [gradientProgram,run_append]
  rw [reverse_frame _ _ _ _ (fun i => ha (.adj i))
    (fun j => ha (.grad j)) (fun k => ha (.tmp k))]
  rw [fill_frame (slot ∘ Slot.grad) _ _ _ (fun j => ha (.grad j)),
    fill_frame (slot ∘ Slot.adj) _ _ _ (fun i => ha (.adj i))]
  exact forward_frame c.dag input (slot ∘ Slot.val) reg a (fun i => ha (.val i))

/-- A physically installed program computes exactly the existing
scalar service's value and gradient, provided its input coordinates,
code stream and control registers satisfy the layout invariant. -/
theorem service_runs (c : Circuit J) (s : Segment) (r p : Nat)
    (input : Fin J → Fin s.length) (slot : Slot J c.size → Fin s.length)
    (hi : Function.Injective slot) (hd : ∀ j i, input j ≠ slot (.val i))
    (x : Fin J → ℝ) (reg : Fin s.length → ℝ) (hx : ∀ j, reg (input j) = x j)
    (t : Memory) (hreg : s.Rep reg t)
    (hc : t.read r = (p : ℝ))
    (he : t.read (r+1) = ((p+4*(gradientProgram c input slot).length : Nat) : ℝ))
    (h1 : t.read (r+2) = 1) (hp : Packed s p (gradientProgram c input slot) t)
    (hbank : ∀ a, s.contains a → ¬reserved r a)
    (hstream : ∀ a, p ≤ a → a < p+4*(gradientProgram c input slot).length →
      ¬reserved r a ∧ ¬s.contains a) :
    let y := evalExact (valueGradientM c id x)
    ∃ u w, w ≤ 27*(7*c.size+J)+1 ∧ (code r).Runs sem t u w ∧
      u.read (s.addr (slot (.val c.out))) = y.1 ∧
      (∀ j : Fin J, u.read (s.addr (slot (.grad j))) = y.2[j.val]) ∧
      s.Rep (run (gradientProgram c input slot) reg) u ∧
      PreservesOutside t u (fun a => reserved r a ∨ s.contains a) := by
  obtain ⟨u,w,hw,hr,hu,_,_,_,hf⟩ := runs r p s (gradientProgram c input slot) reg t
    hreg hc he h1 hp hbank hstream
  have h := gradient_exact c input slot hi hd x reg hx
  refine ⟨u,w,?_,hr,(hu _).trans h.1,fun j => (hu _).trans (h.2 j),hu,hf⟩
  have hlen := gradient_length c input slot
  omega

/-- The compact bank consists of input values, forward values,
adjoints, gradient coordinates, and three reusable scratch cells. -/
def bankSize (J n : Nat) : Nat := 2*J+2*n+3

def inputReg (n : Nat) (j : Fin J) : Fin (bankSize J n) :=
  ⟨j.val,by unfold bankSize; omega⟩

def slotReg (J n : Nat) : Slot J n → Fin (bankSize J n)
  | .val i => ⟨J+i.val,by unfold bankSize; omega⟩
  | .adj i => ⟨J+n+i.val,by unfold bankSize; omega⟩
  | .grad j => ⟨J+2*n+j.val,by unfold bankSize; omega⟩
  | .tmp k => ⟨2*J+2*n+k.val,by unfold bankSize; omega⟩

theorem slotReg_injective (J n : Nat) : Function.Injective (slotReg J n) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp only [slotReg] at hv
  all_goals first
    | exfalso; omega
    | congr 1; apply Fin.ext; omega

theorem inputReg_disjoint {n : Nat} (j : Fin J) (s : Slot J n) :
    inputReg n j ≠ slotReg J n s := by
  intro h
  have hv := congrArg Fin.val h
  cases s <;> simp [slotReg,inputReg] at hv <;> omega

def initialReg (n : Nat) (x : Fin J → ℝ) : Fin (bankSize J n) → ℝ :=
  fun a => if h : a.val < J then x ⟨a.val,h⟩ else 0

theorem initialReg_input (n : Nat) (x : Fin J → ℝ) (j : Fin J) :
    initialReg n x (inputReg n j) = x j := by simp [initialReg,inputReg,j.isLt]

def program (c : Circuit J) : Program (bankSize J c.size) :=
  gradientProgram c (inputReg c.size) (slotReg J c.size)

def sourceWords (c : Circuit J) (x : Fin J → ℝ) : List ℝ :=
  inputWords (program c) (initialReg c.size x)

theorem sourceWords_bound (c : Circuit J) (x : Fin J → ℝ) :
    (sourceWords c x).length ≤ 30*c.size+6*J+14 := by
  rw [sourceWords,inputWords_length,cells]
  have h := gradient_length c (inputReg c.size) (slotReg J c.size)
  unfold program bankSize at *
  omega

-- Sketch: The compact input encoding has linear size and contains
-- only structural program records and original input coordinates.
-- The native interpreter computes the same service, and its saved
-- output scalar and gradient entries satisfy the existing theorem
-- for safe circuits at positive inputs.
theorem native_valueGradient (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant) :
    ∃ u w, w ≤ 27*(7*c.size+J)+1 ∧
      (code 0).Runs sem (initialMemory (program c) (initialReg c.size x)) u w ∧
      u.read ((bank (bankSize J c.size)).addr (slotReg J c.size (.val c.out))) = c.cost x ∧
      ∀ j : Fin J, u.read ((bank (bankSize J c.size)).addr (slotReg J c.size (.grad j))) =
        costGrad c.cost x j := by
  obtain ⟨u,w,hw,hr,hu,_⟩ := initial_runs (program c) (initialReg c.size x)
  have h := gradient_exact c (inputReg c.size) (slotReg J c.size) (slotReg_injective J c.size)
    (fun j i => inputReg_disjoint j (.val i)) x (initialReg c.size x) (initialReg_input c.size x)
  have hg := valueGradientM_correct c hs hx
  refine ⟨u,w,?_,hr,(hu _).trans (h.1.trans hg.1),?_⟩
  · have hlen := gradient_length c (inputReg c.size) (slotReg J c.size)
    unfold program at hw
    omega
  · intro j
    exact (hu _).trans ((h.2 j).trans (hg.2 j))

end BlockFlow.Applications.Circuit.Reverse.Native
