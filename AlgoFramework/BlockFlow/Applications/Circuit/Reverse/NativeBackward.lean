import BlockFlow.Applications.Circuit.Reverse.NativeGate
import BlockFlow.Applications.Circuit.Reverse.Backward

/-! Lower the actual reverse traversal. Restricting a slot view to
a prefix is an index map only, so the native code retains the same
physical value, adjoint, and gradient tables throughout the traversal.
-/

namespace BlockFlow.Applications.Circuit.Reverse.Native
open Engine.NativeReal.RegisterProgram
open BlockFlow.Spec

variable {J n N : Nat}

def Slot.prior : Slot J n → Slot J (n+1)
  | .val i => .val i.castSucc
  | .adj i => .adj i.castSucc
  | .grad j => .grad j
  | .tmp k => .tmp k

theorem Slot.prior_injective : Function.Injective (Slot.prior (J := J) (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Slot.prior]

def reverseProgram : {n : Nat} → DAG J n → (Slot J n → Fin N) → Program N
  | _, .empty, _ => []
  | _, .snoc earlier g, slot =>
    reverseGate g slot ++ reverseProgram earlier (slot ∘ Slot.prior)

theorem reverse_length (d : DAG J n) (slot : Slot J n → Fin N) :
    (reverseProgram d slot).length ≤ 5*n := by
  induction d with
  | empty => simp [reverseProgram]
  | @snoc n d g ih =>
    simp only [reverseProgram,List.length_append]
    have h1 := reverseGate_length g slot
    have h2 := ih (slot ∘ Slot.prior)
    omega

theorem reverse_frame (d : DAG J n) (slot : Slot J n → Fin N)
    (reg : Fin N → ℝ) (a : Fin N)
    (ha : ∀ i, a ≠ slot (.adj i)) (hb : ∀ j, a ≠ slot (.grad j))
    (ht : ∀ k, a ≠ slot (.tmp k)) :
    run (reverseProgram d slot) reg a = reg a := by
  induction d generalizing reg with
  | empty => rfl
  | @snoc n d g ih =>
    rw [reverseProgram,run_append,
      ih (slot ∘ Slot.prior) _ (fun i => ha i.castSucc) hb ht]
    exact reverseGate_frame g slot reg a ha hb ht

/-- A saved value cell is immutable during the entire reverse pass. -/
theorem reverse_keeps_value (d : DAG J n) (slot : Slot J n → Fin N)
    (hi : Function.Injective slot) (reg : Fin N → ℝ) (i : Fin n) :
    run (reverseProgram d slot) reg (slot (.val i)) = reg (slot (.val i)) :=
  reverse_frame d slot reg _ (fun _ h => by cases hi h)
    (fun _ h => by cases hi h) (fun _ h => by cases hi h)

-- Sketch: After the last gate's updates, use the same physical
-- tables viewed through their earlier vertex slots. The native
-- gate theorem gives the exact new adjoints and gradient, while
-- the saved forward coefficients are preserved by its frame.
theorem reverse_exact (d : DAG J n) (slot : Slot J n → Fin N)
    (hi : Function.Injective slot) (reg : Fin N → ℝ)
    (v a : Vector ℝ n) (b : Vector ℝ J)
    (hv : ∀ i : Fin n, reg (slot (.val i)) = v[i.val])
    (ha : ∀ i : Fin n, reg (slot (.adj i)) = a[i.val])
    (hb : ∀ j : Fin J, reg (slot (.grad j)) = b[j.val]) :
    ∀ j : Fin J, run (reverseProgram d slot) reg (slot (.grad j)) =
      (evalExact (backwardM d v a b))[j.val] := by
  induction d generalizing reg b with
  | empty => exact hb
  | @snoc n d g ih =>
    let z := evalExact (backwardGateM g v.pop a.pop b a[n])
    let mid := run (reverseGate g slot) reg
    have hv' : ∀ i : Fin n, reg (slot (.val i.castSucc)) = v.pop[i.val] := by
      intro i
      rw [hv]
      exact (Vector.getElem_pop' i.isLt).symm
    have ha' : ∀ i : Fin n, reg (slot (.adj i.castSucc)) = a.pop[i.val] := by
      intro i
      rw [ha]
      exact (Vector.getElem_pop' i.isLt).symm
    obtain ⟨hza,hzb⟩ := reverseGate_exact g slot hi reg v.pop a.pop b a[n]
      hv' ha' hb (ha (Fin.last n))
    have hzv : ∀ i : Fin n, mid (slot (.val i.castSucc)) = v.pop[i.val] := by
      intro i
      change run (reverseGate g slot) reg (slot (.val i.castSucc)) = _
      rw [reverseGate_frame g slot reg (slot (.val i.castSucc)) (fun _ h => by cases hi h)
        (fun _ h => by cases hi h) (fun _ h => by cases hi h)]
      exact hv' i
    intro j
    rw [reverseProgram,run_append]
    change run (reverseProgram d (slot ∘ Slot.prior)) mid
      ((slot ∘ Slot.prior) (.grad j)) = _
    rw [ih (slot ∘ Slot.prior) (hi.comp Slot.prior_injective) mid
      v.pop z.1 z.2 hzv hza hzb j]
    simp only [z,backwardM,evalExact_bind]

end BlockFlow.Applications.Circuit.Reverse.Native
