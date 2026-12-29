import BlockFlow.Applications.Circuit.Precision.FloatSize
import BlockFlow.Applications.Circuit.Precision.FloatAddLower

/-! # Forward evaluation on represented finite scalars

Leaves are supplied by the caller as rounded significant-bit words.
Each arithmetic gate applies the finite mantissa and exponent kernel
once, and stores its result in the shared topological table.
The value and normalization invariant agrees with the earlier
rounded real forward evaluator at every vertex. The bill below
accounts for arithmetic kernels; table lookup and storage costs
belong to the surrounding indexed executor.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

variable {J n : Nat}

def evalGate (b : Nat) (literal : ℝ → Words) (x : Fin J → Words)
    (v : Vector Words n) (g : Gate J n) : Words :=
  match g with
  | .input j => x j
  | .constant a _ => literal a
  | .add i j => addWords (scale b,v[i.val],v[j.val])
  | .mul i j => mulWords (scale b,v[i.val],v[j.val])
  | .div i j => divWords (scale b,v[i.val],v[j.val])

def gateBill (b : Nat) (v : Vector Words n) (g : Gate J n) : Nat :=
  match g with
  | .input _ | .constant _ _ => 0
  | .add i j => flatAddWork (scale b,v[i.val],v[j.val])
  | .mul i j => mulWork (scale b,v[i.val],v[j.val])
  | .div i j => divWork (scale b,v[i.val],v[j.val])

def forwardCounted (b : Nat) (literal : ℝ → Words) (x : Fin J → Words) :
    {n : Nat} → DAG J n → Vector Words n × Nat
  | _, .empty => (#v[],0)
  | _, .snoc d g =>
    let z := forwardCounted b literal x d
    (z.1.push (evalGate b literal x z.1 g),z.2+gateBill b z.1 g)

theorem gateBill_le (b : Nat) (v : Vector Words n) (g : Gate J n)
    (hv : ∀ i : Fin n, Valid b v[i.val]) :
    gateBill b v g ≤ 10*b+34 := by
  cases g with
  | input j => simp [gateBill]
  | constant a ha => simp [gateBill]
  | add i j => exact flat_add_bits b _ _ (hv i) (hv j)
  | mul i j => exact (mul_work_bits b _ _ (hv i) (hv j)).trans (by omega)
  | div i j => exact (div_work_bits b _ _ (hv i)).trans (by omega)

theorem gate_valid_exact (b : Nat) (literal : ℝ → Words) (x : Fin J → Words)
    (v : Vector Words n) (g : Gate J n) (u : Fin J → ℝ) (w : Vector ℝ n)
    (hl : ∀ a, 0 ≤ a → Valid b (literal a) ∧ real b (literal a) = floatingRound b a)
    (hx : ∀ j, Valid b (x j) ∧ real b (x j) = floatingRound b (u j))
    (hv : ∀ i : Fin n, Valid b v[i.val] ∧ real b v[i.val] = w[i.val]) :
    Valid b (evalGate b literal x v g) ∧
      real b (evalGate b literal x v g) = floatingRound b (g.eval u w) := by
  cases g with
  | input j => exact hx j
  | constant a ha => exact hl a ha
  | add i j =>
    have h := add_correct b v[i.val] v[j.val] (hv i).1 (hv j).1
    simp only [evalGate,Gate.eval]
    exact ⟨h.2,by rw [h.1,(hv i).2,(hv j).2]⟩
  | mul i j =>
    have h := mul_correct b v[i.val] v[j.val] (hv i).1 (hv j).1
    simp only [evalGate,Gate.eval]
    exact ⟨h.2,by rw [h.1,(hv i).2,(hv j).2]⟩
  | div i j =>
    have h := div_correct b v[i.val] v[j.val] (hv i).1 (hv j).1
    simp only [evalGate,Gate.eval]
    exact ⟨h.2,by rw [h.1,(hv i).2,(hv j).2]⟩

theorem forward_exact (b : Nat) (literal : ℝ → Words) (x : Fin J → Words)
    (u : Fin J → ℝ) (d : DAG J n)
    (hl : ∀ a, 0 ≤ a → Valid b (literal a) ∧ real b (literal a) = floatingRound b a)
    (hx : ∀ j, Valid b (x j) ∧ real b (x j) = floatingRound b (u j)) :
    let z := forwardCounted b literal x d
    (∀ i : Fin n, Valid b z.1[i.val] ∧
      real b z.1[i.val] = (forward (floatingRound b) u d)[i.val]) ∧
      z.2 ≤ n*(10*b+34) := by
  induction d with
  | empty => exact ⟨fun i => i.elim0,by simp [forwardCounted]⟩
  | @snoc n d g ih =>
    let z := forwardCounted b literal x d
    have h := gate_valid_exact b literal x z.1 g u (forward (floatingRound b) u d) hl hx ih.1
    have hb := gateBill_le b z.1 g (fun i => (ih.1 i).1)
    refine ⟨?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [forwardCounted,z,Fin.val_last] using h
      | cast i => simpa [forwardCounted,z,Fin.val_castSucc,Vector.getElem_push_lt i.isLt] using ih.1 i
    · change z.2+gateBill b z.1 g ≤ _
      nlinarith only [ih.2,hb]

/-- A mathematically rounded scalar can be serialized into its two
separate fields. The finite arithmetic operations do not call this
boundary conversion. -/
theorem leaf_encoding (b : Nat) (a : ℝ) (ha : 0 ≤ a) :
    Valid b (pack (encode b a)) ∧ real b (pack (encode b a)) = floatingRound b a := by
  constructor
  · by_cases hz : a=0
    · simp [hz,Valid,pack,encode]
    · exact .inr (encode_bounds b a (lt_of_le_of_ne ha (Ne.symm hz)))
  · simp [real,model_pack,floatingRound]

end BlockFlow.Applications.Circuit.Precision.FloatWords
