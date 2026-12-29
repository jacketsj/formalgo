import BlockFlow.Impl.Fair.RouteExact
import BlockFlow.Impl.Fair.ResponsePlan
import BlockFlow.Impl.Fair.PotentialExact

/-!
# Source refinement of a complete weighted response

The program's flag distinguishes the two source constructors. When
the flag is set, its mask records the returned cut. Otherwise both
action columns are available for the update and flow accumulator.
-/

namespace BlockFlow.Impl.Fair.ResponseWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n m L d w l D k v W : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (b : Fin n → ℚ)
    (ms : Vector (List (Fin L)) n) (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ)

def params (D w W : ℕ) : Static := (List.ofFn (BoxWords.edge G u),RouteWords.params G b D w W)

def input (D w W : ℕ) : Input :=
  (PotentialWords.pack ms z inv (2^W),params G u b D w W)

def decode (a : Sum (Vector Bool n) (Action ℚ n m)) (out : Route.Output) : Prop :=
  match a with
  | .inl S => out.1.1 ≠ 0 ∧ out.1.2.2 = SweepWords.marks S
  | .inr r => out.1.1 = 0 ∧ out.2 =
      (List.ofFn (encode ∘ r.flow),List.ofFn (encode ∘ r.error))

variable (hz : ∀ i, Trace.Pair k (z i)) (hi : ∀ i, RatWidth v (inv i))
  (hc : Registers.width (max k v) 2 ≤ W) (hk : k+k+1+v ≤ W)
  (hs : ∀ i, 1 + (PotentialWords.memberships ms i).length * (k+k+1+v+1) ≤ W)

include hz hi hc hk hs

-- Sketch: Every entry in the extracted column is the certified signed
-- sum on that vertex. No potentials are part of the external input.
theorem prepare_eq (D w : ℕ) :
    prepare (rows (input G u b ms z inv D w W)) =
      RouteWords.input G u b (PotentialWords.value ms z inv) D w W := by
  simp only [prepare,rows,input,PotentialWords.exact_rows ms z inv hz hi hc hk hs]
  rw [AccTable.output_ofFn (fun i => encode (PotentialWords.value ms z inv i))]
  rfl

-- Sketch: The source branch on the optional cut consumes no further
-- replies. Decode either the stable prefix or both untouched columns.
theorem exact_output (rs : RowData n m L) (hu : Trace.Box D w u)
    (hb : Trace.Cells D w b) (hd : GridSize d D) (hm : m ≤ 2 ^ l)
    (hw : d + Trace.errBits l w + 1 ≤ W) :
    ∃ a, evalRat (responseM G rs ms u b 0 inv z) = some a ∧
      decode a (output (input G u b ms z inv D w W)) := by
  have h := PotentialWords.eval_eq rs ms z inv
  have hp := (Trace.potential rs ms hi hz hk hs).post _ h
  obtain ⟨f,e,y,hf,he,hy,hdc,hact⟩ := RouteWords.exact_output G u b _ hu hb hp hd hm hw
  rw [output,prepare_eq G u b ms z inv hz hi hc hk hs]
  simp only [responseM,evalRat_bind,h,hf,he,hy,Option.bind_some]
  cases y with
  | none => exact ⟨.inr ⟨f,e⟩,rfl,hdc,hact⟩
  | some S => exact ⟨.inl S,rfl,hdc⟩

end BlockFlow.Impl.Fair.ResponseWords
