import Engine.ClonePlan
import Engine.RawMetricPlan

/-! Actual structural copy and metric-scan work is linear in
encoded storage length. A very large scalar reserve consumes
one stored word; it does not multiply the structural charge. -/
namespace Engine.StructuralWordWork
open Formalgo

/-- Each represented row contributes at least one encoded word. -/
class NonemptyEncoding (A : Type) [Code A ℕ] : Prop where
  lower : ∀ x : A, 1≤(Code.encode (Value:=ℕ) x).length
instance : NonemptyEncoding ℕ := ⟨fun _=>le_rfl⟩
instance {A B : Type} [Code A ℕ] [Code B ℕ] [NonemptyEncoding A] [NonemptyEncoding B] :
    NonemptyEncoding (A × B) where
  lower := by
    intro x
    change 1≤(Code.encode (Value:=ℕ) x.1 ++ Code.encode (Value:=ℕ) x.2).length
    rw [List.length_append]
    exact (NonemptyEncoding.lower x.1).trans (Nat.le_add_right _ _)
instance {A : Type} [Code A ℕ] : NonemptyEncoding (List A) where
  lower := by
    intro x
    change 1≤(x.length::x.flatMap (Code.encode (Value:=ℕ))).length
    simp

-- Sketch: Each packed member contributes at least one word.
private theorem payload_ge {A : Type} [Code A ℕ] [NonemptyEncoding A] (xs : List A) :
    xs.length≤(xs.flatMap (Code.encode (Value:=ℕ))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have h := NonemptyEncoding.lower x
    omega

/-- Exact executable copy and measurement plans have a common
linear allowance in the actual encoded word count. The spare
unit makes the bound additive under product framing. -/
class Bounded (A : Type) [Code A ℕ] [ClonePlan A] [RawMetricPlan.Measure A] : Prop where
  clone : ∀ x : A, ClonePlan.work x+1≤8*(Code.encode (Value:=ℕ) x).length
  scan : ∀ x : A, RawMetricPlan.work x+1≤4*(Code.encode (Value:=ℕ) x).length

instance : Bounded ℕ where
  clone _ := by change (2:ℕ)≤8; decide
  scan _ := by change (2:ℕ)≤4; decide
instance {A : Type} [Code A ℕ] [Inhabited A] [RawMetricPlan.Row A] [NonemptyEncoding A] :
    Bounded (List A) where
  clone x := by
    rw [ClonePlan.work_list]
    have h := payload_ge x
    change 7*x.length+4+1≤8*((x.length::x.flatMap (Code.encode (Value:=ℕ))).length)
    simp only [List.length_cons]
    omega
  scan x := by
    rw [RawMetricPlan.work_list]
    have h := payload_ge x
    change x.length+2+1≤4*((x.length::x.flatMap (Code.encode (Value:=ℕ))).length)
    simp only [List.length_cons]
    omega
instance {A B : Type} [Code A ℕ] [Code B ℕ] [ClonePlan A] [ClonePlan B]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B] [Bounded A] [Bounded B] : Bounded (A × B) where
  clone x := by
    rw [ClonePlan.work_prod]
    change _≤8*(Code.encode (Value:=ℕ) x.1 ++ Code.encode (Value:=ℕ) x.2).length
    rw [List.length_append]
    have h₁ := Bounded.clone x.1
    have h₂ := Bounded.clone x.2
    omega
  scan x := by
    rw [RawMetricPlan.work_prod]
    change _≤4*(Code.encode (Value:=ℕ) x.1 ++ Code.encode (Value:=ℕ) x.2).length
    rw [List.length_append]
    have h₁ := Bounded.scan x.1
    have h₂ := Bounded.scan x.2
    omega

-- Sketch: Combine the two actual traversals' structural prices.
theorem clone_scan_le {A : Type} [Code A ℕ] [ClonePlan A] [RawMetricPlan.Measure A] [Bounded A] (x : A) :
    ClonePlan.work x+RawMetricPlan.work x+2≤12*(Code.encode (Value:=ℕ) x).length := by
  have h₁ := Bounded.clone x
  have h₂ := Bounded.scan x
  omega

end Engine.StructuralWordWork
