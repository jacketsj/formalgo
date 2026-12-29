import BlockFlow.Ipm.Nonlinear.Execution.Validated.Rows
import Engine.SegmentPacking

/-! # Charged packing of the actual hierarchy member rows

Scan each sparse row once while emitting its length and flattened
natural indices. The existing segment scan computes cumulative
offsets from these lengths. The validation kernel then operates
on exactly this packed representation. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Validated

open Engine Impl.Sampling
open Reachable.Validation

variable {n : Nat}

/-- Count and prepend a row in one traversal. -/
def rowPack : List (Fin n) → List Nat → Charged (Nat × List Nat)
  | [], tail => Charged.free (0,tail)
  | v::vs, tail => (rowPack vs tail).thenDo fun z =>
    Charged.pay 2 (z.1+1,v.val::z.2)

theorem rowPack_value (rs : List (Fin n)) (tail : List Nat) :
    (rowPack rs tail).value = (rs.length,rs.map Fin.val ++ tail) := by
  induction rs with
  | nil => rfl
  | cons v vs ih =>
    simp [rowPack,Charged.thenDo_value,Charged.pay_value,ih]

theorem rowPack_cost (rs : List (Fin n)) (tail : List Nat) :
    (rowPack rs tail).cost = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons v vs ih => simp [rowPack,Charged.thenDo_cost,ih,Nat.mul_succ]

/-- Assemble lengths and payload by prepending actual member rows. -/
def lengthPack : List (List (Fin n)) → Charged (List Nat × List Nat)
  | [] => Charged.free ([],[])
  | row::rs => (lengthPack rs).thenDo fun z =>
    (rowPack row z.2).thenDo fun p => Charged.pay 2 (p.1::z.1,p.2)

theorem lengthPack_value (rs : List (List (Fin n))) :
    (lengthPack rs).value = Segments.countEncode (rs.map (List.map Fin.val)) := by
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    simp [lengthPack,Charged.thenDo_value,Charged.pay_value,rowPack_value,ih,
      Segments.countEncode]

theorem lengthPack_cost (rs : List (List (Fin n))) :
    (lengthPack rs).cost = 2*rs.length+2*(rs.map List.length).sum := by
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    simp only [lengthPack,Charged.thenDo_cost,Charged.pay_cost,rowPack_cost,ih,
      List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Copy the outer row references once and run the charged sparse
packing and segment-prefix passes. -/
def familyPackPlan (cap : Nat) (f : Option (Family n)) : Charged Input :=
  (Charged.pay (memberRows f).length (memberRows f)).thenDo fun rs =>
    (lengthPack rs).thenDo fun z =>
      Charged.pay ((Segments.packPlan Nat).cost z) (n,cap,Segments.pack z)

theorem familyPackPlan_value (cap : Nat) (f : Option (Family n)) :
    (familyPackPlan cap f).value = familyPack cap f := by
  simp only [familyPackPlan,Charged.thenDo_value,Charged.pay_value,lengthPack_value,
    Segments.pack_countEncode]
  cases f <;> rfl

theorem familyPackPlan_cost (cap : Nat) (f : Option (Family n)) :
    (familyPackPlan cap f).cost = 4*(memberRows f).length+
      2*((memberRows f).map List.length).sum+3 := by
  simp only [familyPackPlan,Charged.thenDo_cost,Charged.pay_value,Charged.pay_cost,
    lengthPack_cost,Segments.packPlan_cost,lengthPack_value,Segments.countEncode,
    List.length_map]
  omega

/-- The actual packed validation output, including its structural
meter. Its checked word implementation is Validation.compiled. -/
def guardPlan (cap : Nat) (f : Option (Family n)) : Charged Bool :=
  (familyPackPlan cap f).thenDo fun x => Charged.pay (work x) (output x)

theorem guardPlan_correct (cap : Nat) (f : Option (Family n)) :
    (guardPlan cap f).value = true ↔
      Gen.CutCoords.Overlap (Tape.Installed.familyCuts f) cap ∧
        ∀ C ∈ Tape.Installed.familyCuts f,C.Nonempty := by
  simp only [guardPlan,Charged.thenDo_value,Charged.pay_value,familyPackPlan_value]
  exact family_output_iff cap f

theorem guardPlan_cost (cap : Nat) (f : Option (Family n)) :
    (guardPlan cap f).cost = 3*n+15*(memberRows f).length+
      4*((memberRows f).map List.length).sum+23 := by
  rw [guardPlan,Charged.thenDo_cost,familyPackPlan_value,familyPackPlan_cost]
  change _ + work (familyPack cap f) = _
  cases f <;> simp only [familyPack,memberRows,work_pack,List.length_nil,List.map_nil,List.sum_nil]
  all_goals omega

def guardBudget (n B : Nat) := 3*n+19*(Approx.Level.levelCountBound B * n)+23

theorem guardBudget_le (cap B : Nat) (f : Option (Family n))
    (hf : ∀ g, f = some g →
      g.count ≤ Approx.Level.levelCountBound B * n ∧
      Buckets.size g.rows ≤ Approx.Level.levelCountBound B * n) :
    (guardPlan cap f).cost ≤ guardBudget n B := by
  cases f with
  | none => simp [guardPlan_cost,memberRows,guardBudget]
  | some f =>
    have ⟨hc,hv⟩ := hf f rfl
    rw [guardPlan_cost]
    simp only [memberRows,family_volume,Vector.length_toList]
    unfold guardBudget
    omega

end BlockFlow.Ipm.Nonlinear.Execution.Validated
