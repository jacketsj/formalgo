import BlockFlow.Impl.Finite.OuterProvider
import Engine.Library.MergeSort.Enumeration

/-! The actual graph service accepts only split-grid weights in
its public capacity envelope. Check the common-denominator
inequalities in one charged pass before any graph arithmetic.
On a represented trimmed point the same envelope already follows
from the mathematical invariant, so this check is transparent. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.Library BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl.Online
open BlockFlow.MaxFlow.Input

variable {n m J : ℕ}

/-- One checked split-weight numerator per visited index. -/
def splitGuardPass (p : PointData n m J) (S z B : ℕ) : List (Fin (m+m)) → Charged Bool
  | [] => Charged.pay 1 true
  | e::es => (splitGuardPass p S z B es).thenDo fun ok =>
      Charged.pay 8 (ok && decide (S ≤ z*p.splitNum e ∧ z*p.splitNum e ≤ S*(B+1)))

-- Sketch: Each visited index checks exactly its two integer comparisons.
theorem splitGuardPass_value (p : PointData n m J) (S z B : ℕ) (es : List (Fin (m+m))) :
    (splitGuardPass p S z B es).value=true ↔
      ∀ e∈es, S ≤ z*p.splitNum e ∧ z*p.splitNum e ≤ S*(B+1) := by
  induction es with
  | nil => simp [splitGuardPass]
  | cons e es ih =>
    simp only [splitGuardPass,Charged.thenDo_value,Charged.pay_value,Bool.and_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro ⟨hs,he⟩ i (rfl|hi)
      · exact he
      · exact hs i hi
    · intro h
      exact ⟨fun i hi => h i (Or.inr hi),h e (Or.inl rfl)⟩

-- Sketch: Eight local operations per visited index and one base test.
theorem splitGuardPass_cost (p : PointData n m J) (S z B : ℕ) (es : List (Fin (m+m))) :
    (splitGuardPass p S z B es).cost=8*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [splitGuardPass,ih,Nat.mul_succ]

/-- Before calling the graph provider, materialize the common powers
and check all actual split numerators. No rational operation occurs. -/
def splitGuardPlan (p : PointData n m J) (S ell : ℕ) : Charged Bool :=
  (powerTwoPlan (25*ell)).thenDo fun z =>
  (powerTwoPlan (35*ell)).thenDo fun B =>
  (Method.finRangePlan (m+m)).thenDo fun es =>
  (splitGuardPass p S z B es).thenDo fun ok => Charged.pay 2 (decide (0<S) && ok)

-- Sketch: The actual exponent and index plans return the specified
-- public powers and complete finite index list.
theorem splitGuardPlan_value (p : PointData n m J) (S ell : ℕ) :
    (splitGuardPlan p S ell).value=true ↔
    0<S ∧ ∀ e, S ≤ 2^(25*ell)*p.splitNum e ∧
      2^(25*ell)*p.splitNum e ≤ S*(Online.bound ell+1) := by
  simp only [splitGuardPlan,Charged.thenDo_value,Charged.pay_value,powerTwoPlan_value,
    Method.finRangePlan_value,Bool.and_eq_true,decide_eq_true_eq,splitGuardPass_value,
    List.mem_finRange,true_implies,Online.bound]

-- Sketch: Pay the two explicit doubling plans, one index allocation
-- and one check per actual split weight.
theorem splitGuardPlan_cost (p : PointData n m J) (S ell : ℕ) :
    (splitGuardPlan p S ell).cost=120*ell+22*m+6 := by
  simp only [splitGuardPlan,Charged.thenDo_cost,Charged.thenDo_value,powerTwoPlan_cost,
    powerTwoPlan_value,Method.finRangePlan_cost,Method.finRangePlan_value,splitGuardPass_cost,
    List.length_finRange,Charged.pay_cost]
  omega

/-- Passing the graph guard gives the exact rational input envelope
needed by the canonical graph's arithmetic word-width theorem. -/
-- Sketch: Divide each natural comparison by the positive common
-- scale, keeping the same exact graph scale factor.
theorem splitGuardPlan_rational (p : PointData n m J) (S ell : ℕ)
    (h : (splitGuardPlan p S ell).value=true) :
    0<S ∧ ∀ e, 1 ≤ (2:ℚ)^(25*ell)*primalRat S (p.splitNum e) ∧
      (2:ℚ)^(25*ell)*primalRat S (p.splitNum e) ≤ (Online.bound ell:ℚ)+1 := by
  obtain ⟨hS,h⟩ := (splitGuardPlan_value p S ell).mp h
  have hq : (0:ℚ)<S := by exact_mod_cast hS
  refine ⟨hS,fun e => ?_⟩
  obtain ⟨ha,hb⟩ := h e
  unfold primalRat
  rw [←mul_div_assoc,le_div_iff₀ hq,div_le_iff₀ hq,one_mul,mul_comm ((Online.bound ell:ℚ)+1)]
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.GridTrim
open BlockFlow.Impl.Finite.Outer

variable (P : Input)

/-- Every represented post-trim state passes the checked
integer split-weight envelope. -/
-- Sketch: Use the actual graph input's rational envelope theorem
-- and clear the strictly positive common denominator.
theorem splitGuard_valid (F : ℕ) (hF : F≤P.capSum) (hcap : ∀ e, 0<P.cap e)
    (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : sharpGrid P.decisionScale≤S) : (splitGuardPlan q S b.ell).value=true := by
  have hS0 : 0<S := (sharpGrid_pos P.decisionScale).trans_le hS
  have hS' : (0:ℚ)<S := by exact_mod_cast hS0
  obtain ⟨_,_,_,hlo,hhi⟩ := P.graphInput_envelope F hF hcap a g S b hb c q hs ht
  apply (splitGuardPlan_value q S b.ell).mpr
  refine ⟨hS0,fun e => ?_⟩
  have ha := hlo e
  have hb' := hhi e
  simp only [weightsPlan,Method.readVector,Vector.getElem_ofFn,primalRat,←mul_div_assoc] at ha hb'
  rw [le_div_iff₀ hS',one_mul] at ha
  rw [div_le_iff₀ hS',mul_comm ((BlockFlow.Impl.Online.bound b.ell:ℚ)+1)] at hb'
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb'⟩

end BlockFlow.MaxFlow.Input
