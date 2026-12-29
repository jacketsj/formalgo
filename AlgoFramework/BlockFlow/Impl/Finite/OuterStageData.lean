import BlockFlow.Impl.Finite.OuterInitial
import BlockFlow.Impl.Finite.OuterStage
import BlockFlow.MaxFlow.Start.Cost

/-! Exact rational stage controls in the reduced problem. The
half-integral starting lift gives a numerator two for each
initial reciprocal penalty. The starting objective scale is
1/(5*(2+twice-cost)). Stage changes multiply just the indicated
numerator or denominator by two, and no denominator accumulates
across refinements. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.Library BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

/-- Shared load/flow penalty array and independent slack penalty
array. The reduced singleton groups have identical initial flow
and load, and their penalties always undergo the same update. -/
structure StageData (m : ℕ) where
  tau : Fraction
  flow : Vector Fraction m
  slack : Vector Fraction m

/-- Interpret a represented nonnegative integer fraction as an
exact rational value for the sparse input model. -/
def fractionRat (q : Fraction) : ℚ := (q.num:ℚ)/q.den

/-- The rational view casts exactly to the real fraction model. -/
-- Sketch: Cast numerator, denominator and division.
theorem fractionRat_real (q : Fraction) : (fractionRat q:ℝ)=q.model := by
  simp [fractionRat,Fraction.model]

namespace StageData

variable {m : ℕ}

/-- Exact rational stage view. Both original flow and load fields
share the represented reciprocal penalty. -/
def rational (s : StageData m) : BlockFlow.Impl.Layout.Stage ℚ m m :=
  ⟨fun e => fractionRat s.flow[e.val],fun e => fractionRat s.slack[e.val],
    fun j => fractionRat s.flow[j.val],fractionRat s.tau⟩

/-- Real mathematical stage view in the reduced singleton index order. -/
noncomputable def model (s : StageData m) : ℝ × ((Fin m ⊕ Fin m ⊕ Fin m) → ℝ) :=
  (s.tau.model,fun i => match i with
    | .inl e => s.flow[e.val].model
    | .inr (.inl e) => s.slack[e.val].model
    | .inr (.inr j) => s.flow[j.val].model)

/-- Form the exact starting reciprocal from the doubled seed.
The division is total so arbitrary malformed input still has a
represented value, which will not be used by the correctness proof. -/
def initial (f U : Vector ℤ m) (C2 : ℕ) : Charged (StageData m) :=
  (tabulatePlan (fun e : Fin m => Charged.pay 5
    ((2:Fraction)/(f[e.val].toNat:Fraction)))).thenDo fun c =>
  (tabulatePlan (fun e : Fin m => Charged.pay 7
    ((2:Fraction)/((2*U[e.val]-f[e.val]).toNat:Fraction)))).thenDo fun b =>
    Charged.pay 3 ⟨⟨1,5*(2+C2),by positivity⟩,c,b⟩

/-- The starting tau numerator is one and the denominator is the
exact scaled doubled-objective expression. -/
-- Sketch: The final record supplies the fraction directly.
theorem initial_tau (f U : Vector ℤ m) (C2 : ℕ) :
    (initial f U C2).value.tau.model = 1/(5*(2+(C2:ℝ))) := by
  simp [initial,Fraction.model,Nat.cast_add,Nat.cast_mul]

/-- Initial penalties decode to the reciprocal half-integral
coordinate values, with no loss. -/
-- Sketch: Interpret each natural fraction at a nonnegative seed
-- numerator and cast from its checked signed word.
theorem initial_penalties (f U : Vector ℤ m) (C2 : ℕ)
    (hf : ∀ e : Fin m, 0 ≤ f[e.val]) (hs : ∀ e : Fin m, 0 ≤ 2*U[e.val]-f[e.val]) :
    (∀ e : Fin m, (initial f U C2).value.flow[e.val].model=2/((f[e.val]:ℤ):ℝ)) ∧
    (∀ e : Fin m, (initial f U C2).value.slack[e.val].model=2/((2*U[e.val]-f[e.val]:ℤ):ℝ)) := by
  constructor
  · intro e
    simp only [initial,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      Vector.getElem_ofFn,Fraction.model_div,Fraction.model_natCast,show (2:Fraction).model = (2:ℝ) from Fraction.model_nat 2]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg (hf e)
  · intro e
    simp only [initial,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      Vector.getElem_ofFn,Fraction.model_div,Fraction.model_natCast,show (2:Fraction).model = (2:ℝ) from Fraction.model_nat 2]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg (hs e)

/-- Initialization pays two actual vector passes. -/
-- Sketch: Sum the three constant callbacks and tabulations.
theorem initial_cost (f U : Vector ℤ m) (C2 : ℕ) : (initial f U C2).cost=20*m+7 := by
  simp only [initial,Charged.thenDo_cost,tabulatePlan_cost,Charged.pay_cost,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

/-- Halve both penalty arrays exactly. Tau is retained. -/
def halve (s : StageData m) : Charged (StageData m) :=
  (tabulatePlan (fun i : Fin m => Charged.pay 2 (s.flow[i.val]/2))).thenDo fun c =>
  (tabulatePlan (fun i : Fin m => Charged.pay 2 (s.slack[i.val]/2))).thenDo fun b =>
    Charged.pay 1 ⟨s.tau,c,b⟩

/-- Drop all penalty entries in the transition to the objective phase. -/
def drop (s : StageData m) : Charged (StageData m) :=
  (Charged.pay m (Vector.replicate m (0:Fraction))).thenDo fun z => Charged.pay 1 ⟨s.tau,z,z⟩

/-- Double the retained rational objective scale exactly. -/
def double (s : StageData m) : Charged (StageData m) := Charged.pay 3 {s with tau := 2*s.tau}

/-- Halving is exact at every coordinate. -/
-- Sketch: Decode the two actual tabulations and use exact division.
theorem halve_model (s : StageData m) :
    s.halve.value.model=(s.model.1,fun i => s.model.2 i/2) := by
  unfold model
  congr 1
  funext i
  rcases i with e | (e | j) <;>
    simp only [halve,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
      Vector.getElem_ofFn,Fraction.model_div,show (2:Fraction).model = (2:ℝ) from Fraction.model_nat 2]

/-- Dropping removes both penalty arrays and retains tau. -/
-- Sketch: Every entry of both stored zero vectors is zero.
theorem drop_model (s : StageData m) : s.drop.value.model=(s.model.1,fun _ => 0) := by
  unfold model
  congr 1
  funext i
  rcases i with e | (e | j) <;>
    simp only [drop,Charged.thenDo_value,Charged.pay_value,Vector.getElem_replicate,show (0:Fraction).model = (0:ℝ) from (Fraction.model_nat 0).trans Nat.cast_zero]

/-- Objective doubling changes precisely tau. -/
-- Sketch: Fraction multiplication and retained array fields.
theorem double_model (s : StageData m) : s.double.value.model=(2*s.model.1,s.model.2) := by
  simp [double,model,Fraction.model_mul,show (2:Fraction).model = (2:ℝ) from Fraction.model_nat 2]

/-- The actual stage transition work is explicit and uniform. -/
-- Sketch: Sum the two half-penalty tabulations and shared zero
-- allocation. Only one scalar operation is required for doubling.
theorem halve_cost (s : StageData m) : s.halve.cost=12*m+5 := by
  simp only [halve,Charged.thenDo_cost,tabulatePlan_cost,Charged.pay_cost,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

theorem drop_cost (s : StageData m) : s.drop.cost=m+1 := rfl

theorem double_cost (s : StageData m) : s.double.cost=3 := rfl

end StageData
end BlockFlow.Impl.Finite.Outer
