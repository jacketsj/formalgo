import BlockFlow.Rbcd.Ellipsoid.Solver.State
import Engine.Allowance

/-! # Adaptive bounded central-cut controller

The executable recursion calls a separator at the current center.
On a cut it invokes the exact update service before continuing.
Both operations have explicit, separately linkable request interfaces;
no matrix multiplication or separator evaluation is hidden in a
pure controller action. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver
open Engine
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A none reply accepts the tested center. A cut reply supplies
a nonzero normal and certifies preservation of the retained ball. -/
def ProbeSpec (u : E) (r : ℝ) (good : E → Prop) (x : E) (a : Option E) : Prop :=
  match a with
  | none => good x
  | some v => v≠0 ∧ Metric.closedBall u r ⊆ {z | ⟪v,z-x⟫≤0}

inductive Query (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  | probe (x : E)
  | cut (s : State E) (a : E)

def Reply (u : E) (r : ℝ) (good : E → Prop) : Query E → Type _
  | .probe x => {a : Option E // ProbeSpec u r good x a}
  | .cut s a => {t : State E // t=advance s a}

/-- Optional accepted center and the final ellipsoid. The last
state exposes the exact exhaustion invariant. -/
abbrev Result (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Option E × State E

/-- A bounded adaptive sequence of actual probe/update calls.
This is executable recursion on the public fuel, with arbitrary
admissible answers at every reached center. -/
def runM (u : E) (r : ℝ) (good : E → Prop) : Nat → State E → Method (Reply u r good) (Result E)
  | 0,s => pure (none,s)
  | k+1,s => do
    let p ← Method.ask (R := Reply u r good) (.probe s.center)
    match p.val with
    | none => pure (some s.center,s)
    | some a =>
      let t ← Method.ask (R := Reply u r good) (.cut s a)
      runM u r good k t.val

def queryFee (probeFee updateFee : Nat) : Query E → Nat
  | .probe _ => probeFee
  | .cut _ _ => updateFee

-- Sketch: Each nonterminal visit makes one probe and at most
-- one update call. The weights are independent service fees;
-- this theorem counts requests and permits subsequent linking
-- to proved scalar implementations rather than charging them here.
theorem runM_within (u : E) (r : ℝ) (good : E → Prop) (k : Nat) (s : State E)
    (p q : Nat) :
    (runM u r good k s).Within (queryFee p q) (k*(p+q)) := by
  induction k generalizing s with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    rw [runM,show (k+1)*(p+q)=p+(q+k*(p+q)) by rw [Nat.succ_mul]; omega]
    apply Method.Within.bind (Method.within_ask (R := Reply u r good) (.probe s.center) (queryFee p q))
    rintro ⟨a,ha⟩
    cases a with
    | none => exact Method.within_pure _ _
    | some a =>
      exact Method.Within.bind (Method.within_ask (R := Reply u r good) (.cut s a) (queryFee p q)) (fun t => ih t.val)

noncomputable def decay (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : Nat) : ℝ := Real.exp (-(k:ℝ)/(2*((Module.finrank ℝ E:ℝ)+1)))

-- Sketch: Every new cut contributes one additional copy of the
-- fixed negative exponent.
theorem decay_succ (k : Nat) : decay E k*Real.exp (-1/(2*((Module.finrank ℝ E:ℝ)+1)))=decay E (k+1) := by
  unfold decay
  rw [← Real.exp_add,Nat.cast_succ]
  congr 1
  ring

/-- The retained ball survives on every reply path. If all fuel
is exhausted, the determinant has undergone exactly the stated
number of central-cut decreases. -/
def Post (u : E) (r : ℝ) (good : E → Prop) (k : Nat) (s : State E) (z : Result E) : Prop :=
  z.2.Valid u r ∧
    match z.1 with
    | none => |LinearMap.det z.2.factor|≤decay E k*|LinearMap.det s.factor|
    | some x => good x

-- Sketch: The one-step determinant and containment theorem is
-- applied only after a certified nonzero cut. The induction
-- retains the proper transpose before all subsequent calls.
theorem runM_correct {u : E} {r : ℝ} {good : E → Prop}
    (hr : 0<r) (hd : 2≤Module.finrank ℝ E) (k : Nat) (s : State E)
    (hs : s.Valid u r) :
    (runM u r good k s).Ensures (Post u r good k s) := by
  induction k generalizing s with
  | zero =>
    refine ⟨hs,?_⟩
    simp [decay]
  | succ k ih =>
    rw [runM,Method.ensures_bind,Method.ensures_ask]
    rintro ⟨p,hp⟩
    cases p with
    | none => exact ⟨hs,hp⟩
    | some a =>
      obtain ⟨hv,hvdet⟩ := advance_valid hr hd hs hp.1 hp.2
      rw [Method.ensures_bind,Method.ensures_ask]
      rintro ⟨t,rfl⟩
      refine (ih (advance s a) hv).weaken ?_
      rintro ⟨o,y⟩ ⟨hy,hout⟩
      refine ⟨hy,?_⟩
      cases o with
      | some x => exact hout
      | none =>
        have h := hout.trans (mul_le_mul_of_nonneg_left hvdet (Real.exp_pos _).le)
        change |LinearMap.det y.factor|≤decay E k*(Real.exp _*|LinearMap.det s.factor|) at h
        rw [← mul_assoc,decay_succ] at h
        exact h

end BlockFlow.Rbcd.Ellipsoid.Solver
