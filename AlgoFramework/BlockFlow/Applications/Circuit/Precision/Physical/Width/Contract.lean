import BlockFlow.Applications.Circuit.Precision.Physical.Contract

/-! # Storage required by a represented circuit

The parameter E bounds the magnitude of each leaf's signed binary exponent.
The caller checks only inputs and constants used in the circuit. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical.Width
open Engine Engine.FixedGrid FloatWords Gen.Curvature

/-- The signed exponent is normalized, and zero has its unique
normalized representation. E is a bound on exponent magnitude. -/
def LeafWidth (b E : Nat) (w : Words) : Prop :=
  Valid b w ∧ canonical w.1 ∧ (w.2 = 0 → w.1 = (0,0)) ∧ magnitude w.1 ≤ E

/-- Only constants in the actual shared DAG need the public bound. -/
def LiteralWidths {J : Nat} (b E : Nat) (literal : ℝ → Words) : {n : Nat} → DAG J n → Prop
  | _, .empty => True
  | _, .snoc d g => LiteralWidths b E literal d ∧
    match g with
    | .constant a _ => LeafWidth b E (literal a)
    | _ => True

/-- Space cap for both scans and final rescaling. The forward exponent
is at most (E+n)*Q. Rescaling introduces the normalized adjoint exponent
at most b+W, one input exponent at most E, and two normalization bits.
Three adjoint magnitudes allow sequential updates at repeated indices. -/
def cap (b W E n Q : Nat) : Nat :=
  3*2^W + 2*scale b + (E+n)*Q + b+W+E+2

/-- A uniform logarithmic width. The bound also covers cap itself. -/
def capBits (b W E n Q : Nat) : Nat :=
  max b (max W (2*Nat.clog 2 (E+n+Q+b+W+2)))+3

/-- Strengthened forward invariant, using actual degrees of each DAG
vertex. It also keeps canonical zero for any zero-valued arithmetic
result, including zero multiplication/division and addition of zeros. -/
def ForwardWidthClaim : Prop :=
  ∀ {J n : Nat} (b E : Nat) (d : DAG J n) (literal : ℝ → Words)
    (input : Fin J → Words),
    LiteralWidths b E literal d → (∀ j, LeafWidth b E (input j)) →
    ∀ i : Fin n, LeafWidth b ((E+n)*d.degrees[i.val])
      (forwardCounted b literal input d).1[i.val]

/-- For the last rescaling provider the normalized adjoint numerator
is bounded by 2^W. This is a physical premise independent of the
mathematical error guarantee. -/
def RescaleWidthClaim : Prop :=
  ∀ (b W E F : Nat) (y x : Words) (t : Parts),
    LeafWidth b F y → LeafWidth b E x → magnitude t ≤ 2^W →
    LeafWidth b (F+b+W+E+2) (rescaleWords (b,scale b,y,t,x)).2

/-- Exact interface discharging the three remaining cap premises of
Evaluates. All analytic premises already coincide with that contract.
Input and literal width proofs are structural finite checks, and need
no mathematical evaluation of an intermediate gate. -/
def SufficientClaim : Prop :=
  ∀ {J : Nat} (b W E : Nat) (c : Circuit J) (literal : ℝ → Words)
    (input : Fin J → Words) (x : Fin J → ℝ),
    1 ≤ b → LeafRep b literal input x → c.SafeAtZero → x ∈ posOrthant →
    LiteralWidths b E literal c.dag → (∀ j, LeafWidth b E (input j)) →
    ∀ Q : Nat, 1 ≤ Q → (∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q) →
    (scale b : ℝ)*((c.formalDegree : ℝ)+2*(c.size : ℝ)*(2/(scale b : ℝ))*Q) ≤ 2^W →
    let C := cap b W E c.size Q
    3*2^W ≤ C ∧ C ≤ 2^(capBits b W E c.size Q) ∧
    (∀ i : Fin c.size, FitsWord C (forwardCounted b literal input c.dag).1[i.val]) ∧
    ∀ j : Fin J, FitsWord C (finiteService b c literal input).gradient[j.val].2

end BlockFlow.Applications.Circuit.Precision.Physical.Width
