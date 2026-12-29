import BlockFlow.Impl.Finite.OuterCursor
import BlockFlow.Impl.Finite.OuterReducedTrim

/-! The refinement service runs on the actual finite trimmed
point and the original active cursor. Its three work meters
remain explicit: structural operations, rational arithmetic
operations, and charged integer program work. -/

namespace BlockFlow.Impl.Finite.Outer

/-- Separate work counts. Rational operations may later receive
a word-width-specific realization cost. Integer work includes
the already charged finite solver and other integer plans. -/
structure FiniteWork where
  structural : ℕ
  rational : ℕ
  integer : ℕ

namespace FiniteWork
/-- Componentwise zero work. -/
def zero : FiniteWork := ⟨0,0,0⟩
/-- Componentwise addition. -/
def add (x y : FiniteWork) : FiniteWork :=
  ⟨x.structural+y.structural,x.rational+y.rational,x.integer+y.integer⟩
/-- Repeat a uniform charge along a bounded execution. -/
def scale (n : ℕ) (x : FiniteWork) : FiniteWork := ⟨n*x.structural,n*x.rational,n*x.integer⟩
/-- Three componentwise upper allowances. -/
def le (x y : FiniteWork) : Prop := x.structural ≤ y.structural ∧ x.rational ≤ y.rational ∧ x.integer ≤ y.integer
instance : LE FiniteWork := ⟨le⟩
instance : Add FiniteWork := ⟨add⟩

-- Sketch: Apply transitivity in each coordinate.
theorem le_trans {x y z : FiniteWork} (h : x ≤ y) (g : y ≤ z) : x ≤ z :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

-- Sketch: Each natural work coordinate is reflexive.
theorem le_refl (x : FiniteWork) : x ≤ x := ⟨le_rfl,le_rfl,le_rfl⟩

-- Sketch: Addition preserves each component bound.
theorem add_le_add {x y z w : FiniteWork} (h : x ≤ y) (g : z ≤ w) : x+z ≤ y+w :=
  ⟨Nat.add_le_add h.1 g.1,Nat.add_le_add h.2.1 g.2.1,Nat.add_le_add h.2.2 g.2.2⟩

-- Sketch: All work coordinates are natural.
theorem zero_le (x : FiniteWork) : zero ≤ x := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

-- Sketch: Sum the three independent natural products.
theorem scale_succ (n : ℕ) (x : FiniteWork) : scale (n+1) x = x+scale n x := by
  change scale (n+1) x = add x (scale n x)
  cases x
  simp [scale,add,Nat.succ_mul,Nat.add_comm]

theorem scale_zero (x : FiniteWork) : scale 0 x=zero := by cases x; simp [scale,zero]

-- Sketch: Associativity of each natural sum.
theorem add_assoc (x y z : FiniteWork) : x+y+z=x+(y+z) := by
  change add (add x y) z = add x (add y z)
  cases x; cases y; cases z; simp [add,Nat.add_assoc]

-- Sketch: The result is unchanged by a zero charge.
theorem add_zero (x : FiniteWork) : x+zero=x := by
  change add x zero = x
  cases x; simp [add,zero]

theorem zero_add (x : FiniteWork) : zero+x=x := by
  change add zero x = x
  cases x; simp [add,zero]

end FiniteWork

/-- Value and actual three-counter charge of a complete call. -/
structure FiniteMeter (A : Type) where
  value : A
  work : FiniteWork

namespace FiniteMeter
variable {A B : Type}
/-- Project a value while retaining its exact work. -/
def map (f : A → B) (x : FiniteMeter A) : FiniteMeter B := ⟨f x.value,x.work⟩
/-- Retain an additional prior work charge, without deleting any
work already performed. -/
def prepend (x : FiniteWork) (y : FiniteMeter A) : FiniteMeter A := ⟨y.value,x+y.work⟩
end FiniteMeter
end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Impl.Finite.Outer
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- Open refinement service. It receives the exact current cursor
and the actual represented output of its conservative trim.
Only the newly refined point is returned; the controller itself
retains the exact stage arrays and decrements the countdown. -/
abbrev FiniteRefine (R : Q → Type) :=
  P.FiniteCursor → PointData P.n P.redEdges P.redEdges →
    Method R (FiniteMeter (Option (PointData P.n P.redEdges P.redEdges)))

/-- Install a returned point at the next refinement countdown. -/
def FiniteCursor.advance (c : P.FiniteCursor) (r : ℕ) (p : PointData P.n P.redEdges P.redEdges) :
    P.FiniteCursor := {c with left := r, point := p}

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : ℕ)

/-- Trim callback premise: the actual finite trimmed point obeys
both the inflated invariant and the old persistent price bound. -/
def FiniteTrimReady (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges) : Prop :=
  let d := P.thresholdProblem F hF hcap
  TrimmedInv (costGrad (P.reduced F hcap).totalCost) 1
    (q.model S (d.schedule.stage c.phase) (5*d.schedule.gamma c.left)) ∧
    q.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) c.phase c.left)

/-- Conditional successful-step law for the actual untruncated
numerical callback. The random service may depend on previous
queries and the freshly observed hierarchy rows. -/
def FiniteRefine.Correct (call : P.FiniteRefine R) (provide : ∀ q, PMF (R q)) (risk : ℝ≥0∞) : Prop :=
  ∀ c q r, c.left=r+1 → P.FiniteLive F hF hcap a g S c → P.FiniteTrimReady F hF hcap a g S c q →
    Almost ((call c q).interpret provide) (fun z => ∃ p, z.value=some p ∧
      P.FiniteLive F hF hcap a g S (FiniteCursor.advance P c r p)) risk

/-- Uniform all-reply work, including calls on malformed or
unreachable numerical states. A bounded implementation may use
pre-execution guards or prefix interruption to establish this. -/
def FiniteRefine.Bounded (call : P.FiniteRefine R) (B : FiniteWork) : Prop :=
  ∀ c q, (call c q).Ensures (fun z => z.work ≤ B)

/-- Conditional work theorem restricted to a represented live
cursor and its valid actual trim. Useful for arithmetic width
bounds; an all-path cost proof requires an independent guard
or all-reply size argument. -/
def FiniteRefine.BoundedOn (call : P.FiniteRefine R) (B : FiniteWork) : Prop :=
  ∀ c q, 0 < c.left → P.FiniteLive F hF hcap a g S c → P.FiniteTrimReady F hF hcap a g S c q →
    (call c q).Ensures (fun z => z.work ≤ B)

/-- At a live cursor the actual singleton trim returns a
represented valid post-trim point, with unchanged prices. -/
-- Sketch: The public bit count supplies the exact bisection depth;
-- apply the checked singleton trim theorem with the live price reserve.
theorem finiteTrim_ready (b : P.Setup) (hb : Setup.Rep P F b)
    (hS : BlockFlow.Ipm.GridTrim.sharpGrid P.decisionScale ≤ S) (c : P.FiniteCursor)
    (hs : P.FiniteLive F hF hcap a g S c) :
    ∃ q, (singletonTrimPlan c.point S (75*b.ell+3)).value=some q ∧
      P.FiniteTrimReady F hF hcap a g S c q := by
  have he : 75*b.ell+3=BlockFlow.Ipm.GridTrim.depth P.decisionScale := by rw [hb.bits]; rfl
  rw [he]
  exact P.singletonTrim_correct F hcap hF c.point S hS hs.1 hs.2.2

end BlockFlow.MaxFlow.Input
