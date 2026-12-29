import BlockFlow.Ipm.Nonlinear.Stage.Status
import BlockFlow.Applications.Power.Arithmetic.Binary

/-!
# Opaque stage and point fields

Keep the stage's initial scalar coefficients and actual iterate in
represented arrays. Index gathers over the three coordinate (or
price) families are explicit and their arithmetic work is summed.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec Driver Loop

/-- Gather three disjoint indexed families. -/
def gather3 {V A : Type} [Inhabited A] {n m J : ℕ}
    (f : (Fin n ⊕ Fin m ⊕ Fin J) → Method (OpRet V) A) :
    Method (OpRet V) ((Fin n ⊕ Fin m ⊕ Fin J) → A) := do
  let a ← Method.gather (fun i => f (.inl i))
  let b ← Method.gather (fun j => f (.inr (.inl j)))
  let c ← Method.gather (fun g => f (.inr (.inr g)))
  pure (Sum.elim a (Sum.elim b c))

-- Sketch: Each returned family is the exact indexed gather.
theorem gather3_eval {A : Type} [Inhabited A] {n m J : ℕ}
    (f : (Fin n ⊕ Fin m ⊕ Fin J) → Method (OpRet ℝ) A) :
    evalExact (gather3 f) = fun j => evalExact (f j) := by
  simp only [gather3,evalExact_bind,eval_gather,evalExact_pure]
  funext j
  rcases j with j|j|j <;> rfl

-- Sketch: Sum the three independent uniform indexed-gather fees.
theorem gather3_within {V A : Type} [Inhabited A] {n m J : ℕ}
    (f : (Fin n ⊕ Fin m ⊕ Fin J) → Method (OpRet V) A) (hCost B : ℕ)
    (hf : ∀ j,(f j).Within (opFee hCost) B) :
    (gather3 f).Within (opFee hCost) ((n+m+J)*B) := by
  unfold gather3
  refine ((gather_within (fun i : Fin n => hf (.inl i))).bind (m := m*B+J*B) ?_).mono ?_
  · intro a
    refine (gather_within (fun j : Fin m => hf (.inr (.inl j)))).bind (m := J*B) ?_
    intro b
    exact (gather_within (fun j : Fin J => hf (.inr (.inr j)))).bind (m := 0)
      (fun _ => Method.within_pure _ _)
  · rw [Nat.add_mul,Nat.add_mul]
    omega

/-- Two actual numeric stage fields over an opaque scalar interface. -/
structure Params (I : BlockInstance) (V : Type) where
  tau : V
  c : I.Coord → V

/-- Numerical fields of an active state. -/
structure Point (I : BlockInstance) (V : Type) where
  X : I.Coord → V
  y : I.Row → V
  st : Params I V
  gamma : V

/-- Mathematical views of the opaque field records at real scalars. -/
def Params.real {I : BlockInstance} (s : Params I ℝ) : I.Stage := ⟨s.tau,s.c⟩
def Params.ofReal {I : BlockInstance} (s : I.Stage) : Params I ℝ := ⟨s.tau,s.c⟩
def Point.real {I : BlockInstance} (s : Point I ℝ) : IpmState I := ⟨s.X,s.y,s.st.real,s.gamma⟩
def Point.ofReal {I : BlockInstance} (s : IpmState I) : Point I ℝ := ⟨s.X,s.y,Params.ofReal s.st,s.Γ⟩

@[simp] theorem Params.real_ofReal {I : BlockInstance} (s : I.Stage) : (ofReal s).real=s := by cases s; rfl
@[simp] theorem Point.real_ofReal {I : BlockInstance} (s : IpmState I) : (ofReal s).real=s := by cases s; rfl

end BlockFlow.Ipm.Nonlinear.Stage
