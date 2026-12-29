import BlockFlow.Applications.Circuit.Locality
import BlockFlow.Ipm.Nonlinear.CostTable.LocalCost

/-! # Localizing circuit input vertices

Only input vertices need reindexing. The supplied inverse-rank
table is read once per such gate. Earlier-gate references and
sharing are retained verbatim. One charged topology traversal
produces a circuit whose actual input and gradient tables have
the local block dimension, including zero-dimensional blocks. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Ipm.Nonlinear.CostTable

variable {J K n : Nat} {L : Layout J K} {key : Fin J→Fin K}
  (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks) (B : Fin K)

def renameGate (g : Gate J n) (hs : g.Supported {j | key j=B}) : Gate (width L B) n :=
  match g with
  | .input j => .input (localIndex h ranks hr B j hs)
  | .constant a ha => .constant a ha
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .div i j => .div i j

-- Sketch: Input lookup uses the exact prepared inverse rank;
-- constant and predecessor-only gates are unchanged.
theorem renameGate_eval (g : Gate J n) (hs : g.Supported {j | key j=B})
    (u : Fin (width L B)→ℝ) (v : Vector ℝ n) :
    (renameGate h ranks hr B g hs).eval u v=g.eval (replace h ranks hr B (fun _=>1) u) v := by
  cases g with
  | input j =>
    change key j=B at hs
    simp [renameGate,Gate.eval,replace,hs]
  | constant a ha => rfl
  | add i j => rfl
  | mul i j => rfl
  | div i j => rfl

theorem renameGate_defined (g : Gate J n) (hs : g.Supported {j | key j=B}) (v : Vector ℝ n) :
    (renameGate h ranks hr B g hs).Defined v ↔ g.Defined v := by cases g <;> rfl

/-- Visit each original gate once, retaining one local gate for
it. Six operations per gate cover dispatch, local rank or copied
operand reads, and appending a single vertex. -/
def dagPlan : {n : Nat} → (d : DAG J n) → d.Supported {j | key j=B} → Charged (DAG (width L B) n)
  | _,.empty,_ => Charged.free .empty
  | _,.snoc d g,hs => (dagPlan d hs.1).thenDo fun earlier=>
      Charged.pay 6 (.snoc earlier (renameGate h ranks hr B g hs.2))

theorem dagPlan_cost (d : DAG J n) (hs : d.Supported {j | key j=B}) :
    (dagPlan h ranks hr B d hs).cost=6*n := by
  induction d with
  | empty => rfl
  | snoc d g ih => simp [dagPlan,ih,Nat.mul_succ]

-- Sketch: Induct on the shared DAG. The earlier value tables
-- agree, and each appended gate has exactly the same observation.
theorem dagPlan_values (d : DAG J n) (hs : d.Supported {j | key j=B}) (u : Fin (width L B)→ℝ) :
    (dagPlan h ranks hr B d hs).value.values u=d.values (replace h ranks hr B (fun _=>1) u) := by
  induction d with
  | empty => rfl
  | snoc d g ih =>
    simp only [dagPlan,Charged.thenDo_value,Charged.pay_value,DAG.values]
    rw [ih hs.1,renameGate_eval]

-- Sketch: Definedness is the conjunction of earlier definedness
-- and the denominator test on the earlier shared table. Both are
-- preserved by exactly the same local reindexing.
theorem dagPlan_defined (d : DAG J n) (hs : d.Supported {j | key j=B}) (u : Fin (width L B)→ℝ) :
    (dagPlan h ranks hr B d hs).value.Defined u ↔ d.Defined (replace h ranks hr B (fun _=>1) u) := by
  induction d with
  | empty => rfl
  | snoc d g ih =>
    simp only [dagPlan,Charged.thenDo_value,Charged.pay_value,DAG.Defined]
    rw [ih hs.1,dagPlan_values h ranks hr B d hs.1 u,renameGate_defined]

private theorem defined_congr (d : DAG J n) (s : Set (Fin J)) (hs : d.Supported s)
    {x y : Fin J→ℝ} (he : ∀ j∈s,x j=y j) : d.Defined x ↔ d.Defined y := by
  induction d with
  | empty => rfl
  | snoc d g ih =>
    simp only [DAG.Defined]
    rw [ih hs.1,d.values_congr s hs.1 he]

/-- The physically smaller circuit, prepared once for a block. -/
def localize (c : BlockCost key B) : Charged (Circuit (width L B)) :=
  (dagPlan h ranks hr B c.circuit.dag c.support).thenDo fun d=>
    Charged.pay 1 ⟨c.circuit.size,d,c.circuit.out⟩

theorem localize_size (c : BlockCost key B) : (localize h ranks hr B c).value.size=c.circuit.size := rfl

theorem localize_cost (c : BlockCost key B) : (localize h ranks hr B c).cost=6*c.circuit.size+1 := by
  simp [localize,dagPlan_cost]

theorem localize_value (c : BlockCost key B) (u : Fin (width L B)→ℝ) :
    (localize h ranks hr B c).value.cost u=c.circuit.cost (replace h ranks hr B (fun _=>1) u) := by
  unfold localize Circuit.cost
  simp only [Charged.thenDo_value,Charged.pay_value]
  exact congrArg (fun v : Vector ℝ c.circuit.size=>v[c.circuit.out.val])
    (dagPlan_values h ranks hr B c.circuit.dag c.support u)

-- Sketch: The original circuit is defined at zero. Its supported
-- inputs still equal zero in the local zero extension, so even
-- unused division vertices remain defined in the smaller circuit.
theorem localize_safe (c : BlockCost key B) : (localize h ranks hr B c).value.SafeAtZero := by
  unfold localize Circuit.SafeAtZero
  simp only [Charged.thenDo_value,Charged.pay_value]
  rw [dagPlan_defined]
  apply (defined_congr c.circuit.dag _ c.support (x:=fun _=>0) (y:=replace h ranks hr B (fun _=>1) fun _=>0) ?_).mp c.safe
  intro j hj
  change key j=B at hj
  simp [replace,hj]

end BlockFlow.Applications.Circuit.Local
