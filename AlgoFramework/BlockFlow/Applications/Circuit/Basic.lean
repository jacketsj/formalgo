import BlockFlow.Core.Problem

/-! # Topologically indexed algebraic circuits

Each gate is stored once in a topological sequence. Its operands
refer to earlier vertices by finite indices, so a computed vertex
may be shared by arbitrarily many later gates, including both
operands of a gate. A circuit designates one output vertex.
The denominator of a division is the second operand explicitly.
-/
namespace BlockFlow.Applications.Circuit

/-- A vertex whose incoming edges address the preceding n vertices.
Constant sources carry their required nonnegativity certificate. -/
inductive Gate (J n : ℕ) where
  | input (j : Fin J)
  | constant (a : ℝ) (nonneg : 0 ≤ a)
  | add (left right : Fin n)
  | mul (left right : Fin n)
  | div (numerator denominator : Fin n)

variable {J n : ℕ}

namespace Gate

/-- Evaluate one vertex using the already computed shared table. -/
noncomputable def eval (g : Gate J n) (x : Fin J → ℝ) (v : Vector ℝ n) : ℝ :=
  match g with
  | .input j => x j
  | .constant a _ => a
  | .add i j => v[i.val] + v[j.val]
  | .mul i j => v[i.val] * v[j.val]
  | .div i j => v[i.val] / v[j.val]

/-- Real division is total in Lean. This predicate separately
expresses that execution never divides by zero. -/
def Defined (g : Gate J n) (v : Vector ℝ n) : Prop :=
  match g with
  | .div _ j => v[j.val] ≠ 0
  | _ => True

/-- Formal degree at one vertex, as in paper §8. -/
def degree (g : Gate J n) (v : Vector ℕ n) : ℕ :=
  match g with
  | .input _ => 1
  | .constant _ _ => 1
  | .add i j => max v[i.val] v[j.val]
  | .mul i j => v[i.val] + v[j.val]
  | .div i j => v[i.val] + v[j.val]

end Gate

/-- A topological gate sequence. Each new vertex can refer to any
earlier vertex, without expanding its defining subcircuit. -/
inductive DAG (J : ℕ) : ℕ → Type where
  | empty : DAG J 0
  | snoc {n : ℕ} (earlier : DAG J n) (gate : Gate J n) : DAG J (n+1)

namespace DAG

/-- Forward evaluation stores exactly one scalar per vertex. -/
noncomputable def values : {n : ℕ} → DAG J n → (Fin J → ℝ) → Vector ℝ n
  | _, .empty, _ => #v[]
  | _, .snoc earlier gate, x =>
    let v := earlier.values x
    v.push (gate.eval x v)

/-- Every division gate encountered in the whole DAG is defined,
including gates not used by the designated output. -/
def Defined : {n : ℕ} → DAG J n → (Fin J → ℝ) → Prop
  | _, .empty, _ => True
  | _, .snoc earlier gate, x => earlier.Defined x ∧ gate.Defined (earlier.values x)

def degrees : {n : ℕ} → DAG J n → Vector ℕ n
  | _, .empty => #v[]
  | _, .snoc earlier gate =>
    let v := earlier.degrees
    v.push (gate.degree v)

@[simp] theorem values_last (d : DAG J n) (g : Gate J n) (x : Fin J → ℝ) :
    ((d.snoc g).values x)[n] = g.eval x (d.values x) := by
  simp [values]

@[simp] theorem values_prior (d : DAG J n) (g : Gate J n) (x : Fin J → ℝ) (i : Fin n) :
    ((d.snoc g).values x)[i.val] = (d.values x)[i.val] := by
  simp [values,Vector.getElem_push_lt i.isLt]

@[simp] theorem degrees_last (d : DAG J n) (g : Gate J n) :
    (d.snoc g).degrees[n] = g.degree d.degrees := by
  simp [degrees]

@[simp] theorem degrees_prior (d : DAG J n) (g : Gate J n) (i : Fin n) :
    (d.snoc g).degrees[i.val] = d.degrees[i.val] := by
  simp [degrees,Vector.getElem_push_lt i.isLt]

end DAG
end BlockFlow.Applications.Circuit

namespace BlockFlow.Applications

/-- A nonempty topologically indexed circuit with a designated output. -/
structure Circuit (J : ℕ) where
  size : ℕ
  dag : Circuit.DAG J size
  out : Fin size

namespace Circuit

variable {J : ℕ}

noncomputable def cost (c : Circuit J) (x : Fin J → ℝ) : ℝ :=
  (c.dag.values x)[c.out.val]

def SafeAtZero (c : Circuit J) : Prop := c.dag.Defined (fun _ => 0)

def formalDegree (c : Circuit J) : ℕ := c.dag.degrees[c.out.val]

end Circuit
end BlockFlow.Applications
