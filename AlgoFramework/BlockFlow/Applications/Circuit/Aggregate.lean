import BlockFlow.Applications.Circuit.AggregateAppend
import BlockFlow.Applications.Circuit.Flow

/-! # Aggregate a block circuit family into one reusable circuit

Start with a constant zero gate. For each block append its existing
topological sequence, then one addition gate combining the retained
sum with the new designated output. Only the added sequence is
traversed. The empty family is represented by the initial zero gate.
-/
namespace BlockFlow.Applications.Circuit

variable {J K : ℕ}

/-- The zero seed gives a designated output also for an empty family. -/
def sumZero (J : ℕ) : Circuit J :=
  ⟨1, DAG.empty.snoc (.constant 0 (by norm_num)), 0⟩

/-- Append the new circuit and sum the two designated outputs. -/
def sumPair (c d : Circuit J) : Circuit J :=
  ⟨c.size+d.size+1,
    (c.dag.append d.dag).snoc (.add (Fin.castAdd d.size c.out) (Fin.natAdd c.size d.out)),
    Fin.last (c.size+d.size)⟩

@[simp] theorem sumZero_cost (x : Fin J → ℝ) : (sumZero J).cost x = 0 := by
  rfl

theorem sumZero_safe (J : ℕ) : (sumZero J).SafeAtZero := by
  exact ⟨trivial,trivial⟩

-- Sketch: The two inputs of the final sum gate read the
-- independent designated outputs at their retained indices.
theorem sumPair_cost (c d : Circuit J) (x : Fin J → ℝ) :
    (sumPair c d).cost x = c.cost x+d.cost x := by
  change (((c.dag.append d.dag).snoc (.add (Fin.castAdd d.size c.out)
    (Fin.natAdd c.size d.out))).values x)[c.size+d.size] = _
  rw [DAG.values_last]
  exact congrArg₂ (·+·) (DAG.append_prefix _ _ x c.out) (DAG.append_suffix _ _ x d.out)

theorem sumPair_safe (c d : Circuit J) (hc : c.SafeAtZero) (hd : d.SafeAtZero) :
    (sumPair c d).SafeAtZero :=
  ⟨(DAG.append_defined _ _ _).mpr ⟨hc,hd⟩,trivial⟩

/-- Fold over blocks in the supplied order, retaining the already
appended accumulator. Each step adds exactly one sum gate. -/
def sumFrom : Circuit J → List (Circuit J) → Circuit J
  | acc, [] => acc
  | acc, c::cs => sumFrom (sumPair acc c) cs

-- Sketch: The size of the accumulator grows by the added circuit
-- size and one gate, independently of the existing accumulator.
theorem sumFrom_size (acc : Circuit J) (cs : List (Circuit J)) :
    (sumFrom acc cs).size = acc.size+cs.length+(cs.map Circuit.size).sum := by
  induction cs generalizing acc with
  | nil => simp [sumFrom]
  | cons c cs ih => simp only [sumFrom,ih,List.length_cons,List.map_cons,List.sum_cons,sumPair]; omega

theorem sumFrom_cost (acc : Circuit J) (cs : List (Circuit J)) (x : Fin J → ℝ) :
    (sumFrom acc cs).cost x = acc.cost x+(cs.map (fun c => c.cost x)).sum := by
  induction cs generalizing acc with
  | nil => simp [sumFrom]
  | cons c cs ih => simp only [sumFrom,ih,List.map_cons,List.sum_cons,sumPair_cost,add_assoc]

theorem sumFrom_safe (acc : Circuit J) (cs : List (Circuit J)) (ha : acc.SafeAtZero)
    (hs : ∀ c ∈ cs, c.SafeAtZero) : (sumFrom acc cs).SafeAtZero := by
  induction cs generalizing acc with
  | nil => exact ha
  | cons c cs ih =>
    exact ih (sumPair acc c) (sumPair_safe acc c ha (hs c List.mem_cons_self))
      (fun d hd => hs d (List.mem_cons_of_mem _ hd))

/-- Full sum of the supplied block circuits in their index order. -/
def aggregate {key : Fin J → Fin K} (C : ∀ B, BlockCost key B) : Circuit J :=
  sumFrom (sumZero J) (List.ofFn fun B => (C B).circuit)

/-- Exact gate count; no operand subcircuit is copied per use. -/
theorem aggregate_size {key : Fin J → Fin K} (C : ∀ B, BlockCost key B) :
    (aggregate C).size = 1+K+∑ B, (C B).circuit.size := by
  rw [aggregate,sumFrom_size,List.length_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

theorem aggregate_size_le {key : Fin J → Fin K} (C : ∀ B, BlockCost key B) :
    (aggregate C).size ≤ 1+K+∑ B, (C B).circuit.size :=
  (aggregate_size C).le

theorem aggregate_cost {key : Fin J → Fin K} (C : ∀ B, BlockCost key B) :
    (aggregate C).cost = fun x => ∑ B, (C B).circuit.cost x := by
  funext x
  rw [aggregate,sumFrom_cost,sumZero_cost,zero_add,List.map_ofFn,List.sum_ofFn]
  rfl

theorem aggregate_safe {key : Fin J → Fin K} (C : ∀ B, BlockCost key B) :
    (aggregate C).SafeAtZero := by
  apply sumFrom_safe _ _ (sumZero_safe J)
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact (C i).safe

end BlockFlow.Applications.Circuit
