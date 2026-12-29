import Engine.RationalIndexFoldWord
import Engine.Coordinates
import Engine.PlanAllocation

/-! Batch exact rational reductions over shared immutable storage.
A row header selects one view of a common array frame. A separate
observation restores that frame at row exit. The large arrays need
no copy between adjacent rows. The terminal scalar query and every
indexed accumulator update invoke the guarded rational service. -/

namespace Engine.RationalWords.RowBatch

abbrev Env (P R : Type) := Nat × P × Nat × List R
abbrev Input (P R : Type) := Env P R × List IndexFold.Acc
abbrev State (P R : Type) := Engine.IndexedController.State (Env P R) (List IndexFold.Acc)
abbrev Saved (R : Type) := (Nat × List R) × List IndexFold.Acc × Nat
abbrev Restore (P R : Type) := Env P R × List IndexFold.Acc × Nat × Nat

variable {P R V : Type} [Inhabited R]
variable (size : V → Nat) (term : V → Nat → Nat × Words)
variable (view : P → R → V) (restore : V → P) (post : R → Words → Service.Query)

def header (p : Env P R) (i : Nat) : R := Engine.Coordinates.read p.2.2.2 i

def rowInput (p : Env P R) (i : Nat) : IndexFold.Input V :=
  ((p.1, view p.2.1 (header p i)), (1, zero))

def rowResult (p : Env P R) (i : Nat) : IndexFold.Acc :=
  let r := IndexFold.output size term (rowInput view p i)
  let y := Guard.run (p.1, post (header p i) r.2)
  (min r.1 y.1, y.2.1)

def step (p : Env P R) (a : List IndexFold.Acc) (i : Nat) : List IndexFold.Acc :=
  a.set i (rowResult size term view post p i)

def price (z : State P R) : Nat :=
  IndexFold.work size (rowInput view z.1.1 z.2) +
    Guard.work (z.1.1.1, 0, zero, zero) + 3

private def prepare (z : State P R) : IndexFold.Input V × Saved R :=
  (rowInput view z.1.1 z.2, z.1.1.2.2, z.1.2, z.2)

private def finishInput (z : IndexFold.Input V × Saved R) : Guard.Input × Restore P R :=
  let p := (z.1.1.1, restore z.1.1.2, z.2.1)
  let q := post (header p z.2.2.2) z.1.2.2
  ((p.1,q), p,z.2.2.1,z.1.2.1,z.2.2.2)

private def finish (z : Service.Reply × Restore P R) : State P R :=
  ((z.2.1, z.2.2.1.set z.2.2.2.2 (min z.2.2.2.1 z.1.1, z.1.2.1)), z.2.2.2.2+1)

/-- Retained row reduction, with the cost of the checked loop. -/
def keepRowPlan : Algorithm (fun x : IndexFold.Input V => (x.1, IndexFold.output size term x)) :=
  ⟨IndexFold.keepController size term, IndexFold.work size, IndexFold.keepSolves size term⟩

/-- Both row stages move the immutable graph into the called region and
back. The saved frame contains only other arrays and the cursor. -/
def nextPlan (hrestore : ∀ p r, restore (view p r) = p) :
    Algorithm (Engine.IndexedController.next (step size term view post)) :=
  (((((keepRowPlan size term).first (Saved R)).prepare (prepare view)).map
    (finishInput restore post)).thenDo (Guard.plan.first (Restore P R))).map finish |>.congr
    (by intro z; simp [prepare, finishInput, finish, Engine.IndexedController.next,
      step, rowResult, rowInput, hrestore])

theorem nextPlan_cost (hrestore : ∀ p r, restore (view p r) = p) (z : State P R) :
    (nextPlan size term view restore post hrestore).cost z ≤ price size view z := by
  let r := IndexFold.output size term (rowInput view z.1.1 z.2)
  let req : Guard.Input := (z.1.1.1, post (header z.1.1 z.2) r.2)
  have hg := Guard.plan_cost req
  change 1 + IndexFold.work size (rowInput view z.1.1 z.2) + 1 + Guard.plan.cost req + 1 ≤ _
  unfold price
  change Guard.plan.cost req ≤ Guard.work (z.1.1.1, 0, zero, zero) at hg
  omega

def body : Kernel (State P R) (State P R) :=
  Kernel.call (Engine.IndexedController.next (step size term view post)) (price size view)

theorem expansion (hrestore : ∀ p r, restore (view p r) = p) :
    Kernel.Expansion (body size term view post) (nextPlan size term view restore post hrestore).kernel 1 where
  run x y k h := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,j,hz,rfl,hj⟩ := (nextPlan size term view restore post hrestore).correct x
    exact ⟨j,hz,by have := nextPlan_cost size term view restore post hrestore x; omega⟩

def output (x : Input P R) : Input P R :=
  (x.1, (List.range x.1.2.2.1).foldl (step size term view post x.1) x.2)

def controller : Kernel (Input P R) (Input P R) :=
  Engine.IndexedController.controller id (fun p => p.2.2.1)
    (step size term view post) (price size view) id

def work (x : Input P R) : Nat :=
  ((List.range x.1.2.2.1).map (fun i => price size view ((x.1,x.2),i) + 2)).sum + 3

theorem solves : (controller size term view post).Solves
    (fun x y => y = output size term view post x) (work size view) := by
  exact Engine.IndexedController.solves id (fun p : Env P R => p.2.2.1)
    (step size term view post) (price size view) id

theorem rowResult_within (p : Env P R) (i : Nat) :
    Guard.within p.1 (rowResult size term view post p i).2 := Guard.run_within _

private theorem service_flag_le (q : Service.Query) : (Service.reply q).1 ≤ 1 := by
  unfold Service.reply
  by_cases h0 : q.1 = 0
  · simp_all [Service.scalar]
  by_cases h1 : q.1 = 1
  · simp_all [Service.scalar]
  by_cases h2 : q.1 = 2
  · simp_all [Service.scalar]
  by_cases h3 : q.1 = 3
  · simp_all [Service.scalar]
  by_cases h4 : q.1 = 4
  · simp_all [Service.scalar]
  by_cases h5 : q.1 = 5
  · simp_all [Service.scalar]
  by_cases h6 : q.1 = 6
  · simp_all [Service.comparison]
  · simp_all [Service.failure]

theorem rowResult_flag_le (p : Env P R) (i : Nat) :
    (rowResult size term view post p i).1 ≤ 1 := by
  apply le_trans (min_le_right _ _)
  unfold Guard.run Guard.observe
  split
  · exact service_flag_le _
  · simp [Service.failure]

/-- Process each stored row exactly once. A result array of the right
length contains the row results in header order at termination. -/
theorem output_rows (x : Input P R) (h : x.2.length = x.1.2.2.1) :
    (output size term view post x).2 =
      (List.range x.1.2.2.1).map (rowResult size term view post x.1) := by
  have aux (i : Nat) (hi : i ≤ x.2.length) :
      (List.range i).foldl (step size term view post x.1) x.2 =
        (List.range i).map (rowResult size term view post x.1) ++ x.2.drop i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), step, List.set_append_right _ _ (by simp)]
      simp only [List.length_map,List.length_range,Nat.sub_self,List.map_append,List.map_cons,
        List.map_nil]
      rw [List.drop_eq_getElem_cons (by omega : i < x.2.length)]
      simp [List.set,List.append_assoc]
  unfold output
  rw [aux _ (by omega)]
  simp [← h]

def volume (x : Input P R) : Nat :=
  ((List.range x.1.2.2.1).map (fun i => size (view x.1.2.1 (header x.1 i)))).sum

/-- Every row contributes its own indexed scan work and one final
scalar query. The bound charges the actual sparse volume. -/
theorem work_eq (x : Input P R) : work size view x =
    volume size view x * (Guard.work (x.1.1, 0, zero, zero) + 4) +
      x.1.2.2.1 * (Guard.work (x.1.1, 0, zero, zero) + 8) + 3 := by
  let g := Guard.work (x.1.1, 0, zero, zero)
  have aux (is : List Nat) :
      (is.map (fun i => price size view ((x.1,x.2),i) + 2)).sum =
        (is.map (fun i => size (view x.1.2.1 (header x.1 i)))).sum * (g+4) +
          is.length * (g+8) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      unfold price IndexFold.work rowInput
      change size (view x.1.2.1 (header x.1 i)) * (g+4) + 3 + g + 3 + 2 + _ = _
      ring
  unfold work volume
  rw [aux,List.length_range]

/-- Allocate one fixed-width result row per supplied header. This is
separate from the row callback and charged once. -/
def allocatePlan : Algorithm (fun p : Env P R =>
    (p,List.replicate p.2.2.1 (default : IndexFold.Acc))) :=
  Algorithm.appendRowsDefault IndexFold.Acc (fun p : Env P R => p.2.2.1)

end Engine.RationalWords.RowBatch
