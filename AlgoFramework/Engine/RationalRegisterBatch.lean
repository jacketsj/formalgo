import Engine.RationalRegistersSafety
import Engine.PlanAllocation

/-! Run a fixed rational circuit once per row of a shared input frame.
The immutable input arrays and instruction table stay resident. A
single scratch register bank is refilled in place at each row, and a
single allocated result row receives the caller's observation. -/
namespace Engine.RationalWords.RegisterBatch

abbrev Env (P R : Type) := Nat × P × Nat × List R
abbrev Static (P R : Type) := Env P R × List Registers.Instruction
abbrev Buffers (B : Type) := List Words × List B
abbrev Input (P R B : Type) := Static P R × Buffers B
abbrev State (P R B : Type) := Engine.IndexedController.State (Static P R) (Buffers B)
abbrev SavedLoad (R B : Type) := Nat × Nat × List R × List Registers.Instruction × List B × Nat
abbrev SavedRun (P R B : Type) := Env P R × List B × Nat

variable {P R B : Type} [Inhabited R]
variable (nt nr : Nat) (field : P → R → Nat → Words) (observe : Registers.Acc → B)

def header (p : Env P R) (i : Nat) : R := Engine.Coordinates.read p.2.2.2 i

def loadInput (s : Static P R) (regs : List Words) (i : Nat) : (P×R) × List Words :=
  ((s.1.2.1,header s.1 i),regs)

def registerInput (s : Static P R) (regs : List Words) (i : Nat) : Registers.Input :=
  ((s.1.1,nt,s.2),(1,(Registers.load nr (fun a : P×R => field a.1 a.2) (loadInput s regs i)).2))

def rowRun (s : Static P R) (regs : List Words) (i : Nat) : Registers.Input :=
  Registers.output (registerInput nt nr field s regs i)

def step (s : Static P R) (b : Buffers B) (i : Nat) : Buffers B :=
  let r := rowRun nt nr field s b.1 i
  (r.2.2,b.2.set i (observe r.2))

def price (z : State P R B) : Nat := 2*nr+3 + Registers.work
  ((z.1.1.1.1,nt,z.1.1.2),(1,z.1.2.1)) + 3

private def prepare (z : State P R B) : ((P×R) × List Words) × SavedLoad R B :=
  (loadInput z.1.1 z.1.2.1 z.2,z.1.1.1.1,z.1.1.1.2.2.1,z.1.1.1.2.2.2,
    z.1.1.2,z.1.2.2,z.2)

private def makeRun (z : ((P×R) × List Words) × SavedLoad R B) : Registers.Input × SavedRun P R B :=
  (((z.2.1,nt,z.2.2.2.2.1),(1,z.1.2)),
    (z.2.1,z.1.1.1,z.2.2.1,z.2.2.2.1),z.2.2.2.2.2.1,z.2.2.2.2.2.2)

private def finish (z : Registers.Input × SavedRun P R B) : State P R B :=
  (((z.2.1,z.1.1.2.2),(z.1.2.2,z.2.2.1.set z.2.2.2 (observe z.1.2))),z.2.2.2+1)

private def registerPlan : Algorithm Registers.output :=
  ⟨Registers.controller,Registers.work,Registers.solves⟩

def nextPlan : Algorithm (Engine.IndexedController.next (step nt nr field observe)) :=
  (((((Registers.loadPlan nr (fun a : P×R => field a.1 a.2)).first (SavedLoad R B)).prepare
    prepare).map (makeRun nt)).thenDo (registerPlan.first (SavedRun P R B))).map (finish observe) |>.congr
    (by intro z; simp [prepare,makeRun,finish,Engine.IndexedController.next,step,rowRun,registerInput,
      loadInput,Registers.output,Registers.load])

theorem nextPlan_cost (z : State P R B) :
    (nextPlan nt nr field observe).cost z ≤ price nt nr z := by
  change 1+(2*nr+3)+1+Registers.work (registerInput nt nr field z.1.1 z.1.2.1 z.2)+1 ≤ _
  unfold price Registers.work registerInput
  dsimp only
  omega

def body : Kernel (State P R B) (State P R B) :=
  Kernel.call (Engine.IndexedController.next (step nt nr field observe)) (price nt nr)

theorem expansion : Kernel.Expansion (body nt nr field observe) (nextPlan nt nr field observe).kernel 1 where
  run x y k h := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,j,hz,rfl,hj⟩ := (nextPlan nt nr field observe).correct x
    exact ⟨j,hz,by have := nextPlan_cost nt nr field observe x; omega⟩

def output (x : Input P R B) : Input P R B :=
  (x.1,(List.range x.1.1.2.2.1).foldl (step nt nr field observe x.1) x.2)
def controller : Kernel (Input P R B) (Input P R B) :=
  Engine.IndexedController.controller id (fun s => s.1.2.2.1) (step nt nr field observe) (price nt nr) id

def work (x : Input P R B) : Nat := x.1.1.2.2.1 *
  (2*nr+3 + nt*(Guard.work (x.1.1.1,0,zero,zero)+4)+3+5)+3

theorem solves : (controller nt nr field observe).Solves
    (fun x y => y = output nt nr field observe x) (work nt nr) := by
  apply (Engine.IndexedController.solves id (fun s => s.1.2.2.1)
    (step nt nr field observe) (price nt nr) id).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge price work Registers.work
  simp only [id_eq,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.add_assoc]
  exact le_rfl

/-- The physical scratch bank always retains its original length. -/
theorem step_length (s : Static P R) (b : Buffers B) (i : Nat) :
    (step nt nr field observe s b i).1.length = b.1.length := by
  change (Registers.output (registerInput nt nr field s b.1 i)).2.2.length = _
  rw [Registers.output_length]
  exact Registers.load_length nr (fun a : P×R => field a.1 a.2) (loadInput s b.1 i)

/-- With an exactly sized scratch bank, the output of one circuit is
independent of all its previous scratch values. -/
def rowResult (s : Static P R) (i : Nat) : B :=
  observe (Registers.output ((s.1.1,nt,s.2),(1,(List.range nr).map
    (field s.1.2.1 (header s.1 i))))).2

theorem step_result (s : Static P R) (b : Buffers B) (i : Nat) (h : b.1.length = nr) :
    (step nt nr field observe s b i).2 = b.2.set i (rowResult nt nr field observe s i) := by
  unfold step rowRun registerInput rowResult
  rw [Registers.load_eq _ _ _ h]
  rfl

/-- Exact table observation after the batch. The result order is the
input header order, and the scratch bank can be reused independently
of its previous contents. -/
theorem output_rows (x : Input P R B) (hs : x.2.1.length = nr)
    (hr : x.2.2.length = x.1.1.2.2.1) :
    (output nt nr field observe x).2.2 =
      (List.range x.1.1.2.2.1).map (rowResult nt nr field observe x.1) := by
  have aux (i : Nat) (hi : i ≤ x.2.2.length) :
      ((List.range i).foldl (step nt nr field observe x.1) x.2).1.length = nr ∧
      ((List.range i).foldl (step nt nr field observe x.1) x.2).2 =
        (List.range i).map (rowResult nt nr field observe x.1) ++ x.2.2.drop i := by
    induction i with
    | zero => simp [hs]
    | succ i ih =>
      obtain ⟨hs',hr'⟩ := ih (by omega)
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      refine ⟨(step_length nt nr field observe _ _ _).trans hs',?_⟩
      rw [step_result nt nr field observe _ _ _ hs',hr',List.set_append_right _ _ (by simp)]
      simp only [List.length_map,List.length_range,Nat.sub_self,List.map_append,List.map_cons,List.map_nil]
      rw [List.drop_eq_getElem_cons (by omega : i < x.2.2.length)]
      simp [List.set,List.append_assoc]
  unfold output
  rw [(aux _ (by omega)).2]
  simp [← hr]

variable [Inhabited B] (instrAt : Nat → Registers.Instruction)

/-- Allocate and fill the immutable instruction tape, then allocate
one scratch bank and the result table. None is reallocated per row. -/
def allocated (x : Env P R) : Input P R B :=
  ((x,(List.range nt).map instrAt),(List.replicate nr default,List.replicate x.2.2.1 default))

def allocatePlan : Algorithm (allocated (P := P) (R := R) (B := B) nt nr instrAt) :=
  (((Algorithm.fillRows (fun _ : Env P R => nt) (fun _ i => instrAt i)).thenDo
    (Algorithm.appendRowsDefault Words (fun _ : Static P R => nr))).thenDo
    (Algorithm.appendRowsDefault B (fun x : Static P R × List Words => x.1.1.2.2.1))).map
    (fun z => (z.1.1,z.1.2,z.2))

def build (x : Env P R) : Input P R B :=
  output nt nr field observe (allocated nt nr instrAt x)

def buildWork (x : Env P R) : Nat :=
  3*nt+4+(nr+1)+(x.2.2.1+1)+1 + x.2.2.1 *
    (2*nr+3 + nt*(Guard.work (x.1,0,zero,zero)+4)+3+5)+3

def buildPlan : Algorithm (build nt nr field observe instrAt) :=
  (allocatePlan (P := P) (R := R) (B := B) nt nr instrAt).thenDo
    ⟨controller nt nr field observe,work nt nr,solves nt nr field observe⟩

theorem buildSolves : (buildPlan nt nr field observe instrAt).kernel.Solves
    (fun x y => y = build nt nr field observe instrAt x) (buildWork (P := P) (R := R) nt nr) := by
  apply (buildPlan nt nr field observe instrAt).correct.bound
  intro x
  change nt+1+(2*nt+3)+(nr+1)+(x.2.2.1+1)+1+work nt nr (allocated (B := B) nt nr instrAt x) ≤ _
  unfold buildWork work allocated
  dsimp only
  omega

theorem build_rows (x : Env P R) :
    (build nt nr field observe instrAt x).2.2 =
      (List.range x.2.2.1).map (rowResult nt nr field observe (allocated (B := B) nt nr instrAt x).1) :=
  output_rows nt nr field observe (allocated nt nr instrAt x) (by simp [allocated]) (by simp [allocated])

end Engine.RationalWords.RegisterBatch
