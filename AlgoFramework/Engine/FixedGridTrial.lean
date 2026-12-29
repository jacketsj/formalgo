import Engine.FixedGridSelectedStep
import Engine.IterationPlan

/-!
# Stopped finite trial on a supplied draw tape

The fixed environment includes the scalar arithmetic controls,
static arithmetic and sampling tables, and the integer stopping
threshold. A transition first tests the exact maintained norm,
then selects and executes a local option on the same mutable state.
The trial reads a tape of draw pairs in order. Its transition is
absorbing after the cutoff, as in the mathematical finite process.
-/

namespace Engine.FixedGrid.Storage

abbrev Draw := Nat × Nat

/-- Static arithmetic tables, scalar controls, fixed dimensions, static
sampler forest, sampler controls and stopping-norm numerator. -/
abbrev TrialEnv := Static × Params × Shape × SamplerTables × SamplerParams × Nat

def sampleInput (e : TrialEnv) (s : Mutable) (x : Draw) : SampleInput :=
  ((e.2.2.1.1,e.2.2.1.2.1),e.2.2.2.1,tree e.2.2.1 s,e.2.2.2.2.1,x)

def trialSelection (e : TrialEnv) (s : Mutable) (x : Draw) : Nat :=
  sample (sampleInput e s x)

def selectedInput (e : TrialEnv) (s : Mutable) (x : Draw) : SelectedInput :=
  (e.1,e.2.1,e.2.2.1,s,trialSelection e s x)

def advance (e : TrialEnv) (s : Mutable) (x : Draw) : Mutable :=
  selectedStep (selectedInput e s x)

def stopped (e : TrialEnv) (s : Mutable) : Prop := e.2.2.2.2.2 ≤ s.1.2.2

instance (e : TrialEnv) (s : Mutable) : Decidable (stopped e s) :=
  inferInstanceAs (Decidable (e.2.2.2.2.2 ≤ s.1.2.2))

def tick (e : TrialEnv) (s : Mutable) (x : Draw) : Mutable :=
  if stopped e s then s else advance e s x

abbrev TickInput := TrialEnv × Mutable × Draw
abbrev AdvanceContext := Static × Params × Shape × Mutable

/-- The indexed selection and local arithmetic share the same heap and
state arrays. The static forest is read only. -/
def advancePlan : Algorithm (fun z : TickInput => advance z.1 z.2.1 z.2.2) :=
  let choose := (samplePlan.first AdvanceContext).prepare
    (fun z : TickInput => (sampleInput z.1 z.2.1 z.2.2,(z.1.1,z.1.2.1,z.1.2.2.1,z.2.1)))
  choose.thenDo (selectedPlan.prepare (fun z : Nat × AdvanceContext =>
    (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1)))

/-- One absorbing transition consumes one represented draw pair. -/
def tickPlan : Algorithm (fun z : TickInput => tick z.1 z.2.1 z.2.2) :=
  Algorithm.branch (fun z : TickInput => stopped z.1 z.2.1)
    (Algorithm.act (fun z : TickInput => z.2.1)) advancePlan

def tickWork (z : TickInput) : Nat :=
  sampleWork (sampleInput z.1 z.2.1 z.2.2)+selectedWork (selectedInput z.1 z.2.1 z.2.2)+3

theorem tickPlan_cost_le (z : TickInput) : tickPlan.cost z ≤ tickWork z := by
  have h₁ := samplePlan_cost_le (sampleInput z.1 z.2.1 z.2.2)
  have h₂ := selectedPlan_cost_le (selectedInput z.1 z.2.1 z.2.2)
  change 1+max 1 (1+samplePlan.cost (sampleInput z.1 z.2.1 z.2.2)+
    (1+selectedPlan.cost (selectedInput z.1 z.2.1 z.2.2)))≤_
  unfold tickWork
  omega

/-- Draw tape, immutable environment, and initial shared state. -/
abbrev TrialInput := (List Draw × TrialEnv) × Mutable

def runTrial (x : TrialInput) : Mutable := x.1.1.foldl (tick x.1.2) x.2

/-- The bounded sequence invokes the same indexed transition each time.
Its price sums the actual certified charges of the calls. -/
def trialPlan : Algorithm runTrial :=
  Algorithm.traverseWith tick
    (tickPlan.prepare (fun z : (List Draw × TrialEnv) × Mutable × Nat =>
      (z.1.2,z.2.1,z.1.1.getD z.2.2 default)))

private theorem range_lookup_prefix (xs : List Draw) (i : Nat) (hi : i ≤ xs.length) :
    (List.range i).map (fun j => xs.getD j default) = xs.take i := by
  apply List.ext_getElem
  · simp [List.length_take,min_eq_left hi]
  · intro j hj hj'
    have hji : j < i := by simpa using hj
    have hjxs : j < xs.length := hji.trans_le hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjxs]

/-- Uniform per-step work on the reachable tape prefixes is enough
for a linear-in-tape-length kernel budget. No assumption on unrelated
or unreachable states is required for this structural theorem. -/
theorem trialPlan_cost_le (x : TrialInput) (fee : Nat)
    (hfee : ∀ i : Nat, i<x.1.1.length →
      tickWork (x.1.2,(x.1.1.take i).foldl (tick x.1.2) x.2,x.1.1.getD i default) ≤ fee) :
    trialPlan.cost x ≤ x.1.1.length*(fee+4)+4 := by
  let op := fun (p : List Draw × TrialEnv) (s : Mutable) (i : Nat) =>
    tick p.2 s (p.1.getD i default)
  let inner := tickPlan.prepare (fun z : (List Draw × TrialEnv) × Mutable × Nat =>
    (z.1.2,z.2.1,z.1.1.getD z.2.2 default))
  have hs (i : Nat) (hi : i∈List.range x.1.1.length) :
      Algorithm.rangeCallFee op inner x i ≤ fee+4 := by
    unfold Algorithm.rangeCallFee
    have hi' := List.mem_range.mp hi
    have hfold : (List.range i).foldl (op x.1) x.2 =
        (x.1.1.take i).foldl (tick x.1.2) x.2 := by
      unfold op
      rw [← List.foldl_map,range_lookup_prefix _ _ hi'.le]
    change 1+tickPlan.cost (x.1.2,(List.range i).foldl (op x.1) x.2,x.1.1.getD i default)+3≤_
    rw [hfold]
    have hc := tickPlan_cost_le (x.1.2,(x.1.1.take i).foldl (tick x.1.2) x.2,x.1.1.getD i default)
    have he := hfee i hi'
    omega
  have hsum (is : List Nat) (h : ∀ i∈is, i∈List.range x.1.1.length) :
      (is.map (Algorithm.rangeCallFee op inner x)).sum ≤ is.length*(fee+4) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have h₁ := hs i (h i (by simp))
      have h₂ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  change ((List.range x.1.1.length).map (Algorithm.rangeCallFee op inner x)).sum+3+1≤_
  have he := hsum (List.range x.1.1.length) (fun _ hi => hi)
  rw [List.length_range] at he
  omega

end Engine.FixedGrid.Storage
