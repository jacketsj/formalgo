import Engine.FixedGridScatter
import MachineKit.VerifiedWord

/-! # Finite residual estimate comparison

The input contains the integer cutoff and the concatenated signed
residual estimates. A single fold tests the absolute numerator of
each record, using a one-word acceptance flag. The signed records
may be noncanonical. The retained region leaves them available to
its caller, while the standalone entry returns only the flag. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Check
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Input := Nat × List Parts

def step (s : Nat × Nat) (u : Parts) : Nat × Nat :=
  (s.1,if absNumerator u ≤ s.1 then s.2 else 0)

def flag (x : Input) : Nat := (x.2.foldl step (x.1,1)).2

def check (x : Input) : Bool := decide (flag x=1)

private theorem fold_threshold (xs : List Parts) (c a : Nat) :
    (xs.foldl step (c,a)).1=c := by
  induction xs generalizing a with
  | nil => rfl
  | cons u xs ih => simp [step,ih]

private theorem fold_flag (xs : List Parts) (c a : Nat) :
    (xs.foldl step (c,a)).2=1 ↔ a=1 ∧ ∀ u ∈ xs, absNumerator u ≤ c := by
  induction xs generalizing a with
  | nil => simp
  | cons u xs ih =>
    by_cases h : absNumerator u ≤ c
    · simp [step,ih,h]
    · simp [step,ih,h]

theorem flag_iff (x : Input) : flag x=1 ↔ ∀ u ∈ x.2, absNumerator u ≤ x.1 := by
  simpa [flag] using fold_flag x.2 x.1 1

theorem check_iff (x : Input) : check x=true ↔ ∀ u ∈ x.2, absNumerator u ≤ x.1 := by
  simp [check,flag_iff]

private theorem fold_flag_le (xs : List Parts) (c a : Nat) : (xs.foldl step (c,a)).2≤a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons u xs ih =>
    change (xs.foldl step (c,if absNumerator u ≤ c then a else 0)).2 ≤ a
    exact (ih _).trans (by split <;> omega)

theorem flag_le_one (x : Input) : flag x≤1 := fold_flag_le _ _ _

def fullFold : Algorithm (fun x : List Parts × (Nat × Nat) => (x.1,x.1.foldl step x.2)) where
  kernel := Kernel.fold step
  cost x := x.1.length+1
  correct := (Kernel.fold_correct step).refine (fun _ _ h => Prod.ext h.1 h.2)

def framePlan : Algorithm (fun x : Input => (x,flag x)) :=
  ((fullFold.prepare (fun x : Input => (x.2,(x.1,1)))).map
    (fun z => ((z.2.1,z.1),z.2.2))).congr (fun x => by simp [flag,fold_threshold])

def plan : Algorithm flag := framePlan.map Prod.snd

def frameWork (x : Input) : Nat := x.2.length+3

def work (x : Input) : Nat := x.2.length+4

theorem frame_cost (x : Input) : framePlan.cost x ≤ frameWork x := by
  change 1+(x.2.length+1)+1 ≤ _
  unfold frameWork
  omega

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := frame_cost x
  change framePlan.cost x+1 ≤ work x
  unfold frameWork at h
  unfold work
  omega

instance : Growth frameWork := by unfold frameWork; infer_instance
instance : Growth work := by unfold work; infer_instance

noncomputable def region : VerifiedRegion (fun x : Input => (x,flag x)) :=
  verified_bounded(framePlan,frameWork,frame_cost)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × Nat) => y=(x,flag x)⟩ (fun x => C*total frameWork x) := region.word

#machine_check word

theorem solves : plan.kernel.Solves (fun x y => y=flag x) work := plan.correct.bound plan_cost
build_word flagCompiled from solves
#machine_check flagCompiled

-- The Boolean view is an ordinary final comparison at an independent
-- entry point, while retained subregions use the natural flag.
def boolPlan : Algorithm check := plan.map (fun x => decide (x=1))
def boolWork (x : Input) : Nat := work x+1

theorem bool_cost (x : Input) : boolPlan.cost x ≤ boolWork x :=
  Nat.add_le_add_right (plan_cost x) 1

theorem boolSolves : boolPlan.kernel.Solves (fun x y => y=check x) boolWork :=
  boolPlan.correct.bound bool_cost
build_word checkCompiled from boolSolves
#machine_check checkCompiled

/-- Integer flooring makes the represented comparison exactly the
non-strict mathematical threshold test. -/
theorem numerator_iff (n : Nat) (hn : 0<n) (θ : ℝ) (hθ : 0≤θ) (x : Parts) :
    absNumerator x ≤ ⌊(n:ℝ)*θ⌋₊ ↔ |value n x|≤θ := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [Nat.le_floor_iff (mul_nonneg hnR.le hθ),← absNumerator_value,div_le_iff₀ hnR,mul_comm θ]

theorem true_iff (n : Nat) (hn : 0<n) (θ : ℝ) (hθ : 0≤θ) (xs : List Parts) :
    check (⌊(n:ℝ)*θ⌋₊,xs)=true ↔ ∀ u ∈ xs, |value n u|≤θ := by
  rw [check_iff]
  simp only [numerator_iff n hn θ hθ]

theorem flag_true_iff (n : Nat) (hn : 0<n) (θ : ℝ) (hθ : 0≤θ) (xs : List Parts) :
    flag (⌊(n:ℝ)*θ⌋₊,xs)=1 ↔ ∀ u ∈ xs, |value n u|≤θ := by
  rw [flag_iff]
  simp only [numerator_iff n hn θ hθ]

-- Exact boundary, negative and noncanonical input, and empty array.
example : check (5,[(3,0),(0,5),(9,5)])=true := by decide
example : check (5,[(3,0),(0,6),(9,5)])=false := by decide
example : check (0,[])=true := by decide

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Check
