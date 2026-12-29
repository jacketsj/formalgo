import Engine.PlanAllocation
import Engine.RetainedFold
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Selected common-grid degree scan

A compact graph carries nonnegative integer capacities on
one shared denominator. Two endpoint writes per selected
nonloop edge produce the exact degree numerators. This
controller is reused by both game and repair preparation,
with a supplied structural edge mask and no scalar queries. -/

namespace Engine.NaturalDegreeWords

open Engine MachineKit.Control

abbrev Input := Nat × Nat × List (Nat × Nat) × List Nat × List Nat
abbrev Output := Input × List Nat

def n (x : Input) := x.1
def m (x : Input) := x.2.1
def ends (x : Input) := x.2.2.1
def weights (x : Input) := x.2.2.2.1
def selected (x : Input) := x.2.2.2.2

def step (x : Input) (ds : List Nat) (i : Nat) : List Nat :=
  let uv := Coordinates.read (ends x) i
  let q := if uv.1 ≠ uv.2 ∧ Coordinates.read (selected x) i ≠ 0 then Coordinates.read (weights x) i else 0
  let d := ds.set uv.1 (Coordinates.read ds uv.1+q)
  d.set uv.2 (Coordinates.read d uv.2+q)

def seed (x : Input) := List.replicate (n x) (0:Nat)
def output (x : Input) : Output := (x,(List.range (m x)).foldl (step x) (seed x))
def plan : Algorithm output :=
  (Algorithm.appendRowsDefault Nat n).thenDo ((Algorithm.rangeFoldKeeping step).prepare
    (fun z : Input × List Nat => (m z.1,z.1,z.2)))
def work (x : Input) := n x+2*m x+6

-- Sketch: One allocation and one fixed-size read/write
-- action for each original edge in the compact graph.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change n x+1+(1+(2*m x+3+1))≤_
  unfold work
  omega

-- Sketch: Each update preserves length, and two writes
-- cannot increase any entry by more than twice the common
-- capacity bound (even for malformed repeated endpoints).
theorem output_bound (x : Input) (M : Nat) (h : ∀ i, Coordinates.read (weights x) i ≤ M) :
    (output x).2.length=n x ∧ ∀ q ∈ (output x).2, q≤2*m x*M := by
  have aux (j : Nat) : let ds := (List.range j).foldl (step x) (seed x)
      ds.length=n x ∧ ∀ q ∈ ds, q≤2*j*M := by
    induction j with
    | zero => simp [seed]
    | succ j ih =>
      dsimp only at ih ⊢
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      let ds := (List.range j).foldl (step x) (seed x)
      let uv := Coordinates.read (ends x) j
      let q := if uv.1 ≠ uv.2 ∧ Coordinates.read (selected x) j ≠ 0 then Coordinates.read (weights x) j else 0
      have hq : q≤M := by unfold q; split; exact h j; omega
      have hr (a : List Nat) (B : Nat) (ha : ∀ u ∈ a, u≤B) (i : Nat) : Coordinates.read a i≤B := by
        unfold Coordinates.read
        cases he : a[i]? with
        | none => simp
        | some u => exact ha u (List.mem_of_getElem? he)
      let d := ds.set uv.1 (Coordinates.read ds uv.1+q)
      have hd : ∀ u ∈ d, u≤2*j*M+M := by
        intro u hu
        rcases List.mem_or_eq_of_mem_set hu with hu | rfl
        · exact (ih.2 _ hu).trans (by omega)
        · have := hr ds _ ih.2 uv.1; omega
      change (d.set uv.2 (Coordinates.read d uv.2+q)).length=n x ∧ ∀ u ∈ d.set uv.2 (Coordinates.read d uv.2+q),u≤2*(j+1)*M
      refine ⟨by simp [d,ds,ih.1],?_⟩
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact (hd u hu).trans (by rw [Nat.mul_add,Nat.add_mul]; omega)
      · have := hr d _ hd uv.2; rw [Nat.mul_add,Nat.add_mul]; omega
  exact aux _

instance : Growth work := by unfold work n m; infer_instance
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Compile the fixed-width retained incidence region.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.NaturalDegreeWords
