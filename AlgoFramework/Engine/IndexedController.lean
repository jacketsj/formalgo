import Engine.Call
import Engine.CallRange

/-!
# Indexed loop with an explicit call boundary

The loop retains a parameter and updates a cursor and accumulator.
Its caller chooses the initial frame and final projection. The step
price can depend on every earlier result. A separate expansion proof
supplies the implementation of the body.
-/

namespace Engine.IndexedController

variable {A B P S : Type}

abbrev State (P S : Type) := (P × S) × Nat

def next (step : P → S → Nat → S) (z : State P S) : State P S :=
  ((z.1.1, step z.1.1 z.1.2 z.2), z.2 + 1)

def prefixAt (step : P → S → Nat → S) (x : P × S) (i : Nat) :=
  (List.range i).foldl (step x.1) x.2

variable (frame : A → P × S) (length : P → Nat) (step : P → S → Nat → S)
  (price : State P S → Nat) (finish : P × S → B)

def output (x : A) :=
  finish ((frame x).1, prefixAt step (frame x) (length (frame x).1))

def controller : Kernel A B :=
  ((Kernel.act (fun x => (frame x, 0))).thenDo
    (Kernel.loop (fun z => z.2 < length z.1.1) (Kernel.call (next step) price))).map
    (fun z => finish z.1)

def charge (x : P × S) (i : Nat) :=
  price ((x.1, prefixAt step x i), i) + 2

def work (x : A) :=
  ((List.range (length (frame x).1)).map (charge step price (frame x))).sum + 3

-- Sketch: Keep the exact prefix result in the invariant. Each
-- iteration consumes one price plus the guard and call overhead.
theorem solves :
    (controller frame length step price finish).Solves
      (fun x y => y = output frame length step finish x) (work frame length step price) := by
  intro x
  let f := frame x
  let L := length f.1
  let start (u : A) := (frame u, 0)
  let active (z : State P S) := z.2 < length z.1.1
  let I (z : State P S) :=
    z.1.1 = f.1 ∧ z.1.2 = prefixAt step f z.2 ∧ z.2 ≤ L
  let credit (z : State P S) := (((List.range L).drop z.2).map (charge step price f)).sum
  let cost (z : State P S) := price z + 1
  have advance (z : State P S) (hz : I z) (hg : active z) :
      (Kernel.call (next step) price).Meets z
        (fun y => I y ∧ 1 + cost z + credit y ≤ credit z) (cost z) := by
    have hi : z.2 < L := by unfold active at hg; rwa [hz.1] at hg
    apply Kernel.meets_call
    constructor
    · refine ⟨hz.1, ?_, hi⟩
      change step z.1.1 z.1.2 z.2 = prefixAt step f (z.2 + 1)
      rw [hz.1, hz.2.1]
      simp only [prefixAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · have hd := List.drop_eq_getElem_cons (l := List.range L) (i := z.2) (by simpa using hi)
      simp only [List.getElem_range] at hd
      have he : charge step price f z.2 = 1 + cost z := by
        unfold charge cost
        rw [← hz.1, ← hz.2.1]
        change price z + 2 = 1 + (price z + 1)
        omega
      unfold credit
      rw [hd, List.map_cons, List.sum_cons, he]
      exact le_rfl
  have hinit : I (start x) := ⟨rfl, rfl, Nat.zero_le _⟩
  have hloop := Kernel.meets_loop_of_meets I credit cost advance hinit
  have done (z : State P S) (hz : I z ∧ ¬ active z) :
      finish z.1 = output frame length step finish x := by
    have he : z.2 = L := by
      apply le_antisymm hz.1.2.2
      exact Nat.le_of_not_gt (by
        intro h
        apply hz.2
        unfold active
        rwa [hz.1.1])
    exact congrArg finish (Prod.ext hz.1.1 (by rw [hz.1.2.1, he]))
  have hrun := (hloop.prepare start).map (goal := fun y => y = output frame length step finish x)
    (fun z => finish z.1) done
  exact hrun.weaken (fun _ h => h) (by simp [work, start, credit, L, f, Nat.add_assoc]; omega)

def plan : Algorithm (output frame length step finish) :=
  ⟨controller frame length step price finish, work frame length step price,
    solves frame length step price finish⟩

/-- If the iteration also saves the immutable input and advances
the cursor, the call boundary adds at most one per iteration to
the standard indexed traversal. -/
-- Sketch: Compare the two prices on the same exact prefix.
theorem work_le_range (a : Algorithm (fun y : P × S × Nat => step y.1 y.2.1 y.2.2))
    (hprice : ∀ z, price z ≤ 1 + a.cost (z.1.1, z.1.2, z.2) + 1) (x : A) :
    work frame length step price x ≤
      (Algorithm.rangeCalls length step a).cost (frame x) + length (frame x).1 := by
  let f := frame x
  have aux (is : List Nat) :
      (is.map (charge step price f)).sum ≤
        (is.map (Algorithm.rangeCallFee step a f)).sum + is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, charge, Algorithm.rangeCallFee]
      have hi := hprice ((f.1, prefixAt step f i), i)
      dsimp only [prefixAt] at hi ⊢
      omega
  have h := aux (List.range (length f.1))
  rw [List.length_range] at h
  change work frame length step price x ≤ ((List.range (length f.1)).map (Algorithm.rangeCallFee step a f)).sum +
    3 + length f.1
  unfold work
  unfold f at *
  omega

end Engine.IndexedController
