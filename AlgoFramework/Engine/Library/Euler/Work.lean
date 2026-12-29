import Engine.Library.Euler.Correct
import Engine.Charged

/-!
# Euler orientation: structural charge on the framework

The input rows have exactly 2m cells. Building them requires
one pass through the edge identifiers, two endpoint lookups
and two indexed bucket-head insertions per edge. Initialize
the n empty buckets and m empty mark entries. A traversal
tick tests the current index, reads the row head, possibly
replaces the row with its tail, reads the mask/mark entries
and, for a fresh enabled edge, writes one mark and reads its
destination. Empty rows advance the root. These are bounded
structural events per tick. The charged kernel uses the same
executable vector operations as the bounded run.

The accounting prices fixed-vector reads/replacements and
constant-size list-head operations as structural primitives.
A storage/compiler provider must realize those event prices;
no cost of list indexing or copying a row is assumed.
-/

namespace Engine.Library.Euler

open Engine

variable {n m : ℕ}

/-- One incidence insertion evaluates its row key, then performs
the fixed-cost bucket-head insertion (indexed read, cons, replacement).
The endpoint/tag construction and insertion are separately charged. -/
def chargedInsert (x : Input n m) (a : Arc m) (rows : Rows n m) : Charged (Rows n m) :=
  (Charged.pay 2 (x.graph.tail a, a)).thenDo fun record =>
    Charged.pay 3 (Buckets.put record rows)

/-- Build rows by a charged fold. The base allocates n empty buckets.
For each edge the two directions are inserted exactly once, in
the same order as the stable scatter. The edge-visit fee of two
accounts for enumerating and consuming the edge index. -/
def chargedRowsFold (x : Input n m) : List (Fin m) → Charged (Rows n m)
  | [] => Charged.pay n (Vector.replicate n [])
  | e :: es =>
    (chargedRowsFold x es).thenDo fun rows =>
      (Charged.pay 2 e).thenDo fun e =>
        (chargedInsert x (e, false) rows).thenDo fun rows' =>
          chargedInsert x (e, true) rows'

/-- The charged fold computes the very same stable scatter of row records. -/
-- Sketch: One recursive fold on the suffix, followed by two
-- indexed insertions, equals Buckets.build on the two-entry prefix.
theorem chargedRowsFold_value (x : Input n m) (es : List (Fin m)) :
    (chargedRowsFold x es).value = Buckets.build (es.flatMap fun e =>
      [(x.graph.tail (e, true), (e, true)), (x.graph.tail (e, false), (e, false))]) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [chargedRowsFold, chargedInsert, Buckets.build, List.flatMap_cons, ih]

/-- The actual fold charge is the allocation plus twelve units
for each enumerated edge, independently of degrees. -/
-- Sketch: Sum the two record-construction/insertion calls and
-- the edge visit over the input list.
theorem chargedRowsFold_cost (x : Input n m) (es : List (Fin m)) :
    (chargedRowsFold x es).cost = n + 12 * es.length := by
  induction es with
  | nil => simp [chargedRowsFold]
  | cons e es ih =>
    simp [chargedRowsFold, chargedInsert, ih]
    omega

/-- The preparation allowance is the charged scatter, a mark-vector
allocation and the initial root/current record. -/
def initCharge (n m : ℕ) : ℕ := n + 13 * m + 1

/-- Uniform local charge for a traversal tick, including indexed
row and mark operations and the branch decisions. -/
def tickCharge : ℕ := 12

/-- Preparation is the charged row fold over all edge identifiers,
followed by the mark-vector allocation. -/
def chargedStart (x : Input n m) : Charged (State n m) :=
  (chargedRowsFold x (List.finRange m)).thenDo fun rows =>
    (Charged.pay m (Vector.replicate m none)).thenDo fun marks =>
      Charged.pay 1 ⟨0, 0, rows, marks⟩

/-- The charged preparation computes the actual initial state. -/
-- Sketch: Substitute the charged scatter value.
@[simp] theorem chargedStart_value (x : Input n m) : (chargedStart x).value = start x := by
  simp [chargedStart, chargedRowsFold_value, start, Input.rows, Input.entries]

/-- The preparation budget follows from the actual charged fold
and its two constant-size constructor phases. -/
-- Sketch: The edge enumeration has m elements.
@[simp] theorem chargedStart_cost (x : Input n m) : (chargedStart x).cost = initCharge n m := by
  simp [chargedStart, chargedRowsFold_cost, initCharge]
  omega

/-- One structural traversal tick with its charge. -/
def chargedAdvance (x : Input n m) (z : State n m) : Charged (State n m) :=
  Charged.pay tickCharge (advance x z)

/-- The framework work allowance includes one unit of loop overhead
for each iteration in addition to the local structural charge. -/
def workBudget (n m : ℕ) : ℕ := initCharge n m + (tickCharge + 1) * tickBudget n m

/-- The priced traversal kernel. -/
def kernel (n m : ℕ) : Kernel (Input n m) (Marks m) :=
  repeatWhile chargedStart (fun z => z.current < n) chargedAdvance State.marks

/-- Every finite path of the traversal dynamics satisfies the
weighted structural bound. -/
-- Sketch: Each tick consumes one rank unit, so a credit of
-- tickCharge times the rank pays its fee.
theorem dynamics_work (x : Input n m) :
    (dynamics x).Bounded (fun _ _ => tickCharge) (fun z => tickCharge * z.rank) := by
  apply Dynamics.byCredit
  intro z w h
  obtain ⟨hz, hc, rfl⟩ := h
  have hr := advance_rank hz hc
  rw [← hr, Nat.mul_add, Nat.mul_one]
  omega

/-- After the traversal finishes, its exact executable state is
unchanged by further ticks. -/
-- Sketch: Induct on the additional ticks using advance_finished.
theorem run_stays (x : Input n m) (hEven : x.EvenNet) (k l : ℕ)
    (hk : (run x k).root = n) : run x (k + l) = run x k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ, run_succ, ih]
    exact advance_finished (run_valid x hEven k) hk

/-- Every stopped prefix of the executable run has its final orientation. -/
-- Sketch: Both the stopped prefix and the full budget run are
-- finished, so the later equals the earlier by run_stays.
theorem stopped_eq_orient (x : Input n m) (hEven : x.EvenNet) (k : ℕ)
    (hk : (run x k).root = n) : (run x k).marks = orient x := by
  unfold orient
  rcases le_total k (tickBudget n m) with hk' | hk'
  · have hh := run_stays x hEven k (tickBudget n m - k) hk
    rw [Nat.add_sub_of_le hk'] at hh
    exact congrArg State.marks hh.symm
  · have hh := run_stays x hEven (tickBudget n m) (k - tickBudget n m)
      (run_finished x hEven)
    rw [Nat.add_sub_of_le hk'] at hh
    exact congrArg State.marks hh

/-- The priced kernel returns the actual executable orientation,
satisfying the orientation contract within the structural budget.
The mathematical domain is precisely the even-net inputs. -/
-- Sketch: Charge the initial construction and a uniform price per
-- rank decrease via repeatWhile.assuming. Retain the executable
-- prefix equation in the invariant to identify the returned marks.
theorem kernel_runs (sample : {x : Input n m // x.EvenNet}) :
    (kernel n m).RunsOn (Domain.subtype Input.EvenNet sample)
      (fun x marks => marks = orient x.val ∧ OrientationOK x.val marks)
      (fun _ => workBudget n m) := by
  unfold kernel
  apply repeatWhile.assuming (sample := sample) (start := chargedStart)
    (step := chargedAdvance) (more := fun z : State n m => z.current < n)
    (finish := State.marks) (goal := fun x marks => marks = orient x ∧ OrientationOK x marks)
    (time := fun _ => workBudget n m)
    (fun x z => Valid x z ∧ ∃ k, z = run x k)
    (fun _ z => (tickCharge + 1) * z.rank)
  · intro x hx
    rw [chargedStart_value, chargedStart_cost]
    refine ⟨⟨start_valid x, ⟨0, rfl⟩⟩, ?_⟩
    simp [workBudget, start_rank]
  · intro x hx z hz hc
    refine ⟨⟨advance_valid hz.1 hx, ?_⟩, ?_⟩
    · obtain ⟨k, rfl⟩ := hz.2
      exact ⟨k + 1, (run_succ x k).symm⟩
    · change tickCharge + 1 + (tickCharge + 1) * (advance x z).rank ≤
        (tickCharge + 1) * z.rank
      rw [← advance_rank hz.1 hc, Nat.mul_add, Nat.mul_one]
      omega
  · intro x hx z hz hc
    have hstop : z.root = n := by
      by_contra hn
      exact hc (hz.1.current_lt (lt_of_le_of_ne hz.1.root_le hn))
    refine ⟨?_, hz.1.finished_orientation hstop⟩
    obtain ⟨k, rfl⟩ := hz.2
    exact stopped_eq_orient x hx k hstop

end Engine.Library.Euler
