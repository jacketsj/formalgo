import Engine.FlagRetryOwned
import Engine.FlagRetrySeed
import Engine.FlagRetryInvariant
import Engine.SlicedRetrySpec
import Engine.PlanAllocation
import Engine.FlagRetryAdapter.Code
import MachineKit.KernelRegion
import MachineKit.MobileAssign
import MachineKit.MobileOutput
import MachineKit.MobileGrowth

/-!
# Compiled retry over a supplied attempt region

The caller supplies three compiled regions: a header copy, one
attempt and an allocation of the blank answer. The retry runs the
existing owned controller `FlagRetry.ownedPlan` over them. No
second controller or retry law is introduced.

`FlagRetry.seededProgram` needs the source tree of the attempt,
which a `VerifiedRegion` does not retain. The machine code is
therefore assembled with `KernelRegion` against the same metered
kernel, reusing `seedExpansion`, `ownedExpansion` and
`iterationBound`.

The source price of `ownedPlan` uses `Algorithm.branch`, so a
skipped iteration is still charged the full attempt price. The
compiled branch executes only the selected side.

A second region takes a cursor into the caller's tape. It copies
the whole reserved segment once, runs the retry on it and advances
the cursor by the full reservation, whatever the outcome.
-/

namespace Engine.FlagRetry

open MachineKit.Control Formalgo Formalgo.Lib.IR SlicedRetry Stochastic

/-- Decode a natural verdict word. -/
def observeFlag {A : Type} (y : A × Nat) : Option A := if y.2 = 1 then some y.1 else none

theorem observeFlag_encode {A : Type} (y : A × Bool) :
    observeFlag (encode y) = SlicedRetry.observe y := by
  rcases y with ⟨v, b⟩
  cases b <;> rfl

section Pure

variable {P A : Type} [Inhabited A] (f : P × List Nat → A × Nat)

-- Sketch: The folds agree through `j`; afterwards the flag makes every step skip.
/-- After the first success, later callbacks cannot change the answer. -/
theorem run_stable_after_success (f' : P × List Nat → A × Nat) (x : Input P) (j : Nat)
    (hj : j < x.2.1) (hs : (f (argument x j)).2 = 1)
    (he : ∀ i ≤ j, f' (argument x i) = f (argument x i)) :
    run f' x = run f x := by
  have hstep (i : Nat) (hi : i ≤ j) (t : A × Nat) : step f' x t i = step f x t i := by
    unfold step
    rw [he i hi]
  have hpre (n : Nat) (hn : n ≤ j + 1) :
      (List.range n).foldl (step f' x) (default, 0) =
        (List.range n).foldl (step f x) (default, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
      exact hstep n (by omega) _
  have done : ((List.range (j + 1)).foldl (step f x) (default, 0)).2 = 1 := by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, step]
    split
    · assumption
    · exact hs
  have keep (g : P × List Nat → A × Nat) (is : List Nat) (t : A × Nat) (ht : t.2 = 1) :
      is.foldl (step g x) t = t := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.foldl_cons, show step g x t i = t from if_pos ht]
      exact ih
  have split : List.range x.2.1 =
      List.range (j + 1) ++ (List.range (x.2.1 - (j + 1))).map (j + 1 + ·) := by
    rw [← List.range_add]
    congr 1
    omega
  unfold run
  rw [split, List.foldl_append, List.foldl_append, hpre (j + 1) le_rfl,
    keep f' _ _ done, keep f _ _ done]

/-- On a binary tape of exactly `k` rows the result is first-success retry. -/
theorem observe_run_bits (g : P × List Nat → A × Bool) (hf : ∀ y, f y = encode (g y))
    (p : P) (k n : Nat) (bits : Fin (k * n) → Fin 2) :
    observeFlag (run f (data p k n bits)) =
      (Process.retry (attempt g p)).run (List.ofFn (BitWords.group _ k n bits)) none := by
  rw [run_eq f g hf, observeFlag_encode]
  exact SlicedRetry.run_eq g p k n bits

end Pure

/-! ## The compiled retry -/

variable {P A : Type} [Layout P] [Layout A] [Code P Nat] [Inhabited A]
variable [Loader P] [Layout.MetricBound P]
variable {f : P × List Nat → A × Nat}

section Region

variable (copy : VerifiedRegion (fun p : P => (p, p)))
variable (a : VerifiedRegion f)
variable (init : VerifiedRegion (fun x : Input P => (x, (default : A))))
variable {c : Nat} (hinit : ∀ x, init.plan.cost x ≤ c)

-- Sketch: A slice fits the input capacity, so one polynomial bounds every attempt.
/-- Every attempt price is polynomial in the retry input. -/
theorem adapter_growth : Growth (ownedPlan copy.plan f a.plan).cost := by
  letI := copy.growth
  letI := a.growth
  obtain ⟨C, d, hC⟩ := (inferInstance : Growth a.plan.cost).bound
  let cap (x : Input P) := capacity (A := Input P) (Loader.reserve (A := Input P)) x
  let attempts (x : Input P) :=
    C * (Layout.width (A := P × List Nat) * cap x + 2) ^ d
  let budget (x : Input P) :=
    x.2.1 * (copy.plan.cost x.1 + (3 * x.2.2.1 + 12 + attempts x)) + 3
  letI : Growth cap := by unfold cap capacity; infer_instance
  letI : Growth (fun x : Input P => copy.plan.cost x.1) := Growth.fst _
  letI : Growth budget := by unfold budget attempts; infer_instance
  refine Growth.of_le (g := budget) (fun x => ?_)
  refine owned_cost_le copy.plan f a.plan x (fun i => ?_)
  have hsize := argument_size (Loader.sizeOK x) i
  have hm := Layout.MetricBound.bound hsize
  have := (hC (argument x i)).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) d))
  exact Nat.add_le_add_left this _

/-- Mobile code for exactly the existing metered owned controller. -/
noncomputable def adapterCode : KernelRegion (ownedPlan copy.plan f a.plan).kernel :=
  Glue.ownedCode copy a init hinit

/-- The compiled retry. Its plan is `ownedPlan` itself. -/
noncomputable def adapterRegion : VerifiedRegion (run f) :=
  ⟨ownedPlan copy.plan f a.plan, adapter_growth copy a,
    (adapterCode copy a init hinit).limit, (adapterCode copy a init hinit).code⟩

@[simp] theorem adapterRegion_plan :
    (adapterRegion copy a init hinit).plan = ownedPlan copy.plan f a.plan := rfl

/-- Price through `owned_cost_le`: every iteration reserves a header
copy, a slice of the tape and one attempt. -/
theorem adapterRegion_cost_le (x : Input P) {unit : Nat}
    (h : ∀ i, 3 * x.2.2.1 + 12 + a.plan.cost (argument x i) ≤ unit) :
    (adapterRegion copy a init hinit).plan.cost x ≤
      x.2.1 * (copy.plan.cost x.1 + unit) + 3 :=
  owned_cost_le copy.plan f a.plan x h

/-- The compiled kernel returns the sliced first-success retry. -/
theorem adapterRegion_meets (g : P × List Nat → A × Bool) (hf : ∀ y, f y = encode (g y))
    (x : Input P) :
    (adapterRegion copy a init hinit).plan.kernel.Meets x
      (fun y => y = encode (SlicedRetry.run g x))
      ((adapterRegion copy a init hinit).plan.cost x) := by
  refine ((adapterRegion copy a init hinit).plan.correct x).weaken ?_ le_rfl
  rintro y rfl
  exact run_eq f g hf x

end Region

/-! ## Reserved segment of a caller tape -/

/-- Header `(p, attempts, width)`, then `(cursor, tape)`. -/
abbrev Reserved (P : Type) := (P × Nat × Nat) × (Nat × List Nat)

def segment (tape : List Nat) (i len : Nat) : List Nat :=
  (List.range len).map (fun j => tape.getD (j + i) 0)

/-- The retry input cut from the reserved segment. -/
def cutInput (x : Reserved P) : Input P :=
  (x.1.1, x.1.2.1, x.1.2.2, segment x.2.2 x.2.1 (x.1.2.1 * x.1.2.2))

/-- Answer, advanced cursor and the retained tape. -/
def reservedOutput (f : P × List Nat → A × Nat) (x : Reserved P) :
    (A × Nat) × (Nat × List Nat) :=
  (run f (cutInput x), (x.2.1 + x.1.2.1 * x.1.2.2, x.2.2))

omit [Layout P] [Code P Nat] [Loader P] [Layout.MetricBound P] in
/-- Copy the reservation once. The tape itself stays with the caller. -/
def cutPlan : Algorithm (fun x : Reserved P =>
    (cutInput x, (x.2.1 + x.1.2.1 * x.1.2.2, x.2.2))) :=
  let fill := Algorithm.fillRows (fun y : Nat × Nat × List Nat => y.1)
    (fun y j => y.2.2.getD (j + y.2.1) 0)
  ((fill.second (P × Nat × Nat)).prepare
    (fun x : Reserved P => (x.1, (x.1.2.1 * x.1.2.2, x.2.1, x.2.2)))).map
    (fun z => ((z.1.1, z.1.2.1, z.1.2.2, z.2.2), (z.2.1.2.1 + z.2.1.1, z.2.1.2.2)))

def reservedPlan (copy : Algorithm (fun p : P => (p, p))) (a : Algorithm f) :
    Algorithm (reservedOutput f) :=
  cutPlan.thenDo ((ownedPlan copy f a).first (Nat × List Nat))

section ReservedRegion

variable (copy : VerifiedRegion (fun p : P => (p, p)))
variable (a : VerifiedRegion f)
variable (init : VerifiedRegion (fun x : Input P => (x, (default : A))))
variable {c : Nat} (hinit : ∀ x, init.plan.cost x ≤ c)

-- Sketch: The cut input fits the square of the input capacity.
theorem reserved_growth : Growth (reservedPlan copy.plan a.plan).cost := by
  letI := copy.growth
  letI := a.growth
  obtain ⟨C, d, hC⟩ := (inferInstance : Growth a.plan.cost).bound
  let cap (x : Reserved P) := capacity (A := Reserved P) (Loader.reserve (A := Reserved P)) x
  -- The cut input holds at most `k * n` tape words.
  let room (x : Reserved P) := cap x * cap x + 1
  let attempts (x : Reserved P) := C * (Layout.width (A := P × List Nat) * room x + 2) ^ d
  let budget (x : Reserved P) :=
    x.1.2.1 * (copy.plan.cost x.1.1 + (3 * x.1.2.2 + 12 + attempts x)) +
      3 * (x.1.2.1 * x.1.2.2) + 16
  letI : Growth cap := by unfold cap capacity; infer_instance
  let header (y : P × Nat × Nat) := copy.plan.cost y.1
  letI : Growth header := Growth.fst _
  letI : Growth (fun x : Reserved P => copy.plan.cost x.1.1) :=
    Growth.fst (B := Nat × List Nat) header
  letI : Growth budget := by unfold budget attempts room; infer_instance
  refine Growth.of_le (g := budget) (fun x => ?_)
  have hx : SizeOK (cap x) x := Loader.sizeOK x
  obtain ⟨hh, hc⟩ := SizeOK.pair_iff.mp hx
  obtain ⟨hp, hkn⟩ := SizeOK.pair_iff.mp hh
  obtain ⟨hk, hn⟩ := SizeOK.pair_iff.mp hkn
  obtain ⟨_, ht⟩ := SizeOK.pair_iff.mp hc
  have hk' := SizeOK.nat_iff.mp hk
  have hn' := SizeOK.nat_iff.mp hn
  have hprod : x.1.2.1 * x.1.2.2 ≤ cap x * cap x := Nat.mul_le_mul hk'.le hn'.le
  have hle : cap x ≤ room x := by
    unfold room
    exact (Nat.le_mul_self _).trans (Nat.le_succ _)
  have hcut : SizeOK (room x) (cutInput x) := by
    refine SizeOK.pair_iff.mpr ⟨hp.widen hle, SizeOK.pair_iff.mpr ⟨hk.widen hle,
      SizeOK.pair_iff.mpr ⟨hn.widen hle, SizeOK.list_iff.mpr ⟨?_, ?_⟩⟩⟩⟩
    · simp only [segment, List.length_map, List.length_range]
      exact Nat.lt_succ_of_le hprod
    · intro v hv
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hv
      obtain ⟨_, hb⟩ := SizeOK.list_iff.mp ht
      by_cases hm : m + x.2.1 < x.2.2.length
      · simp only [List.getD, List.getElem?_eq_getElem hm, Option.getD_some]
        exact (hb _ (List.getElem_mem _)).trans_le hle
      · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt hm), Option.getD_none]
        exact Nat.zero_lt_succ _
  have hr := owned_cost_le copy.plan f a.plan (cutInput x)
    (unit := 3 * x.1.2.2 + 12 + attempts x) (fun i => by
      have hm := Layout.MetricBound.bound (argument_size hcut i)
      have := (hC (argument (cutInput x) i)).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) d))
      exact Nat.add_le_add_left this _)
  change (1 + (((x.1.2.1 * x.1.2.2) + 1) + (2 * (x.1.2.1 * x.1.2.2) + 3)) + 1) +
    (ownedPlan copy.plan f a.plan).cost (cutInput x) ≤ _
  have e1 : (cutInput x).2.1 = x.1.2.1 := rfl
  have e2 : (cutInput x).1 = x.1.1 := rfl
  rw [e1, e2] at hr
  unfold budget
  omega

noncomputable def reservedCode : KernelRegion (reservedPlan copy.plan a.plan).kernel :=
  let cut : KernelRegion (cutPlan (P := P)).kernel := Glue.reserveCode (P := P)
  cut.thenDo (.ofMobile ((adapterCode copy a init hinit).code.first (Nat × List Nat)))

noncomputable def reservedRegion : VerifiedRegion (reservedOutput f) :=
  ⟨reservedPlan copy.plan a.plan, reserved_growth copy a,
    (reservedCode copy a init hinit).limit, (reservedCode copy a init hinit).code⟩

/-- One copy of the reservation on top of the retry price. -/
theorem reservedRegion_cost_le (x : Reserved P) {unit : Nat}
    (h : ∀ i, 3 * x.1.2.2 + 12 + a.plan.cost (argument (cutInput x) i) ≤ unit) :
    (reservedRegion copy a init hinit).plan.cost x ≤
      x.1.2.1 * (copy.plan.cost x.1.1 + unit) + 3 * (x.1.2.1 * x.1.2.2) + 16 := by
  have hr := owned_cost_le copy.plan f a.plan (cutInput x) h
  change (1 + (((x.1.2.1 * x.1.2.2) + 1) + (2 * (x.1.2.1 * x.1.2.2) + 3)) + 1) +
    (ownedPlan copy.plan f a.plan).cost (cutInput x) ≤ _
  have e1 : (cutInput x).2.1 = x.1.2.1 := rfl
  have e2 : (cutInput x).1 = x.1.1 := rfl
  rw [e1, e2] at hr
  omega

-- Sketch: The reserved segment is exactly the encoded block.
/-- When the cursor is at a reserved binary block, the compiled call
performs first-success retry on its rows and advances past the whole
block, preserving the tape. -/
theorem reservedRegion_meets (g : P × List Nat → A × Bool) (hf : ∀ y, f y = encode (g y))
    (p : P) (k n : Nat) (pre post : List Nat) (bits : Fin (k * n) → Fin 2) :
    let tape := pre ++ BitWords.encode bits ++ post
    let x : Reserved P := ((p, k, n), (pre.length, tape))
    (reservedRegion copy a init hinit).plan.kernel.Meets x
      (fun y => observeFlag y.1 =
          (Process.retry (attempt g p)).run (List.ofFn (BitWords.group _ k n bits)) none ∧
        y.2 = (pre.length + k * n, tape))
      ((reservedRegion copy a init hinit).plan.cost x) := by
  intro tape x
  have hseg : segment tape pre.length (k * n) = BitWords.encode bits := by
    have hl : (BitWords.encode bits).length = k * n := by simp [BitWords.encode]
    apply List.ext_getElem
    · simp [segment, hl]
    · intro j hj _
      have h : j < k * n := by simpa [segment] using hj
      simp only [segment, List.getElem_map, List.getElem_range, tape, List.append_assoc]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine ((reservedRegion copy a init hinit).plan.correct x).weaken ?_ le_rfl
  rintro y rfl
  refine ⟨?_, rfl⟩
  have hc : cutInput x = data p k n bits := by
    simp only [cutInput, x, data, hseg]
  change observeFlag (run f (cutInput x)) = _
  rw [hc]
  exact observe_run_bits f g hf p k n bits

end ReservedRegion

end Engine.FlagRetry
