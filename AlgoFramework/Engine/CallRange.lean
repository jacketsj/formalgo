import Engine.Algorithm
import Engine.Range

/-! Call an arbitrary certified algorithm at each successive index without
constructing the index list. The price of a call may depend on the
accumulator produced by every preceding call. -/
namespace Engine.Algorithm

variable {P S : Type}

/-- Work for one indexed call, including the guard and the two actions that
retain the immutable parameter and advance the index. -/
def rangeCallFee (step : P → S → Nat → S)
    (a : Algorithm (fun x : P × S × Nat => step x.1 x.2.1 x.2.2)) (x : P × S) (i : Nat) : Nat :=
  a.cost (x.1, (List.range i).foldl (step x.1) x.2, i) + 3

private def rangeCallBody (step : P → S → Nat → S)
    (a : Algorithm (fun x : P × S × Nat => step x.1 x.2.1 x.2.2)) :
    Algorithm (fun z : (P × S) × Nat => ((z.1.1, step z.1.1 z.1.2 z.2), z.2 + 1)) :=
  ((a.first (P × Nat)).prepare
    (fun z : (P × S) × Nat => ((z.1.1, z.1.2, z.2), (z.1.1, z.2)))).map
    (fun y => ((y.2.1, y.1), y.2.2 + 1))

/-- Iterate a supplied algorithm at every index. The work bound evaluates its
cost on the mathematical state at that index, with constant work per call
and constant initialization and exit work. -/
def rangeCalls (length : P → Nat) (step : P → S → Nat → S)
    (a : Algorithm (fun x : P × S × Nat => step x.1 x.2.1 x.2.2)) :
    Algorithm (fun x : P × S => (x.1, (List.range (length x.1)).foldl (step x.1) x.2)) where
  kernel := Kernel.rangeLoop (fun x => length x.1) (rangeCallBody step a).kernel
  cost x := ((List.range (length x.1)).map (rangeCallFee step a x)).sum + 3
  correct := by
    intro x
    let body := rangeCallBody step a
    let I (z : (P × S) × Nat) : Prop :=
      z.1.1 = x.1 ∧ z.1.2 = (List.range z.2).foldl (step x.1) x.2 ∧ z.2 ≤ length x.1
    let credit (z : (P × S) × Nat) : Nat :=
      (((List.range (length x.1)).drop z.2).map (rangeCallFee step a x)).sum
    have advance : ∀ z, I z → z.2 < length z.1.1 → body.kernel.Meets z
        (fun t => I t ∧ 1 + body.cost z + credit t ≤ credit z) (body.cost z) := by
      intro z hz hg
      obtain ⟨hp, hs, _⟩ := hz
      have hlt : z.2 < length x.1 := by simpa only [hp] using hg
      apply (body.correct z).weaken _ (Nat.le_refl _)
      rintro _ rfl
      constructor
      · refine ⟨hp, ?_, Nat.succ_le_of_lt hlt⟩
        change step z.1.1 z.1.2 z.2 = (List.range (z.2 + 1)).foldl (step x.1) x.2
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hp, hs]
      · have hd := List.drop_eq_getElem_cons (l := List.range (length x.1))
          (i := z.2) (by simpa using hlt)
        simp only [List.getElem_range] at hd
        change 1 + (1 + a.cost (z.1.1, z.1.2, z.2) + 1) +
            (((List.range (length x.1)).drop (z.2 + 1)).map (rangeCallFee step a x)).sum ≤
          (((List.range (length x.1)).drop z.2).map (rangeCallFee step a x)).sum
        rw [hd, List.map_cons, List.sum_cons, rangeCallFee, hp, hs]
        omega
    have done : ∀ z, I z → ¬ z.2 < length z.1.1 →
        z.1 = (x.1, (List.range (length x.1)).foldl (step x.1) x.2) := by
      intro z hz hg
      obtain ⟨hp, hs, hi⟩ := hz
      have he : z.2 = length x.1 := by rw [hp] at hg; omega
      exact Prod.ext hp (by rwa [he] at hs)
    have h := Kernel.meets_counter (g := fun z : (P × S) × Nat => z.2 < length z.1.1)
      (body := body.kernel) (fun _ => 0) I credit body.cost advance
      (x := x) ⟨rfl, rfl, Nat.zero_le _⟩
      (P := fun y => y = (x.1, (List.range (length x.1)).foldl (step x.1) x.2)) done
    simpa only [credit, List.drop_zero, Kernel.rangeLoop, body] using h

/-- A bound for each call depending only on the fixed parameter and index
also bounds the entire traversal, independently of its evolving state. -/
theorem rangeCalls_cost_le (length : P → Nat) (step : P → S → Nat → S)
    (a : Algorithm (fun x : P × S × Nat => step x.1 x.2.1 x.2.2)) (fee : P → Nat → Nat)
    (hfee : ∀ x, a.cost x ≤ fee x.1 x.2.2) (x : P × S) :
    (rangeCalls length step a).cost x ≤
      ((List.range (length x.1)).map (fun i => fee x.1 i + 3)).sum + 3 := by
  have hsum : ∀ is : List Nat, (is.map (rangeCallFee step a x)).sum ≤
      (is.map (fun i => fee x.1 i + 3)).sum := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, rangeCallFee]
      have hi := hfee (x.1, (List.range i).foldl (step x.1) x.2, i)
      exact Nat.add_le_add (Nat.add_le_add_right hi 3) ih
  exact Nat.add_le_add_right (hsum _) 3

/-- The same compiled traversal can use the coarser fixed-parameter budget
as its exposed work estimate. -/
def rangeCallsBounded (length : P → Nat) (step : P → S → Nat → S)
    (a : Algorithm (fun x : P × S × Nat => step x.1 x.2.1 x.2.2)) (fee : P → Nat → Nat)
    (hfee : ∀ x, a.cost x ≤ fee x.1 x.2.2) :
    Algorithm (fun x : P × S => (x.1, (List.range (length x.1)).foldl (step x.1) x.2)) :=
  (rangeCalls length step a).bound
    (fun x => ((List.range (length x.1)).map (fun i => fee x.1 i + 3)).sum + 3)
    (rangeCalls_cost_le length step a fee hfee)

end Engine.Algorithm
