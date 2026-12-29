import CompilerLab.Work
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

namespace EllipsoidTrial

open CompilerLab

structure Row where
  a : ℚ
  b : ℚ

def Row.Holds (r : Row) (x : ℚ) : Prop := r.a * x ≤ r.b

def Feasible (rows : List Row) (x : ℚ) : Prop :=
  ∀ r ∈ rows, r.Holds x

def violated (x : ℚ) : List Row → Option Row
  | [] => none
  | r :: rs => if r.a * x ≤ r.b then violated x rs else some r

theorem violated_spec (x : ℚ) (rows : List Row) :
    match violated x rows with
    | none => Feasible rows x
    | some r => r ∈ rows ∧ ¬ r.Holds x := by
  induction rows with
  | nil => simp [violated, Feasible]
  | cons r rs ih =>
    by_cases hr : r.a * x ≤ r.b
    · rw [violated, if_pos hr]
      cases he : violated x rs with
      | none =>
        rw [he] at ih
        intro s hs
        rcases List.mem_cons.mp hs with h | h
        · subst s
          exact hr
        · exact ih s h
      | some s =>
        rw [he] at ih
        exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
    · rw [violated, if_neg hr]
      exact ⟨by simp, hr⟩

inductive State where
  | searching (lo hi : ℚ)
  | found (x : ℚ)

def midpoint (lo hi : ℚ) := (lo + hi) / 2

/-- One work unit allows one scan of the fixed input and constant rational
arithmetic. A completed state incurs no work. -/
def step (rows : List Row) : State → Job State
  | .found x => ⟨.found x, 0⟩
  | .searching lo hi =>
    let c := midpoint lo hi
    match violated c rows with
    | none => ⟨.found c, 1⟩
    | some r =>
      if 0 < r.a then ⟨.searching lo c, 1⟩ else ⟨.searching c hi, 1⟩

def width (initial : ℚ) : ℕ → ℚ
  | 0 => initial
  | n+1 => width initial n / 2

def Invariant (rows : List Row) (bound : ℚ) : State → Prop
  | .found x => Feasible rows x
  | .searching lo hi =>
    (∀ x, Feasible rows x → lo ≤ x ∧ x ≤ hi) ∧ hi - lo ≤ bound

private theorem next (rows : List Row) (bound : ℚ) (s : State)
    (hs : Invariant rows bound s) :
    (step rows s).Meets (Invariant rows (bound / 2)) 1 := by
  cases s with
  | found x => exact ⟨hs, Nat.zero_le _⟩
  | searching lo hi =>
    change (∀ x, Feasible rows x → lo ≤ x ∧ x ≤ hi) ∧ hi - lo ≤ bound at hs
    have horacle := violated_spec (midpoint lo hi) rows
    cases he : violated (midpoint lo hi) rows with
    | none =>
      rw [he] at horacle
      simpa [step, he, Job.Meets, Invariant] using horacle
    | some r =>
      rw [he] at horacle
      have hc : r.b < r.a * midpoint lo hi := lt_of_not_ge horacle.2
      by_cases hp : 0 < r.a
      · simp only [step, he, if_pos hp, Job.Meets, Invariant]
        refine ⟨⟨?_, ?_⟩, le_rfl⟩
        · intro x hx
          refine ⟨(hs.1 x hx).1, le_of_not_gt ?_⟩
          intro h
          exact (not_lt_of_ge (hx r horacle.1))
            (hc.trans (mul_lt_mul_of_pos_left h hp))
        · unfold midpoint
          linarith [hs.2]
      · simp only [step, he, if_neg hp, Job.Meets, Invariant]
        refine ⟨⟨?_, ?_⟩, le_rfl⟩
        · intro x hx
          refine ⟨le_of_not_gt ?_, (hs.1 x hx).2⟩
          intro h
          have hm := mul_le_mul_of_nonpos_left (le_of_lt h) (le_of_not_gt hp)
          exact (not_lt_of_ge (hx r horacle.1)) (hc.trans_le hm)
        · unfold midpoint
          linarith [hs.2]

def solve (rows : List Row) (lo hi : ℚ) (fuel : ℕ) : Job (Option ℚ) :=
  let run := Job.iterate (step rows) fuel (.searching lo hi)
  ⟨match run.result with
    | .found x => some x
    | .searching _ _ => none, run.work⟩

/-- Exact one-dimensional central cuts. The input bracket contains the entire
feasible set. If nonempty, that set must contain two feasible points at least
`gap` apart. The supplied fuel must halve the initial width below `gap`.
Work bounds full input scans plus a constant number of rational operations
per charged step. Rational bit complexity is outside this cost model. -/
theorem solve_spec (rows : List Row) (lo hi gap : ℚ) (fuel : ℕ)
    (initial : ∀ x, Feasible rows x → lo ≤ x ∧ x ≤ hi)
    (separation : (∃ x, Feasible rows x) →
      ∃ a b, Feasible rows a ∧ Feasible rows b ∧ gap ≤ b - a)
    (small : width (hi - lo) fuel < gap) :
    (solve rows lo hi fuel).Meets
      (fun answer => match answer with
        | some x => Feasible rows x
        | none => ¬ ∃ x, Feasible rows x) fuel := by
  have spec := Job.iterate_spec (step rows)
    (fun n => Invariant rows (width (hi - lo) n)) 1 fuel
    (fun i _ s hs => next rows (width (hi - lo) i) s hs)
    (.searching lo hi) ⟨initial, le_rfl⟩
  obtain ⟨hinv, hwork⟩ := spec
  unfold Job.Meets solve
  refine ⟨?_, by simpa using hwork⟩
  dsimp only
  cases he : (Job.iterate (step rows) fuel (.searching lo hi)).result with
  | found x =>
    rw [he] at hinv
    exact hinv
  | searching l u =>
    rw [he] at hinv
    intro existsFeasible
    obtain ⟨a, b, ha, hb, hab⟩ := separation existsFeasible
    change (∀ x, Feasible rows x → l ≤ x ∧ x ≤ u) ∧
      u - l ≤ width (hi - lo) fuel at hinv
    linarith [(hinv.1 a ha).1, (hinv.1 b hb).2, hinv.2]

end EllipsoidTrial
