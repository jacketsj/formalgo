import Staging.Kit

namespace Counter

open CompilerLab

/-- The head is the least significant bit and absent bits are zero. -/
def value : List Bool → ℕ
  | [] => 0
  | false :: bits => 2 * value bits
  | true :: bits => 2 * value bits + 1

def potential : List Bool → ℕ
  | [] => 0
  | false :: bits => potential bits
  | true :: bits => potential bits + 1

/-- Each step charges one bit change, including the new highest bit on overflow. -/
def inc : List Bool → Job (List Bool)
  | [] => ⟨[true], 1⟩
  | false :: bits => ⟨true :: bits, 1⟩
  | true :: bits =>
    let next := inc bits
    ⟨false :: next.result, next.work + 1⟩

theorem inc_value (bits : List Bool) : value (inc bits).result = value bits + 1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    cases bit
    · simp only [inc, value]
    · simp only [inc, value, ih]
      omega

theorem inc_work (bits : List Bool) :
    (inc bits).work + potential (inc bits).result ≤ 2 + potential bits := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
    cases bit <;> simp only [inc, potential] <;> omega

def impl : Job.Method (List Bool) Unit Unit := fun bits _ =>
  let next := inc bits
  ⟨((), next.result), next.work⟩

def model : Job.Method ℕ Unit Unit := fun n _ => ⟨((), n + 1), 2⟩

def represents (bits : List Bool) (n : ℕ) : Prop := value bits = n

theorem refinement : Job.Refines impl model represents potential := by
  constructor
  intro bits n h _
  change value bits = n at h
  exact ⟨rfl, by change value (inc bits).result = n + 1; rw [inc_value, h],
    inc_work bits⟩

theorem model_count (n : ℕ) (xs : List Unit) :
    (Job.batch model n xs).result.2 = n + xs.length := by
  induction xs generalizing n with
  | nil => simp [Job.batch]
  | cons i xs ih =>
    change (Job.batch model (n + 1) xs).result.2 = n + (xs.length + 1)
    rw [ih]
    omega

/-- Any sequence of increments from any representation, in units of bit changes. -/
theorem run (bits : List Bool) (xs : List Unit) :
    (Job.batch impl bits xs).Meets (fun r => value r.2 = value bits + xs.length)
      (2 * xs.length + potential bits) := by
  obtain ⟨⟨_, h⟩, work⟩ :=
    refinement.fixed_price 2 (fun _ _ => le_rfl)
      (s := bits) (a := value bits) rfl xs
  change value (Job.batch impl bits xs).result.2 =
    (Job.batch model (value bits) xs).result.2 at h
  rw [model_count] at h
  exact ⟨h, work⟩

theorem run_empty (xs : List Unit) :
    (Job.batch impl [] xs).Meets (fun r => value r.2 = xs.length) (2 * xs.length) := by
  simpa [value, potential] using run [] xs

end Counter
