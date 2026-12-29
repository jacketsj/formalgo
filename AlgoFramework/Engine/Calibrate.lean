import Engine.KernelMap

/-! Exponential search for sufficient allowance. A trial returns a flag
indicating success and preserves the original input. Failed trials are
repeated with double the previous allowance. -/

namespace Engine.Kernel

variable {A B : Type}

private def doubleNext (s : Nat × Nat) : Nat × Nat := (s.1 + 1, s.2 - 1)

/-- Double by constant increments, using one decreasing counter. -/
def double : Kernel Nat Nat :=
  ((loop (fun s : Nat × Nat => 0 < s.2) (act doubleNext)).prepare
    (fun n => (n, n))).map Prod.fst

theorem meets_double (n : Nat) : double.Meets n (fun m => m = n + n) (2 * n + 3) := by
  let I (s : Nat × Nat) := s.1 + s.2 = n + n
  have step : ∀ s, I s → 0 < s.2 → I (doubleNext s) ∧ (doubleNext s).2 < s.2 := by
    rintro ⟨a, b⟩ hs hb
    change a + b = n + n at hs
    simp [I, doubleNext]
    omega
  have start : I (n, n) := rfl
  have work := meets_rank_loop doubleNext I Prod.snd step start
  exact ((work.prepare (fun n : Nat => (n, n))).map Prod.fst (fun s hs => by
    have h := hs.1
    change s.1 + s.2 = n + n at h
    omega)).weaken (fun _ h => h) (by simp; omega)

private abbrev CalibrationState (A : Type) := (A × Nat) × Nat

private def calibrationBody (trial : Kernel (A × Nat) (A × Nat)) :
    Kernel (CalibrationState A) (CalibrationState A) :=
  ((trial.first Nat).prepare (fun s => ((s.1.1, s.2), s.2))).thenDo
    (branch (fun s => s.1.2 = 0) (double.second (A × Nat)) (act id))

/-- Run trials with allowances `1, 2, 4, …` and return the first successful
allowance together with the preserved input. -/
def calibrate (trial : Kernel (A × Nat) (A × Nat)) : Kernel A (A × Nat) :=
  ((loop (fun s : CalibrationState A => s.1.2 = 0) (calibrationBody trial)).prepare
    (fun x => ((x, 0), 1))).map (fun s => (s.1.1, s.2))

/-- Linear work in the threshold suffices whenever trials have linear
work in their allowance and their success flag detects that threshold. -/
theorem meets_calibrate (trial : Kernel (A × Nat) (A × Nat)) (x : A) (k c : Nat)
    (test : ∀ n, 0 < n → trial.Meets (x, n)
      (fun z => z.1 = x ∧ (z.2 ≠ 0 ↔ k < n)) (c * (n + 1))) :
    (calibrate trial).Meets x (fun z => z.1 = x ∧ k < z.2 ∧ z.2 ≤ 2 * (k + 1))
      ((4 * (2 * c + 8) + 3) * (k + 1)) := by
  let I (s : CalibrationState A) : Prop :=
    s.1.1 = x ∧ 0 < s.2 ∧ s.2 ≤ 2 * (k + 1) ∧ (s.1.2 ≠ 0 → k < s.2)
  let credit (s : CalibrationState A) : Nat :=
    if s.1.2 = 0 then (2 * c + 8) * (4 * (k + 1) - s.2) else 0
  have advance : ∀ s, I s → s.1.2 = 0 → ∃ t j,
      (calibrationBody trial).run s t j ∧ I t ∧ 1 + j + credit t ≤ credit s := by
    rintro ⟨⟨a, flag⟩, n⟩ ⟨ha, hn, hb, _⟩ hf
    change a = x at ha
    change flag = 0 at hf
    subst a
    obtain ⟨⟨a, f⟩, j, hr, ⟨ha, hflag⟩, hj⟩ := test n hn
    change a = x at ha
    subst a
    have firstRun : ((trial.first Nat).prepare
        (fun s : CalibrationState A => ((s.1.1, s.2), s.2))).run
        ((x, flag), n) ((x, f), n) (1 + j) :=
      ⟨((x, n), n), 1, j, ⟨rfl, rfl⟩, ⟨hr, rfl⟩, rfl⟩
    have hc := Nat.mul_le_mul_left c (show n + 1 ≤ n + n by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hc hj
    have hcost : 1 + (1 + j + (1 + (2 * n + 3))) ≤ (2 * c + 8) * n := by
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    by_cases h : f = 0
    · have hk : n ≤ k := Nat.le_of_not_gt (fun hk => (hflag.mpr hk) h)
      obtain ⟨m, l, hr', hm, hl⟩ := meets_double n
      subst m
      refine ⟨((x, f), n + n), 1 + j + (1 + l), ?_, ?_, ?_⟩
      · exact ⟨((x, f), n), 1 + j, 1 + l, firstRun,
          Or.inl ⟨h, l, ⟨hr', rfl⟩, rfl⟩, rfl⟩
      · simp [I, h]
        omega
      · simp only [credit, hf, h, if_pos]
        have he : 4 * (k + 1) - n = (4 * (k + 1) - (n + n)) + n := by omega
        rw [he, Nat.mul_add (2 * c + 8) (4 * (k + 1) - (n + n)) n]
        omega
    · have hk := hflag.mp h
      refine ⟨((x, f), n), 1 + j + (1 + 1), ?_, ?_, ?_⟩
      · exact ⟨((x, f), n), 1 + j, 1 + 1, firstRun,
          Or.inr ⟨h, 1, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · simp [I, h, hn, hb, hk]
      · change 1 + (1 + j + (1 + 1)) + (if f = 0 then (2 * c + 8) * (4 * (k + 1) - n) else 0) ≤
          (if flag = 0 then (2 * c + 8) * (4 * (k + 1) - n) else 0)
        rw [if_neg h, if_pos hf]
        have he := Nat.mul_le_mul_left (2 * c + 8)
          (show n ≤ 4 * (k + 1) - n by omega)
        omega
  have start : I ((x, 0), 1) := by simp [I]; omega
  have work := meets_loop I credit advance start
  have result := (work.prepare (fun x : A => ((x, 0), 1))).map
    (fun s => (s.1.1, s.2)) (goal := fun z => z.1 = x ∧ k < z.2 ∧ z.2 ≤ 2 * (k + 1))
    (fun s hs => ⟨hs.1.1, hs.1.2.2.2 hs.2, hs.1.2.2.1⟩)
  refine result.weaken (fun _ h => h) ?_
  simp only [credit, if_pos rfl]
  have hcap := Nat.mul_le_mul_left (2 * c + 8)
    (show 4 * (k + 1) - 1 ≤ 4 * (k + 1) by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm (2 * c + 8) 4] at hcap
  change 1 + ((2 * c + 8) * (4 * (k + 1) - 1) + 1) + 1 ≤ _
  rw [Nat.add_mul (4 * (2 * c + 8)) 3]
  omega

/-- A trial may change its working state on failure. Preserve the
invariant until a trial succeeds and keep the final state and budget. -/
theorem meets_calibrate_state (trial : Kernel (A × Nat) (A × Nat)) (x : A)
    (k c : Nat) (keep success : A → Prop) (init : keep x)
    (test : ∀ a, keep a → ∀ n, 0 < n → trial.Meets (a, n)
      (fun z => keep z.1 ∧ (z.2 ≠ 0 ↔ k < n) ∧ (z.2 ≠ 0 → success z.1))
      (c * (n + 1))) :
    (calibrate trial).Meets x (fun z => success z.1 ∧ k < z.2 ∧ z.2 ≤ 2 * (k + 1))
      ((4 * (2 * c + 8) + 3) * (k + 1)) := by
  let I (s : CalibrationState A) : Prop :=
    keep s.1.1 ∧ 0 < s.2 ∧ s.2 ≤ 2 * (k + 1) ∧
      (s.1.2 ≠ 0 → k < s.2 ∧ success s.1.1)
  let credit (s : CalibrationState A) : Nat :=
    if s.1.2 = 0 then (2 * c + 8) * (4 * (k + 1) - s.2) else 0
  have advance : ∀ s, I s → s.1.2 = 0 → ∃ t j,
      (calibrationBody trial).run s t j ∧ I t ∧ 1 + j + credit t ≤ credit s := by
    rintro ⟨⟨a, flag⟩, n⟩ ⟨ha, hn, hb, _⟩ hf
    change flag = 0 at hf
    obtain ⟨⟨b, f⟩, j, hr, ⟨hkeep, hflag, hsuccess⟩, hj⟩ := test a ha n hn
    have firstRun : ((trial.first Nat).prepare
        (fun s : CalibrationState A => ((s.1.1, s.2), s.2))).run
        ((a, flag), n) ((b, f), n) (1 + j) :=
      ⟨((a, n), n), 1, j, ⟨rfl, rfl⟩, ⟨hr, rfl⟩, rfl⟩
    have hc := Nat.mul_le_mul_left c (show n + 1 ≤ n + n by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hc hj
    have hcost : 1 + (1 + j + (1 + (2 * n + 3))) ≤ (2 * c + 8) * n := by
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    by_cases h : f = 0
    · have hk : n ≤ k := Nat.le_of_not_gt (fun hk => (hflag.mpr hk) h)
      obtain ⟨m, l, hr', hm, hl⟩ := meets_double n
      subst m
      refine ⟨((b, f), n + n), 1 + j + (1 + l), ?_, ?_, ?_⟩
      · exact ⟨((b, f), n), 1 + j, 1 + l, firstRun,
          Or.inl ⟨h, l, ⟨hr', rfl⟩, rfl⟩, rfl⟩
      · refine ⟨hkeep, by omega, by omega, fun hn => (hn h).elim⟩
      · simp only [credit, hf, h, if_pos]
        have he : 4 * (k + 1) - n = (4 * (k + 1) - (n + n)) + n := by omega
        rw [he, Nat.mul_add (2 * c + 8) (4 * (k + 1) - (n + n)) n]
        omega
    · have hk := hflag.mp h
      refine ⟨((b, f), n), 1 + j + (1 + 1), ?_, ?_, ?_⟩
      · exact ⟨((b, f), n), 1 + j, 1 + 1, firstRun,
          Or.inr ⟨h, 1, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨hkeep, hn, hb, fun hf => ⟨hk, hsuccess hf⟩⟩
      · change 1 + (1 + j + (1 + 1)) + (if f = 0 then (2 * c + 8) * (4 * (k + 1) - n) else 0) ≤
          (if flag = 0 then (2 * c + 8) * (4 * (k + 1) - n) else 0)
        rw [if_neg h, if_pos hf]
        have he := Nat.mul_le_mul_left (2 * c + 8)
          (show n ≤ 4 * (k + 1) - n by omega)
        omega
  have start : I ((x, 0), 1) := ⟨init, by omega, by omega, by simp⟩
  have work := meets_loop I credit advance start
  have result := (work.prepare (fun x : A => ((x, 0), 1))).map
    (fun s => (s.1.1, s.2)) (goal := fun z => success z.1 ∧ k < z.2 ∧ z.2 ≤ 2 * (k + 1))
    (fun s hs => ⟨(hs.1.2.2.2 hs.2).2, (hs.1.2.2.2 hs.2).1, hs.1.2.2.1⟩)
  refine result.weaken (fun _ h => h) ?_
  simp only [credit, if_pos rfl]
  have hcap := Nat.mul_le_mul_left (2 * c + 8)
    (show 4 * (k + 1) - 1 ≤ 4 * (k + 1) by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm (2 * c + 8) 4] at hcap
  change 1 + ((2 * c + 8) * (4 * (k + 1) - 1) + 1) + 1 ≤ _
  rw [Nat.add_mul (4 * (2 * c + 8)) 3]
  omega

/-- Return the state established by the first successful trial. -/
theorem meets_calibrate_result (trial : Kernel (A × Nat) (A × Nat)) (x : A)
    (k c : Nat) (keep success : A → Prop) (init : keep x)
    (test : ∀ a, keep a → ∀ n, 0 < n → trial.Meets (a, n)
      (fun z => keep z.1 ∧ (z.2 ≠ 0 ↔ k < n) ∧ (z.2 ≠ 0 → success z.1))
      (c * (n + 1))) :
    (calibrate trial).Meets x (fun z => success z.1) ((4 * (2 * c + 8) + 3) * (k + 1)) :=
  (meets_calibrate_state trial x k c keep success init test).weaken (fun _ h => h.1) le_rfl

/-- Calibrate a trial and then apply a separate kernel using the first
successful allowance. -/
def calibrate_then (trial : Kernel (A × Nat) (A × Nat)) (finish : Kernel (A × Nat) B) :
    Kernel A B := (calibrate trial).thenDo finish

/-- The final kernel need only meet its postcondition for allowances above
the threshold. Its linear allowance bound adds linear work in the threshold. -/
theorem meets_calibrate_then (trial : Kernel (A × Nat) (A × Nat))
    (finish : Kernel (A × Nat) B) (x : A) (k c d : Nat) {goal : B → Prop}
    (test : ∀ n, 0 < n → trial.Meets (x, n)
      (fun z => z.1 = x ∧ (z.2 ≠ 0 ↔ k < n)) (c * (n + 1)))
    (final : ∀ n, k < n → finish.Meets (x, n) goal (d * (n + 1))) :
    (calibrate_then trial finish).Meets x goal ((4 * (2 * c + 8) + 3 + 3 * d) * (k + 1)) := by
  apply (meets_calibrate trial x k c test).thenBudget (rest := fun z => d * (z.2 + 1))
  · rintro ⟨a, n⟩ ⟨ha, hn, _⟩
    change a = x at ha
    subst a
    exact final n hn
  · rintro ⟨a, n⟩ ⟨_, _, hb⟩
    have hd := Nat.mul_le_mul_left d (show n + 1 ≤ 3 * (k + 1) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm d 3] at hd
    change (4 * (2 * c + 8) + 3) * (k + 1) + d * (n + 1) ≤ _
    rw [Nat.add_mul (4 * (2 * c + 8) + 3) (3 * d)]
    omega

end Engine.Kernel
