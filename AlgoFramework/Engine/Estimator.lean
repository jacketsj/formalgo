import Engine.Independent

open scoped BigOperators

namespace Engine.Estimator

open Independent

variable {Ω : Type*}

private def scan (score : Ω → ℚ) : (Ω × ℚ) → List Ω → Ω × ℚ
  | best, [] => best
  | best, x :: xs =>
    let value := score x
    scan score (if value < best.2 then (x, value) else best) xs

private theorem scan_spec (score : Ω → ℚ) (best : Ω × ℚ) (xs : List Ω)
    (h : best.2 = score best.1) :
    let result := scan score best xs
    result.2 = score result.1 ∧ result.2 ≤ best.2 ∧ ∀ x ∈ xs, result.2 ≤ score x := by
  induction xs generalizing best with
  | nil => simp [scan, h]
  | cons x xs ih =>
    by_cases hx : score x < best.2
    · obtain ⟨he, hb, hall⟩ := ih (x, score x) rfl
      refine ⟨by simpa [scan, hx] using he, ?_, ?_⟩
      · simpa [scan, hx] using hb.trans hx.le
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simpa [scan, hx] using hb
        · simpa [scan, hx] using hall y hy
    · obtain ⟨he, hb, hall⟩ := ih best h
      refine ⟨by simpa [scan, hx] using he, by simpa [scan, hx] using hb, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa [scan, hx] using hb.trans (le_of_not_gt hx)
      · simpa [scan, hx] using hall y hy

/-- Evaluate each candidate once against the cached best score. -/
def pick (score : Ω → ℚ) (a : Ω) (as : List Ω) : Ω :=
  (scan score (a, score a) as).1

theorem pick_min (score : Ω → ℚ) (a : Ω) (as : List Ω) {x : Ω}
    (hx : x ∈ a :: as) : score (pick score a as) ≤ score x := by
  obtain ⟨he, ha, hs⟩ := scan_spec score (a, score a) as rfl
  unfold pick
  rw [← he]
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hs x hx

/-- Prefixes are stored newest first. Each step evaluates the estimator once
per enumeration entry and never enumerates future draw lists. -/
def select (est : List Ω → ℕ → ℚ) (a : Ω) (as : List Ω) : ℕ → List Ω → List Ω
  | 0, pref => pref
  | T+1, pref =>
    let x := pick (fun x => est (x :: pref) T) a as
    select est a as T (x :: pref)

/-- Number of estimator evaluations with the given enumeration. -/
def evaluations (as : List Ω) (T : ℕ) : ℕ := T * (as.length + 1)

theorem evaluations_succ (as : List Ω) (T : ℕ) :
    evaluations as (T+1) = evaluations as T + (as.length + 1) := by
  simp [evaluations, Nat.add_mul]

private def scanCounted (score : Ω → ℚ) : (Ω × ℚ) → List Ω → (Ω × ℚ) × ℕ
  | best, [] => (best, 0)
  | best, x :: xs =>
    let value := score x
    let rest := scanCounted score (if value < best.2 then (x, value) else best) xs
    (rest.1, rest.2 + 1)

private theorem scanCounted_spec (score : Ω → ℚ) (best : Ω × ℚ) (xs : List Ω) :
    scanCounted score best xs = (scan score best xs, xs.length) := by
  induction xs generalizing best with
  | nil => rfl
  | cons x xs ih => simp [scanCounted, scan, ih]

private def pickCounted (score : Ω → ℚ) (a : Ω) (as : List Ω) : Ω × ℕ :=
  let result := scanCounted score (a, score a) as
  (result.1.1, result.2 + 1)

private theorem pickCounted_spec (score : Ω → ℚ) (a : Ω) (as : List Ω) :
    pickCounted score a as = (pick score a as, as.length + 1) := by
  simp [pickCounted, pick, scanCounted_spec]

/-- Execute the selector and count calls to the estimator, including the
first candidate of each scan. -/
def selectCounted (est : List Ω → ℕ → ℚ) (a : Ω) (as : List Ω) :
    ℕ → List Ω → List Ω × ℕ
  | 0, pref => (pref, 0)
  | T+1, pref =>
    let candidate := pickCounted (fun x => est (x :: pref) T) a as
    let rest := selectCounted est a as T (candidate.1 :: pref)
    (rest.1, rest.2 + candidate.2)

theorem selectCounted_spec (est : List Ω → ℕ → ℚ) (a : Ω) (as : List Ω)
    (T : ℕ) (pref : List Ω) :
    selectCounted est a as T pref = (select est a as T pref, evaluations as T) := by
  induction T generalizing pref with
  | zero => simp [selectCounted, select, evaluations]
  | succ T ih => simp [selectCounted, select, pickCounted_spec, ih, evaluations_succ]

theorem select_spec [Fintype Ω] (d : Law Ω) (est : List Ω → ℕ → ℚ)
    (a : Ω) (as : List Ω) (enumerates : ∀ x, x ∈ a :: as)
    (localStep : ∀ pref t, (∑ x, d.mass x * est (x :: pref) t) ≤ est pref (t+1))
    (T : ℕ) (pref : List Ω) :
    (select est a as T pref).length = pref.length + T ∧
      est (select est a as T pref) 0 ≤ est pref T := by
  induction T generalizing pref with
  | zero => simp [select]
  | succ T ih =>
    let x := pick (fun x => est (x :: pref) T) a as
    have decrease : est (x :: pref) T ≤ est pref (T+1) := calc
      _ = ∑ y, d.mass y * est (x :: pref) T := by rw [← Finset.sum_mul, d.total, one_mul]
      _ ≤ ∑ y, d.mass y * est (y :: pref) T := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (pick_min (fun z => est (z :: pref) T) a as (enumerates y)) (d.nonneg y)
      _ ≤ _ := localStep pref T
    obtain ⟨hlen, hlast⟩ := ih (x :: pref)
    exact ⟨by simpa [select, x, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen,
      hlast.trans decrease⟩

end Engine.Estimator
