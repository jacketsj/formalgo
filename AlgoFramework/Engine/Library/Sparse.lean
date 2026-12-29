import Engine.BasicAnalysis

/-! Sparse maintenance of finite additive observations under coordinate
replacement. An inverse support row enumerates the observations to be
updated when one coordinate changes. -/

namespace Engine.Sparse

open scoped BigOperators

variable {I J A G : Type*} [AddCommGroup G]

/-- Replacing a coordinate of a finite vector changes its sum by the
difference of the new and old contributions at that coordinate. -/
theorem sum_update [Fintype I] [DecidableEq I] (f : I → A → G)
    (x : I → A) (i : I) (v : A) :
    (∑ k, f k (Function.update x i v k)) =
      (∑ k, f k (x k)) + (f i v - f i (x i)) := by
  have keep : (∑ k ∈ Finset.univ.erase i, f k (Function.update x i v k)) =
      ∑ k ∈ Finset.univ.erase i, f k (x k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), keep,
    ← Finset.sum_erase_add _ (fun k => f k (x k)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  abel

section Scatter

variable [DecidableEq J]

/-- Add a delta at every enumerated observation. -/
def scatter (row : List J) (delta : J → G) (totals : J → G) : J → G :=
  row.foldl (fun t j => Function.update t j (t j + delta j)) totals

/-- An observation outside the enumerated row is unchanged. -/
theorem scatter_of_not_mem (row : List J) (delta totals : J → G) (j : J)
    (h : j ∉ row) : scatter row delta totals j = totals j := by
  induction row generalizing totals with
  | nil => rfl
  | cons k row ih =>
    have hjk : j ≠ k := fun h' => h (h' ▸ List.mem_cons_self)
    have hjr : j ∉ row := fun h' => h (List.mem_cons_of_mem _ h')
    change scatter row delta (Function.update totals k (totals k + delta k)) j = _
    rw [ih _ hjr, Function.update_of_ne hjk]

/-- A duplicate-free row adds precisely one delta at each of its members. -/
theorem scatter_of_mem (row : List J) (delta totals : J → G) (j : J)
    (hn : row.Nodup) (h : j ∈ row) :
    scatter row delta totals j = totals j + delta j := by
  induction row generalizing totals with
  | nil => simp at h
  | cons k row ih =>
    have hn' := List.nodup_cons.mp hn
    change scatter row delta (Function.update totals k (totals k + delta k)) j = _
    by_cases hjk : j = k
    · subst k
      rw [scatter_of_not_mem _ _ _ _ hn'.1, Function.update_self]
    · have hjr : j ∈ row := (List.mem_cons.mp h).resolve_left hjk
      rw [ih _ hn'.2 hjr, Function.update_of_ne hjk]

/-- If the row contains all potentially nonzero deltas, the sparse fold
agrees with pointwise addition. -/
theorem scatter_eq (row : List J) (delta totals : J → G)
    (hn : row.Nodup) (support : ∀ j, j ∉ row → delta j = 0) :
    scatter row delta totals = fun j => totals j + delta j := by
  funext j
  by_cases hj : j ∈ row
  · exact scatter_of_mem row delta totals j hn hj
  · rw [scatter_of_not_mem row delta totals j hj, support j hj, add_zero]

end Scatter

/-- A family of contributions and its inverse support. The row for a
coordinate may include zero contributions, and must include all potentially
nonzero contributions. -/
structure Family (I J A G : Type*) [AddCommGroup G] where
  contribution : I → J → A → G
  neighbors : I → List J
  nodup : ∀ i, (neighbors i).Nodup
  support : ∀ i j, j ∉ neighbors i → ∀ a, contribution i j a = 0

namespace Family

variable (f : Family I J A G)

/-- All observations of the vector, used as the cache specification. -/
def observe [Fintype I] (x : I → A) : J → G :=
  fun j => ∑ i, f.contribution i j (x i)

/-- The delta caused by changing one coordinate from an old value to a
new value. -/
def delta (i : I) (old new : A) : J → G :=
  fun j => f.contribution i j new - f.contribution i j old

theorem delta_of_not_mem (i : I) (old new : A) (j : J) (h : j ∉ f.neighbors i) :
    f.delta i old new j = 0 := by
  simp [delta, f.support i j h]

variable [DecidableEq J]

/-- The sparse update uses only the inverse support row of the edited coordinate. -/
def revise (x : I → A) (totals : J → G) (i : I) (v : A) : J → G :=
  scatter (f.neighbors i) (f.delta i (x i) v) totals

theorem revise_eq (x : I → A) (totals : J → G) (i : I) (v : A) :
    f.revise x totals i v = fun j => totals j + f.delta i (x i) v j :=
  scatter_eq _ _ _ (f.nodup i) (fun j h => f.delta_of_not_mem i (x i) v j h)

variable [DecidableEq I]

theorem observe_update [Fintype I] (x : I → A) (i : I) (v : A) :
    f.observe (Function.update x i v) = f.revise x (f.observe x) i v := by
  rw [revise_eq]
  funext j
  exact sum_update (fun k => f.contribution k j) x i v

/-- Apply a coordinate replacement to the underlying vector. -/
def replace (x : I → A) (e : I × A) : I → A :=
  Function.update x e.1 e.2

/-- A vector and its maintained observations, with an operation count for
the coordinate writes and the incident observation updates. -/
structure State (I J A G : Type*) where
  vector : I → A
  totals : J → G
  work : Nat

/-- Initialize the cache by taking the full observations. The work count
starts at zero and records subsequent edit operations. -/
def init [Fintype I] (x : I → A) : State I J A G :=
  ⟨x, f.observe x, 0⟩

/-- One vector write and one observation update per enumerated neighbor. -/
def step (s : State I J A G) (e : I × A) : State I J A G :=
  ⟨replace s.vector e, f.revise s.vector s.totals e.1 e.2,
    s.work + 1 + (f.neighbors e.1).length⟩

def batch (s : State I J A G) (edits : List (I × A)) : State I J A G :=
  edits.foldl f.step s

theorem step_correct [Fintype I] (s : State I J A G) (e : I × A)
    (h : s.totals = f.observe s.vector) :
    (f.step s e).totals = f.observe (f.step s e).vector := by
  change f.revise s.vector s.totals e.1 e.2 =
    f.observe (Function.update s.vector e.1 e.2)
  rw [h, observe_update]

/-- The vector after the sparse batch is the ordinary sequence of edits. -/
theorem batch_vector (s : State I J A G) (edits : List (I × A)) :
    (f.batch s edits).vector = edits.foldl replace s.vector := by
  induction edits generalizing s with
  | nil => rfl
  | cons e edits ih =>
    exact ih (f.step s e)

/-- The maintained family of observations agrees with a full recomputation
after any list of edits, including repeated coordinates. -/
theorem batch_correct [Fintype I] (s : State I J A G) (edits : List (I × A))
    (h : s.totals = f.observe s.vector) :
    (f.batch s edits).totals = f.observe (edits.foldl replace s.vector) := by
  rw [← batch_vector]
  induction edits generalizing s with
  | nil => exact h
  | cons e edits ih =>
    exact ih (f.step s e) (f.step_correct s e h)

/-- A batch starting with a freshly computed cache has the specified
observations after all the coordinate edits. -/
theorem batch_init_correct [Fintype I] (x : I → A) (edits : List (I × A)) :
    (f.batch (f.init x) edits).totals = f.observe (edits.foldl replace x) :=
  f.batch_correct (f.init x) edits rfl

/-- The total number of observation updates plus coordinate writes in
a batch. The estimate depends on the inverse support rows visited. -/
theorem batch_work (s : State I J A G) (edits : List (I × A)) :
    (f.batch s edits).work = s.work + edits.length +
      (edits.map (fun e => (f.neighbors e.1).length)).sum := by
  induction edits generalizing s with
  | nil => simp [batch]
  | cons e edits ih =>
    change (f.batch (f.step s e) edits).work =
      s.work + (e :: edits).length +
        ((e :: edits).map (fun e => (f.neighbors e.1).length)).sum
    rw [ih]
    simp [step, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A uniform bound on the incident row lengths gives a linear bound
on the number of counted operations. -/
theorem batch_work_le (s : State I J A G) (edits : List (I × A)) (d : Nat)
    (bound : ∀ i, (f.neighbors i).length ≤ d) :
    (f.batch s edits).work ≤ s.work + edits.length * (d + 1) := by
  rw [batch_work]
  have h : (edits.map (fun e => (f.neighbors e.1).length)).sum ≤ edits.length * d := by
    induction edits with
    | nil => simp
    | cons e edits ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
      have he := bound e.1
      omega
  rw [Nat.mul_add, Nat.mul_one]
  omega

end Family

end Engine.Sparse
