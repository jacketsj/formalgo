import Engine.Priority

namespace Engine.Priority.Queue

universe u

variable {A : Type u} {key : A → ℕ} (Q : Queue A key)

/-- Execute the same right-to-left insertion batch as `pushAll`, accumulating
the supplied cost of each insertion in the queue on which it runs. -/
def pushAllCost (charge : A → Q.Rep → ℕ) : List A → Q.Rep → ℕ
  | [], _ => 0
  | x :: xs, q => charge x (Q.pushAll xs q) + pushAllCost charge xs q

theorem pushAllCost_le (charge : A → Q.Rep → ℕ) {capacity unit : ℕ}
    (perPush : ∀ x q, Q.Valid q → (Q.contents q).length ≤ capacity → charge x q ≤ unit)
    (xs : List A) {q : Q.Rep} (hq : Q.Valid q)
    (hcapacity : xs.length + (Q.contents q).length ≤ capacity) :
    Q.pushAllCost charge xs q ≤ unit * xs.length := by
  induction xs with
  | nil => simp [pushAllCost]
  | cons x xs ih =>
    have hlen := Q.length_pushAll xs hq
    have hvalid := (Q.pushAll_spec xs hq).1
    have hpush := perPush x (Q.pushAll xs q) hvalid (by simp only [List.length_cons] at hcapacity; omega)
    have hbatch := ih (by simp only [List.length_cons] at hcapacity; omega)
    simp only [pushAllCost, List.length_cons, Nat.mul_succ]
    omega

/-- Execute the measured insertion once per item, returning the actual queue
along with the sum of the supplied insertion costs. -/
def pushAllMeasured (push : A → Q.Rep → Q.Rep × ℕ) : List A → Q.Rep → Q.Rep × ℕ
  | [], q => (q, 0)
  | x :: xs, q =>
    let batch := pushAllMeasured push xs q
    let next := push x batch.1
    (next.1, next.2 + batch.2)

theorem pushAllMeasured_eq (push : A → Q.Rep → Q.Rep × ℕ)
    (same : ∀ x q, (push x q).1 = Q.push x q) (xs : List A) (q : Q.Rep) :
    Q.pushAllMeasured push xs q =
      (Q.pushAll xs q, Q.pushAllCost (fun x q => (push x q).2) xs q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pushAllMeasured, ih, same, pushAll, pushAllCost]

/-- Monotonicity of the logarithm of the positive size used in queue bounds. -/
theorem log2_succ_le {a b : ℕ} (h : a ≤ b) : (a+1).log2 ≤ (b+1).log2 :=
  (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))

end Engine.Priority.Queue
