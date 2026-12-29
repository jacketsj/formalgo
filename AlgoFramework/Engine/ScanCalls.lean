import Engine.Algorithm
import Engine.BatchKernel

/-! Scan a supplied sequence with independently certified algorithm calls.
The input parameter remains available at every step, and the budget
includes the actual price of each call on the evolving accumulator. -/
namespace Engine.Algorithm

variable {X S A B : Type}

private def scanCallBody (step : X → S → A → S × B)
    (inner : Algorithm (fun z : X × S × A => step z.1 z.2.1 z.2.2)) :
    Algorithm (fun z : (X × S) × A =>
      ((z.1.1, (step z.1.1 z.1.2 z.2).1), (step z.1.1 z.1.2 z.2).2)) :=
  ((inner.first X).prepare (fun z : (X × S) × A => ((z.1.1, z.1.2, z.2), z.1.1))).map
    (fun z => ((z.2, z.1.1), z.1.2))

/-- Scan with an input list disjoint from the captured parameter.
Each call's price is evaluated on the mathematical prefix state. -/
def scanCaptured [Inhabited A] (step : X → S → A → S × B)
    (inner : Algorithm (fun z : X × S × A => step z.1 z.2.1 z.2.2)) :
    Algorithm (fun z : List A × X × S => Kernel.scanResult (step z.2.1) z.1 z.2.2) where
  kernel := (Kernel.batch (scanCallBody step inner).kernel).map (fun z => (z.1, z.2.2))
  cost z := ((List.range z.1.length).map (fun i =>
    inner.cost (z.2.1, (Kernel.scanResult (step z.2.1) (z.1.take i) z.2.2).2,
      (z.1[i]?).getD default) + 3)).sum + 2
  correct := by
    rintro ⟨xs, x, s⟩
    let body := scanCallBody step inner
    let fee := fun i => inner.cost (x, (Kernel.scanResult (step x) (xs.take i) s).2,
      (xs[i]?).getD default) + 3
    let state := fun pre => (Kernel.scanResult (step x) pre s).2
    have run : ∀ rest pre, xs = pre ++ rest →
        ∃ k, Kernel.Conversation body.kernel (x, state pre) rest
          (x, (Kernel.scanResult (step x) rest (state pre)).2)
          (Kernel.scanResult (step x) rest (state pre)).1 k ∧
          k ≤ (((List.range xs.length).drop pre.length).map fee).sum + 1 := by
      intro rest
      induction rest with
      | nil =>
        intro pre _
        exact ⟨1, .nil _, by omega⟩
      | cons a rest ih =>
        intro pre he
        have hlen : pre.length < xs.length := by rw [he]; simp
        have hpre : xs.take pre.length = pre := by rw [he, List.take_append_length]
        have hget : (xs[pre.length]?).getD default = a := by
          rw [he, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        have hstate : state (pre ++ [a]) = (step x (state pre) a).1 := by
          simp only [state, Kernel.scanResult_state, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
        obtain ⟨j, tail, hj⟩ := ih (pre ++ [a]) (by simpa [List.append_assoc] using he)
        rw [hstate] at tail
        obtain ⟨_, i, move, rfl, hi⟩ := body.correct ((x, state pre), a)
        have hd := List.drop_eq_getElem_cons (l := List.range xs.length)
          (i := pre.length) (by simpa using hlen)
        simp only [List.getElem_range] at hd
        have hfee : fee pre.length = inner.cost (x, state pre, a) + 3 := by
          simp only [fee, hpre, hget, state]
        refine ⟨1 + i + j, .cons move tail, ?_⟩
        change i ≤ 1 + inner.cost (x, state pre, a) + 1 at hi
        rw [hd, List.map_cons, List.sum_cons, hfee]
        simp only [List.length_append, List.length_singleton] at hj
        omega
    obtain ⟨k, hr, hk⟩ := run xs [] rfl
    let res := Kernel.scanResult (step x) xs s
    refine ⟨res, k + 1, ⟨(res.1, (x, res.2)), k, 1, hr, ⟨rfl, rfl⟩, rfl⟩, rfl, ?_⟩
    simp only [List.length_nil, List.drop_zero] at hk
    change k + 1 ≤ ((List.range xs.length).map fee).sum + 2
    omega

/-- Each scan step invokes a supplied plan. The indexed cost sum uses
the mathematical prefix state, including when the call's cost depends
on all preceding results. -/
def scanCalls [Inhabited A] (values : X → List A) (step : X → S → A → S × B) (seed : X → S)
    (inner : Algorithm (fun z : X × S × A => step z.1 z.2.1 z.2.2)) :
    Algorithm (fun x => Kernel.scanResult (step x) (values x) (seed x)) :=
  ((scanCaptured step inner).prepare (fun x => (values x, x, seed x))).bound
    (fun x => ((List.range (values x).length).map (fun i =>
      inner.cost (x, (Kernel.scanResult (step x) ((values x).take i) (seed x)).2,
        ((values x)[i]?).getD default) + 3)).sum + 3)
    (fun x => by
      change 1 + (((List.range (values x).length).map (fun i =>
        inner.cost (x, (Kernel.scanResult (step x) ((values x).take i) (seed x)).2,
          ((values x)[i]?).getD default) + 3)).sum + 2) ≤ _
      omega)

end Engine.Algorithm
