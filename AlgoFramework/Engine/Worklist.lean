import Engine.QueueCost

namespace Engine.Priority.Worklist

universe u v

variable {A : Type u} {S : Type v} {key : A → ℕ} {Q : Queue A key}

/-- Measured operations erase to the underlying queue. A failed pop costs zero. -/
structure Meter (Q : Queue A key) where
  push : A → Q.Rep → Q.Rep × ℕ
  pop : Q.Rep → Option (A × Q.Rep × ℕ)
  push_eq : ∀ x q, (push x q).1 = Q.push x q
  pop_eq : ∀ q, (pop q).map (fun (x, r, _) => (x, r)) = Q.pop q

structure Run (S : Type v) where
  state : S
  pushes : ℕ
  pops : ℕ
  charge : ℕ

variable (M : Meter Q) (expand : S → A → S × List A)

/-- Process at most `fuel` successful pops. The generated items are inserted
in the same order as `Queue.pushAll`. -/
def drain : ℕ → S → Q.Rep → Run S
  | 0, s, _ => ⟨s, 0, 0, 0⟩
  | fuel + 1, s, q =>
    match M.pop q with
    | none => ⟨s, 0, 0, 0⟩
    | some (x, rest, c) =>
      let (next, xs) := expand s x
      let (queue, batch) := Q.pushAllMeasured M.push xs rest
      let r := drain fuel next queue
      ⟨r.state, xs.length + r.pushes, 1 + r.pops, c + batch + r.charge⟩

def run (fuel : ℕ) (s : S) (seed : List A) : Run S :=
  let (q, c) := Q.pushAllMeasured M.push seed Q.empty
  let r := drain M expand fuel s q
  ⟨r.state, seed.length + r.pushes, r.pops, c + r.charge⟩

/-- Erase the measured operations to the queue's ordinary push and pop.
The resulting worker counts successful pops and all pushes. -/
def drainOrdinary : ℕ → S → Q.Rep → S × ℕ × ℕ
  | 0, s, _ => (s, 0, 0)
  | fuel + 1, s, q =>
    match Q.pop q with
    | none => (s, 0, 0)
    | some (x, rest) =>
      let (next, xs) := expand s x
      let (s', pushes, pops) := drainOrdinary fuel next (Q.pushAll xs rest)
      (s', xs.length + pushes, 1 + pops)

theorem drain_eq (fuel : ℕ) (s : S) (q : Q.Rep) :
    let r := drain M expand fuel s q
    (r.state, r.pushes, r.pops) = drainOrdinary (Q := Q) expand fuel s q := by
  induction fuel generalizing s q with
  | zero => rfl
  | succ fuel ih =>
    have he := M.pop_eq q
    cases h : M.pop q with
    | none =>
      simp only [h, Option.map_none] at he
      simp only [drain, h, drainOrdinary, ← he]
    | some item =>
      obtain ⟨x, rest, c⟩ := item
      simp only [h, Option.map_some] at he
      simp only [drain, h, drainOrdinary, ← he, Q.pushAllMeasured_eq M.push M.push_eq]
      exact congrArg (fun r : S × ℕ × ℕ => (r.1, (expand s x).2.length + r.2.1, 1 + r.2.2))
        (ih (expand s x).1 (Q.pushAll (expand s x).2 rest))

theorem run_eq (fuel : ℕ) (s : S) (seed : List A) :
    let r := run M expand fuel s seed
    let r' := drainOrdinary (Q := Q) expand fuel s (Q.pushAll seed Q.empty)
    (r.state, r.pushes, r.pops) = (r'.1, seed.length + r'.2.1, r'.2.2) := by
  simp only [run, Q.pushAllMeasured_eq M.push M.push_eq]
  exact congrArg (fun r : S × ℕ × ℕ => (r.1, seed.length + r.2.1, r.2.2))
    (drain_eq M expand fuel s (Q.pushAll seed Q.empty))

variable (potential : S → ℕ) (m pushUnit popUnit : ℕ)
variable (generated : ∀ s x, (expand s x).2.length + potential (expand s x).1 ≤ potential s)
variable (push_bound : ∀ x q, Q.Valid q → (Q.contents q).length ≤ m → (M.push x q).2 ≤ pushUnit)
variable (pop_bound : ∀ {q x r c}, Q.Valid q → (Q.contents q).length ≤ m →
    M.pop q = some (x, r, c) → c ≤ popUnit)

include generated push_bound pop_bound in
theorem drain_bound (fuel : ℕ) (s : S) (q : Q.Rep) (hq : Q.Valid q)
    (hcap : (Q.contents q).length + potential s ≤ m) :
    let r := drain M expand fuel s q
    r.pushes ≤ potential s ∧ r.pops ≤ (Q.contents q).length + potential s ∧
      r.charge ≤ pushUnit * r.pushes + popUnit * r.pops := by
  induction fuel generalizing s q with
  | zero => simp [drain]
  | succ fuel ih =>
    cases hp : M.pop q with
    | none => simp [drain, hp]
    | some item =>
      obtain ⟨x, rest, c⟩ := item
      have hc := pop_bound hq (by omega) hp
      have he := M.pop_eq q
      simp only [hp, Option.map_some] at he
      obtain ⟨hrest, perm, _⟩ := Q.pop_some hq he.symm
      have hlen := perm.length_eq
      simp only [List.length_cons] at hlen
      let next := (expand s x).1
      let xs := (expand s x).2
      have hgen : xs.length + potential next ≤ potential s := generated s x
      have hbatch := Q.pushAllCost_le (fun x q => (M.push x q).2) push_bound xs hrest (by omega)
      have hnextLen := Q.length_pushAll xs hrest
      let queue := Q.pushAll xs rest
      obtain ⟨hpush, hpop, hcost⟩ := ih next queue (Q.pushAll_spec xs hrest).1
        (show (Q.contents queue).length + potential next ≤ m from by
          change (Q.contents (Q.pushAll xs rest)).length + potential next ≤ m
          omega)
      simp only [drain, hp, Q.pushAllMeasured_eq M.push M.push_eq]
      let out := drain M expand fuel next queue
      change out.pushes ≤ potential next at hpush
      change out.pops ≤ (Q.contents (Q.pushAll xs rest)).length + potential next at hpop
      change out.charge ≤ pushUnit * out.pushes + popUnit * out.pops at hcost
      change xs.length + out.pushes ≤ potential s ∧
        1 + out.pops ≤ (Q.contents q).length + potential s ∧
        c + Q.pushAllCost (fun x q => (M.push x q).2) xs rest + out.charge ≤
          pushUnit * (xs.length + out.pushes) + popUnit * (1 + out.pops)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      exact ⟨by omega, by omega, by omega⟩

include generated push_bound pop_bound in
theorem run_bound (fuel : ℕ) (s : S) (seed : List A)
    (hcap : seed.length + potential s ≤ m) :
    let r := run M expand fuel s seed
    r.pushes ≤ seed.length + potential s ∧ r.pops ≤ seed.length + potential s ∧
      r.charge ≤ (pushUnit + popUnit) * (seed.length + potential s) := by
  have hlen := Q.length_pushAll seed Q.empty_valid
  rw [Q.empty_contents, List.length_nil, Nat.add_zero] at hlen
  have hseed := Q.pushAllCost_le (fun x q => (M.push x q).2) push_bound seed
    Q.empty_valid (by rw [Q.empty_contents]; simp; omega)
  obtain ⟨hp, hn, hc⟩ := drain_bound M expand potential m pushUnit popUnit generated push_bound
    pop_bound fuel s (Q.pushAll seed Q.empty) (Q.pushAll_spec seed Q.empty_valid).1 (by rwa [hlen])
  simp only [run, Q.pushAllMeasured_eq M.push M.push_eq]
  let r := drain M expand fuel s (Q.pushAll seed Q.empty)
  change r.pushes ≤ potential s at hp
  change r.pops ≤ (Q.contents (Q.pushAll seed Q.empty)).length + potential s at hn
  rw [hlen] at hn
  change r.charge ≤ pushUnit * r.pushes + popUnit * r.pops at hc
  change seed.length + r.pushes ≤ seed.length + potential s ∧
    r.pops ≤ seed.length + potential s ∧
    Q.pushAllCost (fun x q => (M.push x q).2) seed Q.empty + r.charge ≤
      (pushUnit + popUnit) * (seed.length + potential s)
  refine ⟨by omega, hn, ?_⟩
  calc
    _ ≤ pushUnit * seed.length + (pushUnit * r.pushes + popUnit * r.pops) := Nat.add_le_add hseed hc
    _ = pushUnit * (seed.length + r.pushes) + popUnit * r.pops := by rw [Nat.mul_add]; omega
    _ ≤ (pushUnit + popUnit) * (seed.length + potential s) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ hn)

end Engine.Priority.Worklist
