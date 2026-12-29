import CompilerLab.Work

namespace StoreTrial
open CompilerLab

inductive Op where
  | get (key : Nat)
  | put (key value : Nat)
  | snapshot
  | rollback

abbrev Log := List (Nat × Nat)
abbrev View := (Nat → Option Nat) × Nat
abbrev State (α : Type) := α × List α

def update (f : Nat → Option Nat) (k v : Nat) : Nat → Option Nat :=
  fun q => if q = k then some v else f q

def decode : Log → Nat → Option Nat
  | [] => fun _ => none
  | (k,v) :: xs => update (decode xs) k v

-- Work counts key comparisons during reads. Other operations perform none.
def scan (q : Nat) : Log → Job (Option Nat)
  | [] => ⟨none, 0⟩
  | (k,v) :: xs =>
    if q = k then ⟨some v, 1⟩
    else let tail := scan q xs
         ⟨tail.result, tail.work + 1⟩

theorem scan_spec (q : Nat) (xs : Log) :
    (scan q xs).result = decode xs q ∧ (scan q xs).work ≤ xs.length := by
  induction xs with
  | nil => simp [scan, decode]
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    by_cases h : q = k
    · simp [scan, decode, update, h]
    · simpa [scan, decode, update, h] using
        And.intro ih.1 (Nat.succ_le_succ ih.2)

-- Snapshots push immutable versions. Rollback pops the most recent snapshot.
-- A rollback on an empty stack leaves the current version in place.
def method {α : Type} (read : α → Nat → Job (Option Nat))
    (write : α → Nat → Nat → α) : Job.Method (State α) Op (Option Nat)
  | (x, stack), .get k => ⟨((read x k).result, (x, stack)), (read x k).work⟩
  | (x, stack), .put k v => ⟨(none, (write x k v, stack)), 0⟩
  | (x, stack), .snapshot => ⟨(none, (x, x :: stack)), 0⟩
  | (x, []), .rollback => ⟨(none, (x, [])), 0⟩
  | (_, saved :: rest), .rollback => ⟨(none, (saved, rest)), 0⟩

def impl := method (fun xs k => scan k xs) (fun xs k v => (k,v) :: xs)
def model := method (fun (x : View) k => ⟨x.1 k, x.2⟩)
    (fun x k v => (update x.1 k v, x.2 + 1))

def view (xs : Log) : View := (decode xs, xs.length)

def represent (s : State Log) (a : State View) : Prop :=
  (view s.1, s.2.map view) = a

theorem refinement : Job.Refines impl model represent (fun _ => 0) := by
  constructor
  rintro ⟨x, stack⟩ a h op
  change (view x, stack.map view) = a at h
  subst a
  cases op with
  | get k =>
    simpa [impl, model, method, represent, view] using
      And.intro (scan_spec k x).1 (scan_spec k x).2
  | put k v => simp [impl, model, method, represent, view, decode]
  | snapshot => simp [impl, model, method, represent]
  | rollback => cases stack <;> simp [impl, model, method, represent]

def empty : State Log := ([], [])
def emptyView : State View := ((fun _ => none, 0), [])

-- The model allocates one comparison of budget per log entry in the active
-- version for each read, including obsolete writes to the same key.
theorem all_operations (ops : List Op) :
    (Job.batch impl empty ops).result.1 = (Job.batch model emptyView ops).result.1 ∧
    represent (Job.batch impl empty ops).result.2 (Job.batch model emptyView ops).result.2 ∧
    (Job.batch impl empty ops).work ≤ (Job.batch model emptyView ops).work := by
  simpa using refinement.batch_spec (s := empty) (a := emptyView) (by rfl) ops

end StoreTrial
