import CompilerLab.Work

namespace QueueTrial
open CompilerLab

inductive Op where
  | push (x : Nat)
  | pop

def impl : Job.Method (List Nat × List Nat) Op (Option Nat)
  | (f, r), .push x => ⟨(none, (f, x :: r)), 1⟩
  | (x :: f, r), .pop => ⟨(some x, (f, r)), 1⟩
  | ([], r), .pop =>
    match r.reverse with
    | [] => ⟨(none, ([], [])), 1⟩
    | x :: f => ⟨(some x, (f, [])), r.length + 1⟩

def model : Job.Method (List Nat) Op (Option Nat)
  | a, .push x => ⟨(none, a ++ [x]), 2⟩
  | [], .pop => ⟨(none, []), 2⟩
  | x :: xs, .pop => ⟨(some x, xs), 2⟩

def rep (q : List Nat × List Nat) (a : List Nat) : Prop := q.1 ++ q.2.reverse = a

def potential (q : List Nat × List Nat) : Nat := q.2.length

theorem refinement : Job.Refines impl model rep potential := by
  constructor
  intro ⟨f, r⟩ a h i
  cases i with
  | push x =>
    subst a
    simp [impl, model, rep, potential, List.append_assoc]
    omega
  | pop =>
    subst a
    cases f with
    | cons x f => simp [impl, model, rep, potential]
    | nil =>
      cases hr : r.reverse with
      | nil =>
        simp [impl, model, rep, potential, hr]
        omega
      | cons x f =>
        simp [impl, model, rep, potential, hr]
        omega

theorem sequence (ops : List Op) :
    (Job.batch impl ([], []) ops).result.1 = (Job.batch model [] ops).result.1 ∧
    rep (Job.batch impl ([], []) ops).result.2 (Job.batch model [] ops).result.2 ∧
    (Job.batch impl ([], []) ops).work ≤ 2 * ops.length := by
  have h := refinement.batch_spec (s := ([], [])) (a := []) (by simp [rep]) ops
  have hw (a : List Nat) : (Job.batch model a ops).work = 2 * ops.length := by
    clear h
    induction ops generalizing a with
    | nil => simp [Job.batch]
    | cons i is ih =>
      simp only [Job.batch, ih, List.length_cons]
      cases i <;> cases a <;> simp [model] <;> omega
  refine ⟨h.1, h.2.1, ?_⟩
  have hc := h.2.2
  rw [hw] at hc
  change _ + _ ≤ _ + 0 at hc
  omega
end QueueTrial
