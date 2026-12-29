import Engine.EventState
import Engine.Process
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! A scheduling policy is independent of the store. A finite set of slots
is needed only for this implementation of the progress argument. -/
namespace Engine
open Priority

structure Scheduler (A : Type) (rank : A → Nat) where
  queue : Queue A rank
  meter : Worklist.Meter queue

namespace Scheduler
variable {A : Type} {rank : A → Nat}

def heap (rank : A → Nat) : Scheduler A rank := ⟨Leftist.queue rank, Leftist.meter rank⟩

/-- Attach an uninstrumented implementation. No cost theorem is exported for it. -/
def plain (q : Queue A rank) : Scheduler A rank where
  queue := q
  meter := {
    push := fun x r => (q.push x r,0)
    pop := fun r => (q.pop r).map fun (x,t) => (x,t,0)
    push_eq := fun _ _ => rfl
    pop_eq := by intro r; cases q.pop r <;> rfl }

def list [DecidableEq A] (rank : A → Nat) := plain (Queue.list rank)

variable {S : Type}

/-- Eligibility depends on the producer and initial input. The representation
invariant is private to the scheduling proof. -/
def Selects (policy : Scheduler A rank) (expand : S → A → S × List A)
    (init : S) (seed : List A) (safe : S → A → List A → Prop) : Prop :=
  ∃ order : S → policy.queue.Rep → Prop,
    order init (policy.queue.pushAll seed policy.queue.empty) ∧
    ∀ s q x rest, policy.queue.Valid q → order s q → policy.queue.pop q = some (x,rest) →
      safe s x (policy.queue.contents rest) ∧
        order (expand s x).1 (policy.queue.pushAll (expand s x).2 rest)

theorem least (policy : Scheduler A rank) (expand : S → A → S × List A)
    (init : S) (seed : List A) :
    policy.Selects expand init seed (fun _ x rest => ∀ y ∈ rest, rank x ≤ rank y) := by
  refine ⟨fun _ _ => True,trivial,?_⟩
  intro _ _ x _ valid _ pop
  obtain ⟨_,perm,minimum⟩ := policy.queue.pop_some valid pop
  exact ⟨fun y hy => minimum y (perm.mem_iff.mpr (List.mem_cons_of_mem x hy)),trivial⟩

/-- The number of requests is independent of the meter used to price them. -/
theorem counts (policy : Scheduler A rank) (expand : S → A → S × List A)
    (potential : S → Nat)
    (pays : ∀ s x, (expand s x).2.length + potential (expand s x).1 ≤ potential s)
    (fuel : Nat) (init : S) (seed : List A) :
    let m := seed.length + potential init
    let r := Worklist.run policy.meter expand fuel init seed
    r.pushes ≤ m ∧ r.pops ≤ m := by
  let zero := (plain policy.queue).meter
  have bound := Worklist.run_bound zero expand potential (seed.length + potential init)
    0 0 pays (fun _ _ _ _ => le_rfl) (by
      intro q x r c _ _ h
      change (policy.queue.pop q).map _ = some (x,r,c) at h
      cases e : policy.queue.pop q with
      | none => simp [e] at h
      | some pair =>
        cases pair
        simp only [e,Option.map_some] at h
        cases h
        exact le_rfl) fuel init seed le_rfl
  have eq := (Worklist.run_eq policy.meter expand fuel init seed).trans
    (Worklist.run_eq zero expand fuel init seed).symm
  obtain ⟨_,push,pop⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  dsimp only
  rw [push,pop]
  exact ⟨bound.1,bound.2.1⟩

end Scheduler

namespace Events
variable {K A : Type} [Fintype K] [DecidableEq K]
    (p : Events K A) (cap : K → Nat) (D : Dictionary.Implementation K A)

private def credit (s : D.State) (k : K) :=
  if (D.lookup s k).isSome then 0 else cap k

def potential (s : D.State) := ∑ k, credit cap D s k

def budget := p.seeds.length + ∑ k, cap k

theorem pays (bound : ∀ a, (p.issue a).length ≤ cap (p.slot a)) (s : D.State) (x : A) :
    (p.handle D s x).2.length + potential cap D (p.handle D s x).1 ≤ potential cap D s := by
  cases hx : D.lookup s (p.slot x) with
  | some a => simp [handle,hx]
  | none =>
    let k := p.slot x
    let t := D.update s k x
    have keep : ∑ i ∈ Finset.univ.erase k, credit cap D t i =
        ∑ i ∈ Finset.univ.erase k, credit cap D s i := by
      apply Finset.sum_congr rfl
      intro i hi
      have ne := (Finset.mem_erase.mp hi).1.symm
      simp only [credit,t,D.lookup_update,if_neg ne]
    have old : credit cap D s k = cap k := by simp [credit,k,hx]
    have new : credit cap D t k = 0 := by simp [credit,t,D.lookup_update]
    simp only [handle,hx,potential]
    change (p.issue x).length + ∑ i, credit cap D t i ≤ ∑ i, credit cap D s i
    rw [← Finset.sum_erase_add _ (credit cap D t) (Finset.mem_univ k),
      ← Finset.sum_erase_add _ (credit cap D s) (Finset.mem_univ k), keep, old, new]
    have b : (p.issue x).length ≤ cap k := bound x
    omega

variable {rank : A → Nat} (policy : Scheduler A rank)

def execute := Worklist.run policy.meter (p.handle D) (p.budget cap) D.empty p.seeds

theorem budget_eq : p.budget cap = p.seeds.length + potential cap D D.empty := by
  simp [budget,potential,credit,D.lookup_empty]

theorem closedWith {key : A → Nat} (other : Scheduler A key)
    (selects : other.Selects (p.handle D) D.empty p.seeds
      (fun _ x rest => ∀ y ∈ rest, rank x ≤ rank y))
    (bound : ∀ a, (p.issue a).length ≤ cap (p.slot a)) (law : p.Ordered rank) :
    p.Closed rank (D.lookup (p.execute cap D other).state) := by
  obtain ⟨order,start,pick⟩ := selects
  unfold execute
  rw [p.budget_eq cap D]
  apply p.pending_finish
  exact Worklist.completeWhen other.meter (p.handle D) (potential cap D) D.empty p.seeds
    (fun s q => p.Pending rank (D.lookup s) q) _ order start pick (p.pending_initial D rank)
    (fun s => p.pending_perm rank (D.lookup s)) (p.pending_step D rank law) (p.pays cap D bound)

theorem closed (bound : ∀ a, (p.issue a).length ≤ cap (p.slot a))
    (law : p.Ordered rank) :
    p.Closed rank (D.lookup (p.execute cap D policy).state) :=
  p.closedWith cap D policy (policy.least _ _ _) bound law

theorem heap_bound (rank : A → Nat) (bound : ∀ a, (p.issue a).length ≤ cap (p.slot a)) :
    let m := p.budget cap
    let r := p.execute cap D (.heap rank)
    r.pushes ≤ m ∧ r.pops ≤ m ∧ r.charge ≤ (1 + 3 * Nat.log 2 (m + 1)) * m := by
  have he := p.budget_eq cap D
  simpa only [execute,Scheduler.heap,← he] using
    Leftist.worklist rank (p.handle D) (potential cap D) (p.pays cap D bound)
      (p.budget cap) D.empty p.seeds

end Events
end Engine
