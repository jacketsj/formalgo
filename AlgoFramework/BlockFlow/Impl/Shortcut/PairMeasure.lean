import BlockFlow.Impl.Shortcut.StoreWork
import BlockFlow.Impl.Shortcut.Pair
import Engine.Charged

/-!
# Measured opaque pairing with eager adjacency updates

Inspect the dead prefixes, select the live records, then run the
same opaque splice. All structural updates use materialized
direction vectors. The meter observes the exact number of skipped
records even if a lookup fails. The remaining constant-size block
includes at most two record erasures and two replacement insertions.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- One measured pairing. The constant local allowance covers
address reads/writes, branch and record bookkeeping; the variable
allowance counts the actual skipped incidence records. -/
def pairMeasured (idx : V ↪ Fin k) (s : Store A V k) (v : V) :
    Method (OpRet A) (Charged (Option (PairReply A V k))) := do
  let t := s.trimAdjEager idx true v
  let u := t.1.trimAdjEager idx false v
  let bill := 64 + t.2 + u.2
  match u.1.headRecord idx true v, u.1.headRecord idx false v with
  | some (i, a), some (j, b) =>
    let es ← Record.splice a b
    pure ⟨some ⟨Store.insertAllEager idx es ((u.1.erase idx i a).erase idx j b),
      t.2 + u.2, [a.tail, b.head]⟩, bill⟩
  | _, _ => pure ⟨none, bill⟩

-- Sketch: Substitute the eager storage equalities. The splice
-- makes identical requests and its returned store is equal.
theorem pairMeasured_value (idx : V ↪ Fin k) (s : Store A V k) (v : V) :
    Charged.value <$> pairMeasured idx s v = pairStep idx s v := by
  unfold pairMeasured pairStep
  simp only [Store.trimAdjEager_eq]
  cases hi : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx true v with
  | none => simp
  | some a =>
    cases hj : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx false v with
    | none => simp
    | some b =>
      obtain ⟨i, a⟩ := a
      obtain ⟨j, b⟩ := b
      simp only [Store.insertAllEager_eq, ← bind_pure_comp, bind_assoc, pure_bind]

/-- Structural postcondition for any pair reply. Retain the store's
remaining incidence credit on successful results and bound new
handles and endpoint notifications without arithmetic assumptions. -/
def PairMeasuredBound (s : Store A V k) (out : Charged (Option (PairReply A V k))) : Prop :=
  match out.value with
  | none => out.cost ≤ s.credit + 68
  | some r => out.cost + r.store.credit ≤ s.credit + 68 ∧
      r.store.slots.size ≤ s.slots.size + 2 ∧ r.touched.length = 2

-- Sketch: Each cleaned incidence pays its dropped stack credit.
-- The splice emits at most two replacements on every reply path,
-- each adding two stack records and one allocated slot.
theorem pairMeasured_work (idx : V ↪ Fin k) (s : Store A V k) (v : V) :
    (pairMeasured idx s v).Ensures (PairMeasuredBound s) := by
  let t := s.trimAdjEager idx true v
  let u := t.1.trimAdjEager idx false v
  have ht := Store.credit_trimAdjEager idx s true v
  have hu := Store.credit_trimAdjEager idx t.1 false v
  have hslots : u.1.slots.size = s.slots.size := by
    change (t.1.trimAdjEager idx false v).1.slots.size = _
    rw [Store.slots_trimAdjEager]
    exact Store.slots_trimAdjEager idx s true v
  unfold pairMeasured
  change t.1.credit + t.2 = s.credit at ht
  change u.1.credit + u.2 = t.1.credit at hu
  dsimp only
  split
  · rename_i i a j b hi hj
    rw [Method.ensures_bind]
    refine (Record.splice_size a b).weaken ?_
    intro es he
    apply (Method.ensures_pure _ _).mpr
    simp only [PairMeasuredBound, Store.credit_insertAllEager, Store.credit_erase,
      Store.slots_insertAllEager, Store.slots_erase, List.length_cons, List.length_nil]
    change 64 + t.2 + u.2 + (u.1.credit + 2 * es.length) ≤ s.credit + 68 ∧
      u.1.slots.size + es.length ≤ s.slots.size + 2 ∧ True
    exact ⟨by omega, by omega, trivial⟩
  · exact (Method.ensures_pure _ _).mpr (by change 64 + t.2 + u.2 ≤ s.credit + 68; omega)

end BlockFlow.Impl.Shortcut
