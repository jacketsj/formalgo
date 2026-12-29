import BlockFlow.Impl.Shortcut.Peek
import BlockFlow.Gen.Shortcut.Store.Pair

/-!
# Opaque indexed pairing step

Clean the two addressed adjacency stacks, select their live head
records, and perform the opaque scalar splice. Deleting the old
handles and allocating at most two replacements uses indexed array
and vector operations. This step exactly simulates the verified
ArcStore pairing under exact arithmetic replies.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Result of a successful pairing of the two live incidences. -/
structure PairReply (A V : Type) (k : ℕ) where
  store : Store A V k
  skipped : ℕ
  touched : List V

/-- Interpret a successful exact reply as an indexed reference pairing. -/
def PairReply.interpret (idx : V ↪ Fin k) (r : PairReply ℝ V k) : ArcStore.PairResult V :=
  ⟨r.store.interpret idx, r.skipped, r.touched⟩

/-- One actual pairing. Stack cleanup and heap-independent storage
operations are structural. Only the splice uses scalar requests. -/
def pairStep (idx : V ↪ Fin k) (s : Store A V k) (v : V) :
    Method (OpRet A) (Option (PairReply A V k)) := do
  let t := s.trimAdj idx true v
  let u := t.1.trimAdj idx false v
  match u.1.headRecord idx true v, u.1.headRecord idx false v with
  | some (i, a), some (j, b) =>
    let es ← Record.splice a b
    pure (some ⟨Store.insertAll idx es ((u.1.erase idx i a).erase idx j b),
      t.2 + u.2, [a.tail, b.head]⟩)
  | _, _ => pure none

-- Sketch: Failed lookup performs no scalar requests. Successful lookup
-- invokes exactly one splice, whose maximum scalar price is three.
theorem pairStep_within (idx : V ↪ Fin k) (s : Store A V k) (v : V) (hCost : ℕ) :
    (pairStep idx s v).Within (opFee hCost) 3 := by
  simp only [pairStep]
  split
  · exact (Record.splice_within _ _ hCost).bind (m := 0) (fun _ => Method.within_pure _ _)
  · exact Method.within_pure _ _

-- Sketch: The two cleanups and head lookups commute with interpretation.
-- Exact splicing gives the reference replacement list, then both erasures
-- and the insertion batch commute with the reference store updates.
theorem pairStep_eval (idx : V ↪ Fin k) (s : Store ℝ V k) (v : V) :
    (evalExact (pairStep idx s v)).map (PairReply.interpret idx) =
      ArcStore.pairStep (s.interpret idx) v := by
  let t := s.trimAdj idx true v
  let u := t.1.trimAdj idx false v
  have ht := Store.trimAdj_interpret idx s true v
  have hu := Store.trimAdj_interpret idx t.1 false v
  have hut : u.1.interpret idx = ((s.interpret idx).trimAdj true v).trimAdj false v := by
    rw [show u.1.interpret idx = (t.1.interpret idx).trimAdj false v from hu.1, ht.1]
  have hsu : u.2 = ((s.interpret idx).trimAdj true v).skipped false v := by
    rw [show u.2 = (t.1.interpret idx).skipped false v from hu.2, ht.1]
  simp only [pairStep, ArcStore.pairStep]
  rw [← hut, ← ht.2, ← hsu, ← Store.headRecord_interpret, ← Store.headRecord_interpret]
  cases hI : u.1.headRecord idx true v with
  | none => rfl
  | some pa =>
    obtain ⟨i, a⟩ := pa
    cases hO : u.1.headRecord idx false v with
    | none => rfl
    | some pb =>
      obtain ⟨j, b⟩ := pb
      simp only [Option.map_some, evalExact_bind, evalExact_pure]
      change some (ArcStore.PairResult.mk ((Store.insertAll idx (evalExact (Record.splice a b))
        ((u.1.erase idx i a).erase idx j b)).interpret idx) (t.2 + u.2) [a.tail, b.head]) =
        some (ArcStore.PairResult.mk ((u.1.interpret idx).spliceAt i j a.arc b.arc) (t.2 + u.2) [a.tail, b.head])
      rw [Store.interpret_insertAll, Store.interpret_erase, Store.interpret_erase, Record.splice_eval,
        ArcStore.spliceAt]

end BlockFlow.Impl.Shortcut
