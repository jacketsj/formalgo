import BlockFlow.Impl.Shortcut.Store
import BlockFlow.Gen.Shortcut.Store.Peek

/-!
# Lazy live-head lookup on the opaque record array

Inspect only the dead prefix of an incidence stack. Return its live
suffix and number of skipped handles, then update the corresponding
indexed stack cell. The cleanup scans do not perform scalar operations.
The reference cleanup and lookup commute with exact record interpretation.
-/

namespace BlockFlow.Impl.Shortcut.Store

open BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Drop dead handles until the first live slot, or the empty stack. -/
def trimDead (s : Store A V k) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | i :: rest =>
    match s.get i with
    | none =>
      let r := trimDead s rest
      (r.1, r.2 + 1)
    | some _ => (i :: rest, 0)

/-- Clean the addressed stack once and retain the skipped count. -/
def trimAdj (idx : V ↪ Fin k) (s : Store A V k) (dir : Bool) (v : V) : Store A V k × ℕ :=
  let r := trimDead s (readCell idx (s.adj dir) v)
  ({s with adj := Function.update s.adj dir (writeCell idx (s.adj dir) v r.1)}, r.2)

/-- Lookup the slot at the front of a cleaned stack. -/
def headRecord (idx : V ↪ Fin k) (s : Store A V k) (dir : Bool) (v : V) :
    Option (ℕ × Record A V) :=
  (readCell idx (s.adj dir) v).head?.bind (fun i => (s.get i).map fun a => (i, a))

-- Sketch: Both cleanup loops inspect the same slot and drop precisely the
-- same dead occurrences. The exact interpretation preserves absence.
omit [DecidableEq V] in
theorem trimDead_interpret (idx : V ↪ Fin k) (s : Store ℝ V k) (xs : List ℕ) :
    trimDead s xs = Gen.Shortcut.trimDead (s.interpret idx).slots xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases he : s.get i
    · simp [trimDead, Gen.Shortcut.trimDead, interpret, he, ih]
    · simp [trimDead, Gen.Shortcut.trimDead, interpret, he]

-- Sketch: Replacing a stack vector cell realizes the reference replacement.
-- The two cleanup counts are equal by the dead-prefix interpretation theorem.
theorem trimAdj_interpret (idx : V ↪ Fin k) (s : Store ℝ V k) (dir : Bool) (v : V) :
    ((trimAdj idx s dir v).1).interpret idx = (s.interpret idx).trimAdj dir v ∧
      (trimAdj idx s dir v).2 = (s.interpret idx).skipped dir v := by
  have he := trimDead_interpret idx s (readCell idx (s.adj dir) v)
  refine ⟨?_, ?_⟩
  · simp only [trimAdj, ArcStore.trimAdj, ArcStore.replaceAdj, he, interpret, ArcStore.mk.injEq]
    refine ⟨rfl, ?_, trivial⟩
    funext dir'
    by_cases hh : dir' = dir
    · subst dir'
      rw [Function.update_self, Function.update_self, readCell_write]
    · simp [Function.update_of_ne hh]
  · exact congrArg Prod.snd he

-- Sketch: Both lookups read the same stack head. Map the live opaque
-- record if one is present, retaining its handle.
omit [DecidableEq V] in
theorem headRecord_interpret (idx : V ↪ Fin k) (s : Store ℝ V k) (dir : Bool) (v : V) :
    (s.headRecord idx dir v).map (fun r => (r.1, r.2.arc)) =
      (s.interpret idx).headRecord dir v := by
  change ((readCell idx (s.adj dir) v).head?.bind
    (fun i => (s.get i).map fun a => (i, a))).map (fun r => (r.1, r.2.arc)) =
      (readCell idx (s.adj dir) v).head?.bind
        (fun i => ((s.get i).map Record.arc).map fun a => (i, a))
  cases he : readCell idx (s.adj dir) v with
  | nil => rfl
  | cons i xs => cases hs : s.get i <;> simp [hs]

end BlockFlow.Impl.Shortcut.Store
