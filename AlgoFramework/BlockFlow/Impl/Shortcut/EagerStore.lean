import BlockFlow.Impl.Shortcut.Peek

/-!
# Eagerly materialized adjacency directions

The original store exposes its two adjacency vectors through a Bool
lookup. Building an update directly under that lookup closure can
retain previous stores and postpone their vector updates until later
reads. These representation-equivalent variants compute the two
vectors before making the constant-size lookup closure. The actual
batch insertion uses the eager update at every fold step.
-/

namespace BlockFlow.Impl.Shortcut.Store

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Lookup of two already materialized direction vectors. -/
def directionTable (incoming outgoing : Vector (List ℕ) k) : Bool → Vector (List ℕ) k :=
  fun dir => if dir then incoming else outgoing

/-- Allocate the empty direction vectors eagerly. -/
def emptyEager : Store A V k :=
  let incoming := Vector.replicate k []
  let outgoing := Vector.replicate k []
  ⟨#[], directionTable incoming outgoing, Vector.replicate k 0⟩

-- Sketch: Both directions of the eager table are the initialized
-- empty vector, and the remaining store components coincide.
omit [DecidableEq V] in
theorem emptyEager_eq :
    (emptyEager (A := A) (V := V) (k := k)) = Store.empty := by
  unfold emptyEager Store.empty
  simp only [Store.mk.injEq]
  refine ⟨trivial, ?_, trivial⟩
  funext dir
  cases dir <;> rfl

/-- Append the actual record and eagerly update both endpoint
stacks. The new lookup closes only over the new two vectors. -/
def insertEager (idx : V ↪ Fin k) (s : Store A V k) (a : Record A V) : Store A V k :=
  let incoming := s.adj true
  let outgoing := s.adj false
  let handle := s.slots.size
  let newIn := writeCell idx incoming a.head (handle :: readCell idx incoming a.head)
  let newOut := writeCell idx outgoing a.tail (handle :: readCell idx outgoing a.tail)
  ⟨s.slots.push (some a), directionTable newIn newOut, changeDegree idx a s.degrees (· + 1)⟩

-- Sketch: Evaluating either direction reads exactly the same
-- single indexed insertion as the original update.
omit [DecidableEq V] in
theorem insertEager_eq (idx : V ↪ Fin k) (s : Store A V k) (a : Record A V) :
    s.insertEager idx a = s.insert idx a := by
  unfold insertEager insert
  simp only [Store.mk.injEq]
  refine ⟨trivial, ?_, trivial⟩
  funext dir
  cases dir <;> rfl

/-- The batch fold actually executes the eager insertion variant. -/
def insertAllEager (idx : V ↪ Fin k) (es : List (Record A V)) (s : Store A V k) : Store A V k :=
  es.foldr (fun a st => st.insertEager idx a) s

-- Sketch: Replace each eager fold step by its equal store update.
omit [DecidableEq V] in
theorem insertAllEager_eq (idx : V ↪ Fin k) (es : List (Record A V)) (s : Store A V k) :
    insertAllEager idx es s = insertAll idx es s := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    change (insertAllEager idx es s).insertEager idx a = (insertAll idx es s).insert idx a
    rw [insertEager_eq, ih]

/-- Clean one adjacency stack and eagerly retain both directions.
The unchanged direction is shared, with no predecessor closure. -/
def trimAdjEager (idx : V ↪ Fin k) (s : Store A V k) (dir : Bool) (v : V) : Store A V k × ℕ :=
  let incoming := s.adj true
  let outgoing := s.adj false
  if dir then
    let r := trimDead s (readCell idx incoming v)
    let newIn := writeCell idx incoming v r.1
    ({s with adj := directionTable newIn outgoing}, r.2)
  else
    let r := trimDead s (readCell idx outgoing v)
    let newOut := writeCell idx outgoing v r.1
    ({s with adj := directionTable incoming newOut}, r.2)

-- Sketch: The selected stack is cleaned in the same way. The
-- other eager direction is the unchanged original vector.
omit [DecidableEq V] in
theorem trimAdjEager_eq (idx : V ↪ Fin k) (s : Store A V k) (dir : Bool) (v : V) :
    s.trimAdjEager idx dir v = s.trimAdj idx dir v := by
  cases dir <;> unfold trimAdjEager trimAdj
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true]
    simp only [Prod.mk.injEq, Store.mk.injEq]
    refine ⟨⟨trivial, ?_, trivial⟩, trivial⟩
    funext d
    cases d <;> simp [directionTable, Function.update]

end BlockFlow.Impl.Shortcut.Store
