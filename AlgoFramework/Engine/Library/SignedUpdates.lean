import Engine.Library.Sparse

/-! Flat signed edits on a table. The table interface allows positive and
negative increments without a sign constraint on intermediate values.
No assumption on distinct keys or ordering is needed for the stream. -/
namespace Engine.Sparse.Updates

abbrev Registers := List (Nat × Nat)
abbrev Change := Nat × Nat × Nat


def change (s : Registers) (d : Change) : Registers :=
  let old := (s[d.1]?).getD (0,0)
  s.set d.1 (old.1 + d.2.1, old.2 + d.2.2)

def applyChanges (x : Registers × List Change) : Registers :=
  x.2.foldl change x.1

def work (x : Registers × List Change) :=
  x.1.length + x.2.length + 1

variable {n : Nat}

def signed (v : Nat × Nat) : Int := (v.1 : Int) - v.2

def encode (v : Int) : Nat × Nat := (v.toNat, (-v).toNat)

@[simp] theorem signed_encode (v : Int) : signed (encode v) = v := by
  unfold signed encode
  dsimp
  omega

def read (n : Nat) (s : Registers) (i : Fin n) :=
  signed (Coordinates.vector n s i)

def add (v : Fin n → Int) (d : Change) (i : Fin n) :=
  if i.val = d.1 then v i + signed d.2 else v i

@[simp] theorem change_length (s : Registers) (d : Change) :
    (change s d).length = s.length := List.length_set ..

theorem read_change {s : Registers} (h : s.length = n) (d : Change) :
    read n (change s d) = add (read n s) d := by
  funext i
  by_cases hi : i.val = d.1
  · have eq : change s d = s.set i.val
        ((Coordinates.vector n s i).1 + d.2.1, (Coordinates.vector n s i).2 + d.2.2) := by
      rw [change, ← hi]
      rfl
    rw [add, if_pos hi, eq]
    simp only [read, Coordinates.vector_set h, ↓reduceIte, signed]
    omega
  · have hne : d.1 ≠ i.val := Ne.symm hi
    simp [add, hi, read, Coordinates.vector, Coordinates.read, change, List.getElem?_set_ne hne]

def spec (x : Registers × List Change) (out : Registers) : Prop :=
  out.length = x.1.length ∧ ∀ n, x.1.length = n →
    read n out = x.2.foldl add (read n x.1)

theorem correct (x : Registers × List Change) : spec x (applyChanges x) := by
  rcases x with ⟨s, ds⟩
  induction ds generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨len, view⟩ := ih (change s d)
    refine ⟨len.trans (change_length ..), fun n h => ?_⟩
    change read n (applyChanges (change s d, ds)) = ds.foldl add (add (read n s) d)
    rw [view n ((change_length ..).trans h), read_change h]

def row (js : List (Fin n)) (inc : Fin n → Int) : List Change :=
  js.map fun j => (j.val, encode (inc j))

theorem row_eq (js : List (Fin n)) (inc v : Fin n → Int) :
    (row js inc).foldl add v = scatter js inc v := by
  induction js generalizing v with
  | nil => rfl
  | cons j js ih =>
    have e : add v (j.val, encode (inc j)) = Function.update v j (v j + inc j) := by
      funext i
      by_cases h : i = j
      · subst i
        simp [add]
      · simp [add, show i.val ≠ j.val from fun a => h (Fin.ext a), Function.update_of_ne h]
    change (row js inc).foldl add (add v (j.val, encode (inc j))) =
      scatter js inc (Function.update v j (v j + inc j))
    rw [e, ih]

variable {I A : Type} [DecidableEq I] (f : Family I (Fin n) A Int)

/-- An arbitrary source of changes may produce these rows incrementally.
Its own cost is separate from that of accumulating the signed changes. -/
def events (x : I → A) : List (I × A) → List Change
  | [] => []
  | e :: es => row (f.neighbors e.1) (f.delta e.1 (x e.1) e.2) ++
      events (Family.replace x e) es

theorem events_length (x : I → A) (es : List (I × A)) :
    (events f x es).length = (es.map fun e => (f.neighbors e.1).length).sum := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => simp [events, row, ih]

theorem events_eq (s : Family.State I (Fin n) A Int) (es : List (I × A)) :
    (events f s.vector es).foldl add s.totals = (f.batch s es).totals := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [events, List.foldl_append, row_eq]
    exact ih (f.step s e)

theorem maintains [Fintype I] (x : I → A) (es : List (I × A))
    {s : Registers} (len : s.length = n) (init : read n s = f.observe x) :
    read n (applyChanges (s, events f x es)) = f.observe (es.foldl Family.replace x) := by
  rw [(correct (s, events f x es)).2 n len]
  change (events f x es).foldl add (read n s) = _
  rw [init, ← f.batch_init_correct x es]
  exact events_eq f (f.init x) es

theorem work_events (x : I → A) (es : List (I × A)) (s : Registers) :
    work (s, events f x es) =
      s.length + (es.map fun e => (f.neighbors e.1).length).sum + 1 := by
  simp only [work, events_length]

end Engine.Sparse.Updates
