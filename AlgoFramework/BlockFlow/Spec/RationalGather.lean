import BlockFlow.Spec.RationalLink

/-!
# Indexed and optional rational representations

Finite rational links compose through gathers, read-only index
functions, vector updates and optional results. Pure indices and
flags are shared by the real and rational representations.
-/

namespace BlockFlow.Spec

open Engine

variable {A B : Type} {n : ℕ}

/-- Pointwise representation of indexed functions. -/
def IndexedRep (rep : A → B → Prop) (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ i, rep (a i) (b i)

/-- Corresponding array entries have the same representation. -/
def VectorRep (rep : A → B → Prop) (a : Vector A n) (b : Vector B n) : Prop :=
  IndexedRep rep (Method.readVector a) (Method.readVector b)

/-- Optional results agree on presence and on represented values. -/
def OptionRep (rep : A → B → Prop) : Option A → Option B → Prop
  | none, none => True
  | some a, some b => rep a b
  | _, _ => False

-- Sketch: Corresponding writes preserve the pointwise relation.
theorem IndexedRep.update {rep : A → B → Prop} {a : Fin n → A} {b : Fin n → B}
    (h : IndexedRep rep a b) (i : Fin n) {x : A} {y : B} (hxy : rep x y) :
    IndexedRep rep (Function.update a i x) (Function.update b i y) := by
  intro j
  by_cases hj : j = i
  · subst j; simpa using hxy
  · simpa only [Function.update_of_ne hj] using h j

-- Sketch: Read through both vector writes and apply the function relation.
theorem VectorRep.set {rep : A → B → Prop} {a : Vector A n} {b : Vector B n}
    (h : VectorRep rep a b) (i : Fin n) {x : A} {y : B} (hxy : rep x y) :
    VectorRep rep (a.set i.val x) (b.set i.val y) := by
  unfold VectorRep
  rw [Method.readVector_set, Method.readVector_set]
  exact h.update i hxy

-- Sketch: Reading an array initialized by indexed functions gives
-- the original pointwise entries.
theorem IndexedRep.ofFn {rep : A → B → Prop} {a : Fin n → A} {b : Fin n → B}
    (h : IndexedRep rep a b) : VectorRep rep (Vector.ofFn a) (Vector.ofFn b) := by
  intro i
  simpa [Method.readVector] using h i

-- Sketch: Gather is a fold of indexed writes. A related seed and
-- related queries preserve representation throughout the fold.
theorem RatLink.gather [Inhabited A] [Inhabited B] {rep : A → B → Prop}
    {f : Fin n → Method (OpRet ℚ) A} {g : Fin n → Method (OpRet ℝ) B}
    (hd : rep default default) (h : ∀ i, RatLink rep (f i) (g i)) :
    RatLink (IndexedRep rep) (Method.gather f) (Method.gather g) := by
  rw [Method.gather_eq, Method.gather_eq]
  apply RatLink.foldlM_same _ (fun _ => hd)
  intro a b i hab
  exact (h i).bind fun x y hxy => RatLink.pure (hab.update i hxy)

-- Sketch: Exact rational and real defaults are zero.
theorem scalarRep_default : ScalarRep (default : ℚ) (default : ℝ) := by
  change ((0 : ℚ) : ℝ) = 0
  simp

end BlockFlow.Spec
