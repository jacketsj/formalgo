import Engine.FixedGridStorage
import Engine.IterationPlan

/-!
# Sparse finite writes with exact stopping norm

The evolving state maintains the sum of absolute signed numerators.
Every point replacement removes the old contribution and adds the new
one. A block's emitted column writes are applied in order to the same
state, including repeated keys. Out-of-range writes are ignored and
leave the norm unchanged. No full-vector norm reduction occurs.
-/

namespace Engine.FixedGrid.Storage

/-- The magnitude of the represented integer, even for noncanonical parts. -/
def absNumerator (x : Parts) : Nat := magnitude (normalize x)

theorem absNumerator_value (n : Nat) (x : Parts) :
    (absNumerator x : ℝ)/(n : ℝ) = |value n x| := by
  rw [absNumerator,magnitude_eq_abs _ (normalize_canonical _),raw_normalize]
  unfold value
  rw [abs_div,abs_of_nonneg (show (0 : ℝ)≤n from Nat.cast_nonneg _)]

/-- Exact stopping-norm numerator, a specification of the maintained scalar. -/
def normSum (t : Dynamic) : Nat :=
  (t.1.map absNumerator).sum + (t.2.1.map (fun z => absNumerator z.1)).sum

def NormValid (t : Dynamic) : Prop := t.2.2 = normSum t

def setPrimal (t : Dynamic) (c : Nat) (x : Parts) : Dynamic :=
  if c < t.1.length then
    (t.1.set c x,t.2.1,t.2.2-absNumerator (read t.1 c)+absNumerator x)
  else t

def setColumnState (t : Dynamic) (j : Nat) (z : ColumnState) : Dynamic :=
  if j < t.2.1.length then
    (t.1,t.2.1.set j z,t.2.2-absNumerator (read t.2.1 j).1+absNumerator z.1)
  else t

def setColumn (t : Dynamic) (u : Updates.ColumnUpdate) : Dynamic :=
  setColumnState t u.1 (u.2.1,u.2.2.1)

def writeColumns (x : List Updates.ColumnUpdate × Dynamic) : Dynamic :=
  x.1.foldl setColumn x.2

/-- Selected primal coordinate, local transition output, and old state. -/
abbrev ScatterInput := Nat × BlockTransition.Output × Dynamic

def scatterBlock (x : ScatterInput) : Dynamic :=
  writeColumns (x.2.1.2.1,setPrimal x.2.2 x.1 x.2.1.1)

private theorem sum_replace {A : Type} [Inhabited A] (f : A → Nat) (xs : List A)
    (i : Nat) (v : A) (hi : i < xs.length) :
    ((xs.set i v).map f).sum + f (read xs i) = (xs.map f).sum + f v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a tail ih =>
    cases i with
    | zero => simp [Coordinates.read]; omega
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons,Coordinates.read,
        List.getElem?_cons_succ] at h ⊢
      omega

private theorem contribution_le_sum {A : Type} [Inhabited A] (f : A → Nat)
    (xs : List A) (i : Nat) (hi : i < xs.length) : f (read xs i) ≤ (xs.map f).sum := by
  have hm : f (read xs i) ∈ xs.map f := by
    refine List.mem_map.mpr ⟨read xs i,?_,rfl⟩
    simp [Coordinates.read,List.getElem?_eq_getElem hi]
  exact List.le_sum_of_mem hm

theorem setPrimal_norm (t : Dynamic) (ht : NormValid t) (c : Nat) (x : Parts) :
    NormValid (setPrimal t c x) := by
  unfold setPrimal
  split
  · rename_i h
    have hs := sum_replace absNumerator t.1 c x h
    have hl := contribution_le_sum absNumerator t.1 c h
    unfold NormValid normSum at ht ⊢
    dsimp only
    omega
  · exact ht

theorem setColumnState_norm (t : Dynamic) (ht : NormValid t) (j : Nat)
    (z : ColumnState) : NormValid (setColumnState t j z) := by
  unfold setColumnState
  split
  · rename_i h
    have hs := sum_replace (fun z : ColumnState => absNumerator z.1) t.2.1 j z h
    have hl := contribution_le_sum (fun z : ColumnState => absNumerator z.1) t.2.1 j h
    unfold NormValid normSum at ht ⊢
    dsimp only at hs hl ⊢
    omega
  · exact ht

theorem writeColumns_norm (us : List Updates.ColumnUpdate) (t : Dynamic) (ht : NormValid t) :
    NormValid (writeColumns (us,t)) := by
  induction us generalizing t with
  | nil => exact ht
  | cons u rest ih =>
    exact ih _ (setColumnState_norm t ht u.1 (u.2.1,u.2.2.1))

theorem scatterBlock_norm (x : ScatterInput) (hx : NormValid x.2.2) :
    NormValid (scatterBlock x) :=
  writeColumns_norm _ _ (setPrimal_norm _ hx _ _)

@[simp] theorem setPrimal_primal (t : Dynamic) (c : Nat) (x : Parts) :
    (setPrimal t c x).1 = t.1.set c x := by
  unfold setPrimal
  split
  · rfl
  · rw [List.set_eq_of_length_le (by omega)]

@[simp] theorem setPrimal_columns (t : Dynamic) (c : Nat) (x : Parts) :
    (setPrimal t c x).2.1 = t.2.1 := by
  unfold setPrimal
  split <;> rfl

@[simp] theorem setColumnState_primal (t : Dynamic) (j : Nat) (z : ColumnState) :
    (setColumnState t j z).1 = t.1 := by
  unfold setColumnState
  split <;> rfl

@[simp] theorem setColumnState_columns (t : Dynamic) (j : Nat) (z : ColumnState) :
    (setColumnState t j z).2.1 = t.2.1.set j z := by
  unfold setColumnState
  split
  · rfl
  · rw [List.set_eq_of_length_le (by omega)]

/-- Sparse scatter is just an ordered sequence of indexed column writes. -/
theorem writeColumns_columns (us : List Updates.ColumnUpdate) (t : Dynamic) :
    (writeColumns (us,t)).2.1 = us.foldl (fun l u => l.set u.1 (u.2.1,u.2.2.1)) t.2.1 := by
  induction us generalizing t with
  | nil => rfl
  | cons u rest ih =>
    change (writeColumns (rest,setColumn t u)).2.1 = _
    rw [ih]
    simp [setColumn]

@[simp] theorem writeColumns_primal (us : List Updates.ColumnUpdate) (t : Dynamic) :
    (writeColumns (us,t)).1 = t.1 := by
  induction us generalizing t with
  | nil => rfl
  | cons u rest ih =>
    change (writeColumns (rest,setColumn t u)).1 = _
    rw [ih]
    simp [setColumn]

theorem writeColumns_length (us : List Updates.ColumnUpdate) (t : Dynamic) :
    (writeColumns (us,t)).2.1.length = t.2.1.length := by
  induction us generalizing t with
  | nil => rfl
  | cons u rest ih =>
    change (writeColumns (rest,setColumn t u)).2.1.length = _
    rw [ih]
    simp [setColumn]

/-- Apply the sparse output using constant work per row. -/
def writeColumnsPlan : Algorithm writeColumns := Algorithm.foldFrom setColumn

def scatterPlan : Algorithm scatterBlock :=
  writeColumnsPlan.prepare (fun x : ScatterInput =>
    (x.2.1.2.1,setPrimal x.2.2 x.1 x.2.1.1))

def scatterWork (x : ScatterInput) : Nat := x.2.1.2.1.length+3

theorem scatterPlan_cost (x : ScatterInput) : scatterPlan.cost x = scatterWork x := by
  change 1+(x.2.1.2.1.length+1)+1 = _
  unfold scatterWork
  omega

theorem scatterSolves : scatterPlan.kernel.Solves (fun x y => y=scatterBlock x) scatterWork :=
  scatterPlan.correct.bound (fun x => (scatterPlan_cost x).le)

end Engine.FixedGrid.Storage
