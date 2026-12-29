import Engine.Charged
import Engine.Library.SortRows
import Engine.Library.BucketTranspose
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Charged fused sparse row scatter

Visit only the supplied row indices and their actual list cells.
The right-fold order matches the stable bucket representation.
Fusing record tagging and insertion avoids materializing a second
list of all tagged records. Both transposition and stable integer
counting sort use the same represented traversal.
-/

namespace Engine.Buckets
open Engine

variable {A S : Type} {n m : ℕ}

/-- Right fold with a charged local step. -/
def foldrPlan (step : A → S → Charged S) : List A → S → Charged S
  | [], s => Charged.free s
  | x :: xs, s => (foldrPlan step xs s).thenDo (step x)

/-- The charged right fold has the standard projected value. -/
-- Sketch: Induct over the input list.
theorem foldrPlan_value (step : A → S → Charged S) (xs : List A) (s : S) :
    (foldrPlan step xs s).value = xs.foldr (fun x z => (step x z).value) s := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [foldrPlan, Charged.thenDo_value, ih, List.foldr_cons]

/-- A uniform step fee bounds the cost of the actual charged fold. -/
-- Sketch: Charge the current list entry after evaluating its tail.
theorem foldrPlan_cost (step : A → S → Charged S) (xs : List A) (s : S)
    (fee : ℕ) (h : ∀ x z, (step x z).cost ≤ fee) :
    (foldrPlan step xs s).cost ≤ fee * xs.length := by
  induction xs with
  | nil => simp [foldrPlan]
  | cons x xs ih =>
    have hx := h x (foldrPlan step xs s).value
    simp only [foldrPlan, Charged.thenDo_cost, List.length_cons, Nat.mul_succ]
    omega

/-- Traverse row indices with one actual lookup and a charged fold
over each row's supplied list. -/
def scatterRowsPlan (r : Fin n → List A) (step : Fin n → A → S → Charged S) (s : S) :
    Charged S :=
  (Charged.pay n s).thenDo (foldrPlan (fun i z =>
    (Charged.pay 2 (r i)).thenDo fun xs => foldrPlan (step i) xs z) (List.finRange n))

/-- The fused row fold evaluates precisely the row-wise stable order. -/
-- Sketch: Substitute both fold values; the allocation and index
-- enumeration leave the accumulator unchanged.
theorem scatterRowsPlan_value (r : Fin n → List A) (step : Fin n → A → S → Charged S)
    (s : S) :
    (scatterRowsPlan r step s).value =
      (List.finRange n).foldr (fun i z => (r i).foldr (fun x y => (step i x y).value) z) s := by
  simp only [scatterRowsPlan, Charged.thenDo_value, Charged.pay_value, foldrPlan_value]

/-- The row traversal has cost proportional to the row count and
the total visited list cells. -/
-- Sketch: Apply the per-row fold bound and sum over row indices.
theorem scatterRowsPlan_cost (r : Fin n → List A) (step : Fin n → A → S → Charged S)
    (s : S) (fee : ℕ) (h : ∀ i x z, (step i x z).cost ≤ fee) :
    (scatterRowsPlan r step s).cost ≤ 3 * n + fee * ∑ i, (r i).length := by
  let g := fun (i : Fin n) (z : S) => (Charged.pay 2 (r i)).thenDo fun xs =>
    foldrPlan (step i) xs z
  have hi : ∀ i z, (g i z).cost ≤ 2 + fee * (r i).length := by
    intro i z
    have hh := foldrPlan_cost (step i) (r i) z fee (h i)
    simp only [g, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value]
    omega
  have hb : ∀ is : List (Fin n), (foldrPlan g is s).cost ≤
      (is.map fun i => 2 + fee * (r i).length).sum := by
    intro is
    induction is with
    | nil => simp [foldrPlan]
    | cons i is ih =>
      have hh := hi i (foldrPlan g is s).value
      simp only [foldrPlan, Charged.thenDo_cost, List.map_cons, List.sum_cons]
      omega
  have hh := hb (List.finRange n)
  rw [sum_finRange] at hh
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  change n + (foldrPlan g (List.finRange n) s).cost ≤ _
  change (foldrPlan g (List.finRange n) s).cost ≤ n * 2 + ∑ i, fee * (r i).length at hh
  rw [← Finset.mul_sum] at hh
  omega

/-- Fusing row tagging with insertion gives the same flattened fold. -/
-- Sketch: Induct over row indices and fold each tagged row in place.
theorem foldRows_tagged {C : Type} (r : Fin n → List A)
    (tag : Fin n → A → C) (step : C → S → S) (is : List (Fin n)) (s : S) :
    is.foldr (fun i z => (r i).foldr (fun x y => step (tag i x) y) z) s =
      (is.flatMap fun i => (r i).map (tag i)).foldr step s := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldr_cons, List.flatMap_cons, List.foldr_append, List.foldr_map, ih,
      Function.comp_apply]

/-- Sparse transpose with duplicate coalescing at the bucket head. -/
def transposePlan (r : Fin n → List (Fin m)) : Charged (Vector (List (Fin n)) m) :=
  (Charged.pay m (Vector.replicate m [])).thenDo fun s =>
    scatterRowsPlan r (fun i j z => Charged.pay 6 (fresh (j,i) z)) s

/-- The charged transpose is the existing stable sparse transposition. -/
-- Sketch: Substitute the fused row fold and identify the tagged records.
theorem transposePlan_value (r : Fin n → List (Fin m)) :
    (transposePlan r).value = transpose r := by
  simp only [transposePlan, Charged.thenDo_value, Charged.pay_value,
    scatterRowsPlan_value, foldRows_tagged, transpose, collect, entries]

/-- Each transposition scans the actual lists and one destination table. -/
-- Sketch: Add the bucket allocation to the row traversal cost.
theorem transposePlan_cost (r : Fin n → List (Fin m)) :
    (transposePlan r).cost ≤ m + 3 * n + 6 * ∑ i, (r i).length := by
  have h := scatterRowsPlan_cost r (fun i j z => Charged.pay 6 (fresh (j,i) z))
    (Vector.replicate m []) 6 (fun _ _ _ => le_rfl)
  simp only [transposePlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value]
  omega

variable {α : Type}

/-- First stable counting-sort scatter, attaching the original row
index to each element in its key bucket. -/
def byKeyPlan (key : α → Fin m) (r : Fin n → List α) :
    Charged (Vector (List (Fin n × α)) m) :=
  (Charged.pay m (Vector.replicate m [])).thenDo fun s =>
    scatterRowsPlan r (fun i x z => Charged.pay 6 (put (key x, i, x) z)) s

/-- First charged scatter has the original tagged bucket values. -/
-- Sketch: Fuse precisely the original tagged-record fold.
theorem byKeyPlan_value (key : α → Fin m) (r : Fin n → List α) :
    (byKeyPlan key r).value = byKey key r := by
  simp only [byKeyPlan, Charged.thenDo_value, Charged.pay_value,
    scatterRowsPlan_value, foldRows_tagged, byKey, tagged, build]

/-- The first scatter has linear work in input rows and entries. -/
-- Sketch: Apply the general row-scatter allowance.
theorem byKeyPlan_cost (key : α → Fin m) (r : Fin n → List α) :
    (byKeyPlan key r).cost ≤ m + 3 * n + 6 * ∑ i, (r i).length := by
  have h := scatterRowsPlan_cost r (fun i x z => Charged.pay 6 (put (key x, i, x) z))
    (Vector.replicate m []) 6 (fun _ _ _ => le_rfl)
  simp only [byKeyPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value]
  omega

/-- Visit key buckets in order and scatter each tagged payload
back to its original row. -/
def restorePlan (t : Vector (List (Fin n × α)) m) : Charged (Vector (List α) n) :=
  (Charged.pay n (Vector.replicate n [])).thenDo fun s =>
    scatterRowsPlan (row t) (fun _ x z => Charged.pay 6 (put x z)) s

/-- The charged restoring scatter is the existing flattened bucket build. -/
-- Sketch: The second tag is the already stored pair.
theorem restorePlan_value (t : Vector (List (Fin n × α)) m) :
    (restorePlan t).value = build ((List.finRange m).flatMap (row t)) := by
  simp only [restorePlan, Charged.thenDo_value, Charged.pay_value, scatterRowsPlan_value,
    foldRows_tagged, build]
  simp

/-- Restoring the rows visits exactly the actual tagged records. -/
-- Sketch: Apply the general traversal bound to the bucket heads.
theorem restorePlan_cost (t : Vector (List (Fin n × α)) m) :
    (restorePlan t).cost ≤ n + 3 * m + 6 * size t := by
  have h := scatterRowsPlan_cost (row t) (fun _ x z => Charged.pay 6 (put x z))
    (Vector.replicate n []) 6 (fun _ _ _ => le_rfl)
  simp only [restorePlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value, size]
  omega

/-- Both charged stable scatters implement the original integer row sort. -/
def sortRowsPlan (key : α → Fin m) (r : Fin n → List α) :
    Charged (Vector (List α) n) :=
  (byKeyPlan key r).thenDo restorePlan

/-- The complete charged sorting value is the original stable sort. -/
-- Sketch: Substitute the two sparse scatter values.
theorem sortRowsPlan_value (key : α → Fin m) (r : Fin n → List α) :
    (sortRowsPlan key r).value = sortRows key r := by
  simp only [sortRowsPlan, Charged.thenDo_value, byKeyPlan_value, restorePlan_value, sortRows]

/-- The two actual stable scatters cost linearly in the source rows,
the finite key range and the full sparse payload. -/
-- Sketch: The first scatter preserves exactly the number of records.
theorem sortRowsPlan_cost (key : α → Fin m) (r : Fin n → List α) :
    (sortRowsPlan key r).cost ≤ 4 * (n + m) + 12 * ∑ i, (r i).length := by
  have h₁ := byKeyPlan_cost key r
  have h₂ := restorePlan_cost (byKeyPlan key r).value
  rw [byKeyPlan_value, size_byKey] at h₂
  simp only [sortRowsPlan, Charged.thenDo_cost]
  rw [byKeyPlan_value]
  omega

end Engine.Buckets
