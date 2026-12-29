import Engine.Library.FlatRuns.Counts
import Engine.FixedGrid

/-! Exact signed sparse scatter over canonical numerator pairs.
Every input record adds one signed value to its destination
cell. The initialized table retains canonical words throughout,
even when the supplied records themselves are not normalized. -/

namespace Engine.Library.FlatRuns.SignedSums
open Engine Engine.FixedGrid MachineKit.Control

abbrev Input := ℕ × List (ℕ × Parts)

def step (xs : List Parts) (r : ℕ × Parts) : List Parts :=
  xs.set r.1 (FixedGrid.add (Coordinates.read xs r.1) r.2)

def output (x : Input) : List Parts :=
  x.2.foldl step (List.replicate x.1 (0,0))

def plan : Algorithm output :=
  ((Algorithm.appendRowsDefault Parts Prod.fst).map
    (fun z => (z.1.2,z.2))).thenDo (Algorithm.foldFrom step)

-- Sketch: One initialized destination array and complete local scatter.
theorem plan_cost (x : Input) : plan.cost x=x.1+x.2.length+4 := by
  change (x.1+1+1)+(x.2.length+1+1)=_
  omega

/-- A canonical signed word is uniquely determined by its
exact signed numerator. -/
-- Sketch: Decode the two canonical pairs in the existing signed
-- integer domain and recover them from equal decoded values.
theorem canonical_eq_raw {p q : Parts} (hp : canonical p) (hq : canonical q)
    (h : raw p=raw q) : p=q := by
  rw [raw_eq_signed,raw_eq_signed] at h
  have he : MachineKit.Signed.domain.decode p=MachineKit.Signed.domain.decode q := by exact_mod_cast h
  calc
    p=FixedGrid.normalize p := (canonical_normalize p hp).symm
    _=FixedGrid.normalize q := by rw [normalize_eq_signed,normalize_eq_signed,he]
    _=q := canonical_normalize q hq

/-- Every actual destination receives exactly the sum of its
supplied signed numerators. -/
-- Sketch: Induct over the sparse scatter. Valid selected cells
-- use raw_add; invalid targets leave the entire list unchanged.
theorem read_raw (x : Input) (i : Fin x.1) :
    raw (Coordinates.read (output x) i.val) =
      (x.2.map (fun r => if r.1=i.val then raw r.2 else 0)).sum := by
  have aux (rs : List (ℕ × Parts)) (xs : List Parts) (hl : xs.length=x.1) :
      raw (Coordinates.vector x.1 (rs.foldl step xs) i) =
        raw (Coordinates.vector x.1 xs i)+
          (rs.map (fun r => if r.1=i.val then raw r.2 else 0)).sum := by
    induction rs generalizing xs with
    | nil => simp
    | cons r rs ih =>
      rw [List.foldl_cons,ih _ (by simp [step,hl])]
      by_cases hr : r.1<x.1
      · let k : Fin x.1 := ⟨r.1,hr⟩
        change raw (Coordinates.vector x.1 (xs.set k.val (FixedGrid.add (Coordinates.vector x.1 xs k) r.2)) i)+_ = _
        rw [Coordinates.vector_set hl]
        by_cases he : i=k
        · have hv : r.1=i.val := (congrArg Fin.val he).symm
          rw [if_pos he,←he,raw_add]
          simp [hv,add_assoc]
        · have hne : r.1≠i.val := fun h => he (Fin.ext h.symm)
          simp [he,hne]
      · rw [show step xs r=xs by unfold step; rw [List.set_eq_of_length_le]; omega]
        have hne : r.1≠i.val := by omega
        simp [hne]
  change raw (Coordinates.vector x.1 (output x) i)=_
  simpa [output,raw] using aux x.2 (List.replicate x.1 (0,0)) (by simp)

/-- Every output cell of the exact sparse scatter is a canonical
signed numerator, independently of its input summands. -/
-- Sketch: Initialization is canonical. Each replacement is
-- the canonical normalization of the two exact signed parts.
theorem read_canonical (x : Input) (i : Fin x.1) :
    canonical (Coordinates.read (output x) i.val) := by
  have aux (rs : List (ℕ × Parts)) (xs : List Parts) (hl : xs.length=x.1)
      (hx : ∀ j : Fin x.1, canonical (Coordinates.vector x.1 xs j)) :
      ∀ j : Fin x.1, canonical (Coordinates.vector x.1 (rs.foldl step xs) j) := by
    induction rs generalizing xs with
    | nil => exact hx
    | cons r rs ih =>
      apply ih _ (by simp [step,hl])
      intro j
      by_cases hr : r.1<x.1
      · let k : Fin x.1 := ⟨r.1,hr⟩
        change canonical (Coordinates.vector x.1 (xs.set k.val (FixedGrid.add (Coordinates.vector x.1 xs k) r.2)) j)
        rw [Coordinates.vector_set hl]
        split
        · exact normalize_canonical _
        · exact hx j
      · rw [show step xs r=xs by unfold step; rw [List.set_eq_of_length_le]; omega]
        exact hx j
  exact aux x.2 (List.replicate x.1 (0,0)) (by simp) (fun j => by simp [canonical]) i

def work (x : Input) := x.1+x.2.length+4

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]
  rfl

instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end Engine.Library.FlatRuns.SignedSums
