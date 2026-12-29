import Engine.Library.FlatRuns.Counts

/-! Nonnegative weighted sparse scatter. Each record supplies a
destination and a natural summand. Allocate one result cell per
destination and add exactly the listed summands in place. -/

namespace Engine.Library.FlatRuns.NatSums
open Engine MachineKit.Control

abbrev Input := ℕ × List (ℕ × ℕ)

def step (xs : List ℕ) (r : ℕ × ℕ) : List ℕ :=
  xs.set r.1 (Coordinates.read xs r.1+r.2)

def output (x : Input) : List ℕ :=
  x.2.foldl step (List.replicate x.1 0)

def plan : Algorithm output :=
  ((Algorithm.appendRowsNat Prod.fst (fun _ => 0)).map
    (fun z => (z.1.2,z.2))).thenDo (Algorithm.foldFrom step)

-- Sketch: One initialized destination array and complete local scatter.
theorem plan_cost (x : Input) : plan.cost x=x.1+x.2.length+4 := by
  change (x.1+1+1)+(x.2.length+1+1)=_
  omega

/-- Every valid destination receives exactly its listed sum. -/
-- Sketch: Induct over the supplied scatter list. Only its
-- selected cell changes; out-of-range destinations are ignored.
theorem read_output (x : Input) (i : Fin x.1) :
    Coordinates.read (output x) i.val =
      (x.2.map (fun r => if r.1=i.val then r.2 else 0)).sum := by
  have aux (rs : List (ℕ × ℕ)) (xs : List ℕ) (hl : xs.length=x.1) :
      Coordinates.vector x.1 (rs.foldl step xs) i =
        Coordinates.vector x.1 xs i+
          (rs.map (fun r => if r.1=i.val then r.2 else 0)).sum := by
    induction rs generalizing xs with
    | nil => simp
    | cons r rs ih =>
      rw [List.foldl_cons,ih _ (by simp [step,hl])]
      by_cases hr : r.1<x.1
      · let k : Fin x.1 := ⟨r.1,hr⟩
        change Coordinates.vector x.1 (xs.set k.val (Coordinates.vector x.1 xs k+r.2)) i+_ = _
        rw [Coordinates.vector_set hl]
        by_cases he : i=k
        · have hv : r.1=i.val := (congrArg Fin.val he).symm
          rw [if_pos he,←he]
          simp [hv,Nat.add_assoc]
        · have hne : r.1≠i.val := fun h => he (Fin.ext h.symm)
          simp [he,hne]
      · rw [show step xs r=xs by unfold step; rw [List.set_eq_of_length_le]; omega]
        have hne : r.1≠i.val := by omega
        simp [hne]
  change Coordinates.vector x.1 (output x) i=_
  simpa [output] using aux x.2 (List.replicate x.1 0) (by simp)

def work (x : Input) := x.1+x.2.length+4

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]
  rfl

instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end Engine.Library.FlatRuns.NatSums
