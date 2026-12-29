import BlockFlow.Ipm.Nonlinear.Reachable.ValidationCorrect
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Hierarchy
import BlockFlow.Impl.Hierarchy.RoundedSize

/-! # Structural validation of actual rounded hierarchy output

The returned rows are already indexed lists of members. Their packed
form feeds the verified counting region directly. The existing
all-reply layer-size theorem pays for validation on bad random draws
as well as successful ones. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.Validation

open Engine Gen.CutCoords Impl.Sampling Impl.Hierarchy Tape.Installed
open BlockFlow.Approx.Level

variable {n : Nat}

def familyPack (cap : Nat) : Option (Family n) → Input
  | none => pack cap ([] : List (List (Fin n)))
  | some f => pack cap f.rows.toList

theorem family_output_iff (cap : Nat) (f : Option (Family n)) :
    output (familyPack cap f) = true ↔
      Overlap (familyCuts f) cap ∧ ∀ C ∈ familyCuts f, C.Nonempty := by
  cases f
  · exact output_pack_iff cap ([] : List (List (Fin n)))
  · exact output_pack_iff cap _

theorem family_volume (f : Family n) :
    (f.rows.toList.map List.length).sum = Buckets.size f.rows := by
  have h : f.rows.toList = List.ofFn (Buckets.row f.rows) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Buckets.row]
  rw [h,List.ofFn_eq_map,List.map_map,Buckets.sum_finRange]
  rfl

theorem family_work (cap : Nat) (f : Family n) :
    work (familyPack cap (some f)) = 3*n+11*f.count+2*Buckets.size f.rows+20 := by
  rw [familyPack,work_pack,family_volume]
  simp

def budget (n B : Nat) := 3*n+13*(levelCountBound B*n)+20

-- Sketch: Every layer is a partition on every path. Both the
-- number of rows and the number of members are bounded by the
-- layer count times the number of vertices.
theorem rounded_family_work {V : Type} [Inhabited V] {m : Nat}
    (round : Nat → V → Method (BlockFlow.Spec.OpRet V) V)
    (G : Digraph n m) (c : Fin m → V) (B a cap : Nat)
    (hn : n ≤ B) (hm : m ≤ B) :
    (roundedBuilderM round G c B a).Ensures
      (fun f => work (familyPack cap f) ≤ budget n B) := by
  have h := roundedBuilderM_size_weight round G c B a hn hm (fun _=>1)
  refine h.weaken ?_
  intro f hf
  cases f with
  | none => simp [familyPack,work_pack,budget]
  | some f =>
    have hs := hf f rfl
    rw [family_work]
    unfold budget
    omega

end BlockFlow.Ipm.Nonlinear.Reachable.Validation
