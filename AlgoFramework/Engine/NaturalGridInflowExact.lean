import Engine.NaturalGridInflow
import Engine.FixedGridBounds

/-! A uniform absolute numerator bound makes every defensive
clip in the signed endpoint pass transparent. The physical
prefix retains a fixed magnitude envelope while matching
ordinary exact signed-integer accumulation. -/

namespace Engine.NaturalGridInflow

open Engine Engine.FixedGrid

def exactStep (x : Input) (s : List Parts) (i : Nat) : List Parts :=
  let uv := Coordinates.read (ends x) i
  let q := Coordinates.read (flow x) i
  let a := s.set uv.1 (FixedGrid.sub (Coordinates.read s uv.1) q)
  a.set uv.2 (FixedGrid.add (Coordinates.read a uv.2) q)

def bounded (B : Nat) (xs : List Parts) : Prop := ∀ a ∈ xs, magnitude a ≤ B

theorem read_bounded {B : Nat} {xs : List Parts} (h : bounded B xs) (i : Nat) : magnitude (Coordinates.read xs i) ≤ B := by
  by_cases hi : i < xs.length
  · simp only [Coordinates.read,List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem hi)
  · simp [Coordinates.read,hi,magnitude]
    change 0+0 ≤ B
    omega

-- Sketch: Both individual signed parts are bounded by their
-- magnitude, so clipping at a larger cap is exactly identity.
theorem clip_eq {C : Nat} {a : Parts} (h : magnitude a ≤ C) : clip C a = a := by
  have ha := part_le_magnitude a
  exact Prod.ext (min_eq_right (ha.1.trans h)) (min_eq_right (ha.2.trans h))

-- Sketch: One exact signed endpoint update is bounded by the
-- previous cell magnitude plus the incoming contribution.
-- Replacing a cell preserves this bound for every other cell.
theorem exactStep_bound (x : Input) (s : List Parts) (i B M : Nat) (hs : bounded B s)
    (hq : magnitude (Coordinates.read (flow x) i) ≤ M) : bounded (B+2*M) (exactStep x s i) := by
  let uv := Coordinates.read (ends x) i
  let q := Coordinates.read (flow x) i
  let a := s.set uv.1 (FixedGrid.sub (Coordinates.read s uv.1) q)
  have hsub : magnitude (FixedGrid.sub (Coordinates.read s uv.1) q) ≤ B+M :=
    (sub_magnitude _ _).trans (Nat.add_le_add (read_bounded hs uv.1) hq)
  have ha : bounded (B+M) a := by
    intro p hp
    rcases List.mem_or_eq_of_mem_set hp with hp | rfl
    · exact (hs p hp).trans (by omega)
    · exact hsub
  have hadd : magnitude (FixedGrid.add (Coordinates.read a uv.2) q) ≤ B+2*M := by
    have h := (add_magnitude _ _).trans (Nat.add_le_add (read_bounded ha uv.2) hq)
    change magnitude (FixedGrid.add (Coordinates.read a uv.2) q) ≤ B+M+M at h
    omega
  intro p hp
  change p ∈ a.set uv.2 (FixedGrid.add (Coordinates.read a uv.2) q) at hp
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · exact (ha p hp).trans (by omega)
  · exact hadd

-- Sketch: The same intermediate magnitude estimates apply
-- before each clip. Both writes are therefore identical to
-- the unguarded source update when the public cap suffices.
theorem step_eq (x : Input) (s : List Parts) (i B M : Nat) (hs : bounded B s)
    (hq : magnitude (Coordinates.read (flow x) i) ≤ M) (hcap : B+2*M ≤ cap x) :
    step x s i = exactStep x s i := by
  let uv := Coordinates.read (ends x) i
  let q := Coordinates.read (flow x) i
  let a := s.set uv.1 (FixedGrid.sub (Coordinates.read s uv.1) q)
  have hsub : magnitude (FixedGrid.sub (Coordinates.read s uv.1) q) ≤ B+M :=
    (sub_magnitude _ _).trans (Nat.add_le_add (read_bounded hs uv.1) hq)
  have ha : bounded (B+M) a := by
    intro p hp
    rcases List.mem_or_eq_of_mem_set hp with hp | rfl
    · exact (hs p hp).trans (by omega)
    · exact hsub
  have hadd : magnitude (FixedGrid.add (Coordinates.read a uv.2) q) ≤ cap x := by
    have h := (add_magnitude _ _).trans (Nat.add_le_add (read_bounded ha uv.2) hq)
    change magnitude (FixedGrid.add (Coordinates.read a uv.2) q) ≤ B+M+M at h
    omega
  unfold step exactStep
  dsimp only
  rw [clip_eq (hsub.trans (by omega : B+M ≤ cap x)),clip_eq hadd]

-- Sketch: After i edge visits every accumulator is bounded
-- by twice i times the maximum edge numerator. Induct on the
-- actual indexed traversal and use the exact local step.
theorem output_exact (x : Input) (M : Nat) (hf : bounded M (flow x)) (hcap : 2*m x*M ≤ cap x) :
    (output x).2 = (List.range (m x)).foldl (exactStep x) (seed x) := by
  have h (i : Nat) (hi : i ≤ m x) :
      (List.range i).foldl (step x) (seed x) = (List.range i).foldl (exactStep x) (seed x) ∧
      bounded (2*i*M) ((List.range i).foldl (exactStep x) (seed x)) := by
    induction i with
    | zero =>
      refine ⟨rfl,?_⟩
      intro p hp
      change p ∈ List.replicate (n x) (0,0) at hp
      have he := (List.mem_replicate.mp hp).2
      subst p
      simp [magnitude]
    | succ i ih =>
      obtain ⟨he,hb⟩ := ih (by omega)
      have hq := read_bounded hf i
      have hmul : 2*(i+1)*M ≤ cap x := (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hi)).trans hcap
      have hcap' : 2*i*M+2*M ≤ cap x := by simpa [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] using hmul
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] at ⊢
      rw [he,step_eq x _ i _ M hb hq hcap']
      exact ⟨rfl,by simpa [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] using exactStep_bound x _ i _ M hb hq⟩
  exact (h _ le_rfl).1

end Engine.NaturalGridInflow
