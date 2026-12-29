import BlockFlow.Impl.CMGPrep.EndpointGraph

/-! # Physical graph endpoint scans

The compiled controller receives one compact endpoint record per
edge and one initialized rational cell per vertex. Its result is
the canonical encoding of the original exact finite degree or
inflow method. Shared-grid bounds make every guard transparent.
-/

namespace BlockFlow.Impl.CMGPrep.EndpointCells

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n m : Nat} (G : Digraph n m)

def degreeInput (D M : Nat) (c : Fin m → ℚ) (selected : Fin m → Bool) : EndpointFold.Input :=
  input (2^(gridWidth D (m*(2*M))))
    ((List.finRange m).map (degreeRecord G c selected)) (List.replicate n 0)

def inflowInput (D M : Nat) (c : Fin m → ℚ) : EndpointFold.Input :=
  input (2^(gridWidth D (m*(2*M))))
    ((List.finRange m).map (inflowRecord G c)) (List.replicate n 0)

private theorem zeroCells (D n : Nat) : Bounded D 0 (List.replicate n 0) := by
  intro a ha
  have h := (List.mem_replicate.mp ha).2
  subst a
  exact GridBound.zero _ _

-- Sketch: A selected degree record carries the original capacity;
-- an unselected record carries zero. Both addition tags are valid.
theorem degreeInput_correct {D M : Nat} (hD : 0 < D)
    (c : Fin m → ℚ) (selected : Fin m → Bool) (hc : ∀ e, GridBound D M (c e)) :
    ∃ out, evalRat (degreeM G c selected) = some out ∧
      (EndpointFold.output (degreeInput G D M c selected)).2 = (1,List.ofFn (encode ∘ out)) := by
  obtain ⟨out,hout,hs⟩ := degreeM_sim G c selected
  let rs := (List.finRange m).map (degreeRecord G c selected)
  have hr : ∀ r ∈ rs, RecordBound D M r := by
    intro r h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    refine ⟨Or.inl rfl,Or.inl rfl,?_⟩
    unfold degreeRecord
    dsimp only
    split
    · exact hc e
    · exact GridBound.zero _ _
  have hlen : rs.length = m := by simp [rs]
  have h := output_exact hD rs (List.replicate n 0) (zeroCells D n) hr
    (K := m*(2*M)) (by rw [hlen]; simp)
  refine ⟨out,hout,?_⟩
  change (EndpointFold.output (input _ rs _)).2 = _
  rw [h]
  dsimp only
  rw [hs,List.map_ofFn]

-- Sketch: Signed inflow has the same capacity grid, and its
-- first and second tags select subtraction and addition.
theorem inflowInput_correct {D M : Nat} (hD : 0 < D)
    (c : Fin m → ℚ) (hc : ∀ e, GridBound D M (c e)) :
    ∃ out, evalRat (inflowM G c) = some out ∧
      (EndpointFold.output (inflowInput G D M c)).2 = (1,List.ofFn (encode ∘ out)) := by
  obtain ⟨out,hout,hs⟩ := inflowM_sim G c
  let rs := (List.finRange m).map (inflowRecord G c)
  have hr : ∀ r ∈ rs, RecordBound D M r := by
    intro r h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact ⟨Or.inr rfl,Or.inl rfl,hc e⟩
  have hlen : rs.length = m := by simp [rs]
  have h := output_exact hD rs (List.replicate n 0) (zeroCells D n) hr
    (K := m*(2*M)) (by rw [hlen]; simp)
  refine ⟨out,hout,?_⟩
  change (EndpointFold.output (input _ rs _)).2 = _
  rw [h]
  dsimp only
  rw [hs,List.map_ofFn]

-- Sketch: The scan executes two guarded row writes per physical
-- edge record, with a cap determined by the shared grid width.
theorem input_work {D M : Nat} (rs : List Record) (xs : List ℚ) :
    EndpointFold.work (input (2^(gridWidth D M)) rs xs) =
      2*rs.length*(24*(gridWidth D M+1)+75)+3 := by
  rw [EndpointFold.work_eq]
  unfold input Guard.work Guard.cap
  simp only [Nat.one_le_pow _ _ (by decide : 0 < 2),max_eq_right,Nat.log2_two_pow]

theorem degreeInput_work (D M : Nat) (c : Fin m → ℚ) (selected : Fin m → Bool) :
    EndpointFold.work (degreeInput G D M c selected) =
      2*m*(24*(gridWidth D (m*(2*M))+1)+75)+3 := by
  simp [degreeInput,input_work]

theorem inflowInput_work (D M : Nat) (c : Fin m → ℚ) :
    EndpointFold.work (inflowInput G D M c) =
      2*m*(24*(gridWidth D (m*(2*M))+1)+75)+3 := by
  simp [inflowInput,input_work]

end BlockFlow.Impl.CMGPrep.EndpointCells
