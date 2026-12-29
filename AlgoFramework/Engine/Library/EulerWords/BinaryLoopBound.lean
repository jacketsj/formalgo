import Engine.Library.EulerWords.BinaryLoop
import MachineKit.RowChanges

/-! Live-word bounds for repeated physical binary rounding. At
each completed bit the original graph and cost arrays stay
retained. The actual halving of a signed value changed by at
most one unit keeps both sign parts within a linear allowance,
even on arbitrary raw numerator and mark arrays. -/

namespace Engine.Library.EulerWords.BinaryLoop
open Engine Engine.FixedGrid MachineKit.Control

private theorem floor_bound (p : Parts) (m : ℕ) (hp : p.1 ≤ m) (hq : p.2 ≤ m) :
    (floorParts p 2).1 < m+2 ∧ (floorParts p 2).2 < m+2 := by
  unfold floorParts
  simp only [show (2:ℕ)≠0 by decide,if_false]
  split
  · have h := Nat.div_le_self (p.1-p.2) 2
    exact ⟨by change (p.1-p.2)/2 < m+2; omega,by omega⟩
  · have h := Nat.div_le_self (p.2-p.1-1) 2
    exact ⟨by omega,by change (p.2-p.1-1)/2+1 < m+2; omega⟩

-- Sketch: Each adjusted sign part is bounded by the same
-- old per-cell cap plus one, before the exact signed quotient.
theorem halfEntry_bound (x : Adjustment.HalfInput) (i m : ℕ)
    (h : SizeOK m (Coordinates.read x.1 i)) :
    SizeOK (m+2) (Adjustment.halfEntry x i) := by
  let q := Coordinates.read x.1 i
  obtain ⟨hp,hq⟩ := SizeOK.pair_iff.mp h
  have h₁ := SizeOK.nat_iff.mp hp
  have h₂ := SizeOK.nat_iff.mp hq
  change q.1 < m at h₁
  change q.2 < m at h₂
  let a := Coordinates.read x.2.1 i
  let b := x.2.2
  let y := if a=0 then q else if (a=1 ∧ b=0) ∨ (a=2 ∧ b=1) then FixedGrid.add q (1,0)
    else FixedGrid.sub q (1,0)
  have hy : y.1 ≤ m ∧ y.2 ≤ m := by
    unfold y
    split
    · exact ⟨h₁.le,h₂.le⟩
    · split <;> simp only [FixedGrid.add,FixedGrid.sub,FixedGrid.normalize,Prod.fst,Prod.snd,Nat.add_zero] <;> omega
  obtain ⟨hy₁,hy₂⟩ := floor_bound y m hy.1 hy.2
  exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hy₁,SizeOK.nat_iff.mpr hy₂⟩

-- Sketch: The halving tabulation keeps the same packed payload
-- length and every emitted cell satisfies the local bound.
theorem halfOutput_size (x : Adjustment.HalfInput) (m : ℕ) (h : SizeOK m x.1) :
    SizeOK (m+2) (Adjustment.halfOutput x) := by
  obtain ⟨hl,hp,hrow⟩ := Layout.RowForm.size_iff.mp h
  apply Layout.RowForm.size_iff.mpr
  rw [Adjustment.halfOutput_length]
  refine ⟨by omega,by omega,?_⟩
  intro p hp'
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp'
  have hi' : i < x.1.length := List.mem_range.mp hi
  apply halfEntry_bound
  unfold Coordinates.read
  rw [List.getElem?_eq_getElem hi',Option.getD_some]
  exact hrow _ (List.getElem_mem hi')

-- Sketch: One actual bit preserves the immutable environment
-- and decreases the public remaining-bit word. Every newly
-- produced numerator cell has the certified next cap.
theorem next_size {s : State} {m : ℕ} (h : SizeOK m s) : SizeOK (m+2) (next s) := by
  obtain ⟨hb,hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨he,hn⟩ := SizeOK.pair_iff.mp hi
  refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,SizeOK.pair_iff.mpr
    ⟨he.widen (by omega),?_⟩⟩
  · have hb' := SizeOK.nat_iff.mp hb
    change s.1-1 < m+2
    omega
  · exact halfOutput_size (s.2.2,BinaryPass.marks s.2,
      Adjustment.flipWord (BinaryPass.signedCost s.2)) m hn

/-- User-independent live layout bound consumed by the actual
invariant-loop word compiler. The factor of two is additive
per completed rounding bit, not a repeated multiplicative
width envelope. -/
def loopBound : IterationBound body where
  cap := Envelope.linear 2
  inv m k s := SizeOK (m+2*k) s
  start := by intro m s h; simpa using h
  step := by
    intro m k x y j h hr
    obtain ⟨rfl,rfl⟩ := hr
    have hh := next_size h
    rwa [Nat.mul_succ]
  fits := by intro m k x _ h; exact h

end Engine.Library.EulerWords.BinaryLoop
