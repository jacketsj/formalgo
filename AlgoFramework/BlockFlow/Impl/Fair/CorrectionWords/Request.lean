import BlockFlow.Impl.Fair.CorrectionWords.Bounds

/-! # The symmetric box, its base capacities and the original tables

The broadcast computes one scaled column. The edge pass uses that
same value for each endpoint direction, including loops.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

open BlockFlow.Impl.Finite.RationalService (binary)
variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

theorem Data.edges (p : Data n m L) (a : Point n m) :
    let s : Source := ((p.input a).1,List.ofFn (encode ∘ p.caps a))
    (List.range (count s)).map (symmetric s) = List.ofFn (BoxWords.edge p.G (p.box a)) := by
  intro s
  have hl : count s = m := List.length_ofFn
  rw [hl]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < m := by simpa using hj
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    simp [symmetric,s,Data.input,ProgressWords.raw,ProgressWords.input,
      CMGPrep.EndpointCells.graphEdges,h,BoxWords.edge,Data.box]

theorem Room.scaled_eq (h : Room p a D d w l j) (v : Valid p l r) :
    (CorrectionWords.scaled (p.input a)).1.2 = List.ofFn (encode ∘ p.caps a) := by
  have hs := v.space
  obtain ⟨hd,hw⟩ := h.room
  have bound : d+w+1 ≤ p.W := by omega
  suffices key : Broadcast.output (scaleRequest (p.input a)) =
      (List.ofFn (encode ∘ p.base),List.ofFn (encode ∘ p.caps a)) from congrArg Prod.snd key
  apply Broadcast.output_of_run (cap := 2^p.W) (tag := 3) (encode a.scale)
    (encode ∘ p.base) (encode ∘ p.caps a)
  intro i
  exact binary ((h.scaled.factor.width h.grid).mono bound)
    (((h.scaled.cap i).width h.grid).mono bound)
    (((h.scaled.product i).width h.grid).mono bound)
    (by simp [Service.reply,mul_encode,Data.caps])

theorem Room.ready_eq (h : Room p a D d w l j) (v : Valid p l r) :
    ready (p.input a) = (p.request a,p.input a) := by
  simp only [ready,h.scaled_eq v,p.edges a]
  rfl

end BlockFlow.Impl.Fair.CorrectionWords
