import BlockFlow.Impl.Shortcut.StoreWordsInit
import BlockFlow.Impl.Shortcut.Embed
import Engine.FixedGridBounds

/-! The initial terminal embedding may be built directly
from its common-grid signed cells. Its oriented positive
arcs, including the source and sink supplies, preserve the
reference occurrence order. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.FixedGrid Engine.Library.ShortcutStoreWords Engine.Library.ShortcutInitWords BlockFlow.Gen.Shortcut

variable {n m : Nat} (G : Digraph n m)

def initInput (P : Nat) (f : Fin m → Parts) (b : Fin n → Parts) : Input :=
  (n,m,P,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn f,List.ofFn b)

noncomputable def flowVal (D : Nat) (f : Fin m → Parts) : Fin m → ℝ := fun e => value D (f e)
noncomputable def sourceVal (D : Nat) (b : Fin n → Parts) : Fin n → ℝ := fun v => ((b v).2:ℝ)/D
noncomputable def sinkVal (D : Nat) (b : Fin n → Parts) : Fin n → ℝ := fun v => ((b v).1:ℝ)/D

theorem edge_cell (P : Nat) (f : Fin m → Parts) (b : Fin n → Parts) (e : Fin m) :
    edge (initInput G P f b) e.val = if G.tail e = G.head e then (0,0,0) else
    if (f e).1 < (f e).2 then ((G.head e).val,(G.tail e).val,(f e).2-(f e).1) else
      ((G.tail e).val,(G.head e).val,(f e).1-(f e).2) := by
  unfold edge initInput
  simp [ends,flow,Coordinates.read,e.isLt,Fin.val_inj]

-- Sketch: The signed numerator orientation agrees with
-- the rational sign by positivity of its denominator.
-- Coincident endpoints and zero weight are removed.
theorem edge_rep (D P : Nat) (hD : 0 < D) (f : Fin m → Parts) (b : Fin n → Parts) (e : Fin m) :
    let r := edge (initInput G P f b) e.val
    let a := edgeArc G (flowVal D f) e
    if amount r=0 then ¬ a.Valid else a.Valid ∧ ArcRep D (BlockFlow.Impl.Shortcut.terminalIndex n) r a := by
  rw [edge_cell G P f b e]
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have heq : 0 ≤ flowVal D f e ↔ (f e).2 ≤ (f e).1 := by
    unfold flowVal value raw
    rw [← zero_div (D:ℝ),div_le_div_iff_of_pos_right hD',sub_nonneg]
    exact_mod_cast (Iff.rfl : (f e).2 ≤ (f e).1 ↔ (f e).2 ≤ (f e).1)
  by_cases hloop : G.tail e = G.head e
  · rw [if_pos hloop]
    simp only [amount,if_true]
    unfold edgeArc
    split <;> simp [Arc.Valid,hloop]
  · rw [if_neg hloop]
    by_cases hn : (f e).1 < (f e).2
    · rw [if_pos hn,edgeArc,if_neg (fun h => (Nat.not_le_of_gt hn) (heq.mp h))]
      have hpos : 0 < (f e).2-(f e).1 := by omega
      have he : ((↑((f e).2-(f e).1) : ℝ)/(D:ℝ)) = -flowVal D f e := by
        unfold flowVal value raw
        rw [Nat.cast_sub hn.le]
        ring
      have hneg : 0 < -flowVal D f e := by rw [← he]; exact div_pos (by exact_mod_cast hpos) hD'
      simp only [amount,show (f e).2-(f e).1 ≠ 0 by omega,if_false]
      exact ⟨⟨hneg,fun h => hloop (TerminalVertex.inner.inj h).symm⟩,rfl,rfl,he⟩
    · have hab := le_of_not_gt hn
      rw [if_neg hn,edgeArc,if_pos (heq.mpr hab)]
      have he : ((↑((f e).1-(f e).2) : ℝ)/(D:ℝ)) = flowVal D f e := by unfold flowVal value raw; rw [Nat.cast_sub hab]
      by_cases hz : (f e).1-(f e).2=0
      · simp [amount,hz,Arc.Valid,← he]
      · simp only [amount,hz,if_false]
        refine ⟨⟨?_,fun h => hloop (TerminalVertex.inner.inj h)⟩,rfl,rfl,he⟩
        rw [← he]
        exact div_pos (by exact_mod_cast (Nat.pos_of_ne_zero hz)) hD'

-- Sketch: Source and sink copy IDs are exactly the two
-- terminal-copy blocks. Their nonnegative grid numerators
-- vanish precisely when their logical arc is discarded.
theorem source_rep (D P : Nat) (hD : 0 < D) (f : Fin m → Parts) (b : Fin n → Parts) (v : Fin n) :
    let r := source (initInput G P f b) v.val
    let a := sourceArc (sourceVal D b) v
    if amount r=0 then ¬ a.Valid else a.Valid ∧ ArcRep D (BlockFlow.Impl.Shortcut.terminalIndex n) r a := by
  have he : source (initInput G P f b) v.val = (n+v.val,v.val,(b v).2) := by simp [source,initInput,Engine.Library.ShortcutInitWords.n,imbalance,Coordinates.read,v.isLt]
  rw [he]
  by_cases hz : (b v).2=0
  · simp [amount,hz,sourceArc,sourceVal,Arc.Valid]
  · simp only [amount,hz,if_false]
    exact ⟨⟨div_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hD),by simp [sourceArc,sinkArc]⟩,rfl,rfl,rfl⟩

theorem sink_rep (D P : Nat) (hD : 0 < D) (f : Fin m → Parts) (b : Fin n → Parts) (v : Fin n) :
    let r := sink (initInput G P f b) v.val
    let a := sinkArc (sinkVal D b) v
    if amount r=0 then ¬ a.Valid else a.Valid ∧ ArcRep D (BlockFlow.Impl.Shortcut.terminalIndex n) r a := by
  have he : sink (initInput G P f b) v.val = (v.val,2*n+v.val,(b v).1) := by simp [sink,initInput,Engine.Library.ShortcutInitWords.n,imbalance,Coordinates.read,v.isLt]
  rw [he]
  by_cases hz : (b v).1=0
  · simp [amount,hz,sinkArc,sinkVal,Arc.Valid]
  · simp only [amount,hz,if_false]
    exact ⟨⟨div_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hD),by simp [sourceArc,sinkArc]⟩,rfl,rfl,rfl⟩

-- Sketch: Every candidate index belongs to exactly one of
-- the three original scans. The candidate lemmas supply
-- the reverse-scan representation invariant.
theorem init_grid_rep (D P : Nat) (hD : 0 < D) (f : Fin m → Parts) (b : Fin n → Parts) :
    let x := initInput G P f b
    Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) (output x).2
      (ArcStore.insertAll (initialArcs G (flowVal D f) (sourceVal D b) (sinkVal D b)) ArcStore.empty) ∧
      used (output x).2 ≤ count x ∧ (slots (output x).2).length = capacity x := by
  let x := initInput G P f b
  let es := rawArcs G (flowVal D f) (sourceVal D b) (sinkVal D b)
  have he : es.length = count x := by simp [es,rawArcs,count,initInput,x,Engine.Library.ShortcutInitWords.n,Engine.Library.ShortcutInitWords.m]; omega
  apply init_rep x D _ rfl es he
  intro i hi
  have hi' : i < m+2*n := by rw [he] at hi; exact hi
  by_cases hem : i < m
  · have hcan : candidate x i = edge x i := by
      unfold candidate; change (if i < m then _ else _) = _; rw [if_pos hem]
    rw [hcan]
    have hidx : es[i] = edgeArc G (flowVal D f) ⟨i,hem⟩ := by
      simp [es,rawArcs,List.getElem_append_left,hem]
    rw [hidx]
    exact edge_rep G D P hD f b ⟨i,hem⟩
  · by_cases hen : i < m+n
    · have hcan : candidate x i = source x (i-m) := by
        unfold candidate
        change (if i < m then _ else if i < m+n then _ else _) = _
        rw [if_neg hem,if_pos hen]; rfl
      rw [hcan]
      have hsub : i-m<n := by omega
      have hidx : es[i] = sourceArc (sourceVal D b) ⟨i-m,hsub⟩ := by
        let l₁ := (List.finRange m).map (edgeArc G (flowVal D f))
        let l₂ := (List.finRange n).map (sourceArc (sourceVal D b))
        let l₃ := (List.finRange n).map (sinkArc (sinkVal D b))
        have hl₁ : l₁.length = m := by simp [l₁]
        have hl₂ : l₂.length = n := by simp [l₂]
        change ((l₁++l₂)++l₃)[i]'(by exact hi) = _
        rw [List.getElem_append_left (by simp [hl₁,hl₂]; exact hen)]
        rw [List.getElem_append_right (by rw [hl₁]; omega)]
        simp [hl₁,l₂]
      rw [hidx]
      exact source_rep G D P hD f b ⟨i-m,hsub⟩
    · have hcan : candidate x i = sink x (i-m-n) := by
        unfold candidate
        change (if i < m then _ else if i < m+n then _ else _) = _
        rw [if_neg hem,if_neg hen]; rfl
      rw [hcan]
      have hsub : i-m-n<n := by omega
      have hidx : es[i] = sinkArc (sinkVal D b) ⟨i-m-n,hsub⟩ := by
        let l₁ := (List.finRange m).map (edgeArc G (flowVal D f))
        let l₂ := (List.finRange n).map (sourceArc (sourceVal D b))
        let l₃ := (List.finRange n).map (sinkArc (sinkVal D b))
        have hl₁ : l₁.length = m := by simp [l₁]
        have hl₂ : l₂.length = n := by simp [l₂]
        change ((l₁++l₂)++l₃)[i]'(by exact hi) = _
        rw [List.getElem_append_right (by simp [hl₁,hl₂]; omega)]
        simp [hl₁,hl₂,l₃,Nat.sub_sub]
      rw [hidx]
      exact sink_rep G D P hD f b ⟨i-m-n,hsub⟩

end BlockFlow.Impl.Shortcut.StoreWords
