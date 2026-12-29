import BlockFlow.Impl.CMGGame.LocalSeedExact
import BlockFlow.Impl.CMGGame.LocalMatchBudget
import BlockFlow.Impl.CMGGame.RationalRoundBound

/-! The local game uses one allocated arena for its complete sequence
of sparse matching records. This invariant ties the occupied prefix
to the represented rational state and retains its original capacity. -/

namespace BlockFlow.Impl.CMGGame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Projection BlockFlow.Impl.CMGPrep
open BlockFlow.Impl.Shortcut.StoreWords

variable {n m : Nat}

/-- Header and arena dimensions independent of executed cuts. -/
structure HistoryRep (p : Prepared ℚ n) (s : State ℚ n m) (w : GameWidth) (b : Nat)
    (h : HistoryReplay.Env) : Prop where
  rows : HistoryWords.Rep h p.weights.padded s.replayHistory
  cap : HistoryReplay.cap h=2^b
  grid : HistoryReplay.grid h=w.projectionGrid
  stride : HistoryReplay.stride h=m+2*n
  counts : (HistoryReplay.counts h).length=w.rounds
  arena : (HistoryReplay.history h).length=(m+2*n)*w.rounds

namespace HistoryRep

-- Sketch: The public preallocation has exactly one header per round
-- and the fixed stride times the round bound in record slots.
theorem initial (p : Prepared ℚ n) (w : GameWidth) (b : Nat) :
    HistoryRep p (State.initial ℚ n m) w b
      (HistoryReplay.seed (2^b,w.projectionGrid,n,m+2*n,w.rounds,List.ofFn (encode ∘ p.weights.padded))) := by
  refine ⟨⟨rfl,rfl,rfl,?_⟩,rfl,rfl,rfl,by simp [HistoryReplay.seed,HistoryReplay.counts],by simp [HistoryReplay.seed,HistoryReplay.history]⟩
  intro j hj
  simp [State.initial,State.replayHistory] at hj

-- Sketch: The source commits precisely the new bounded prefix.
-- The physical append preserves the old rows and arena capacities.
theorem advance {p : Prepared ℚ n} {s : State ℚ n m} {w : GameWidth} {b : Nat} {h : HistoryReplay.Env}
    (hh : HistoryRep p s w b h) (blocked : Fin n → Bool) (r : BlockFlow.Impl.Shortcut.DecompositionReply ℚ n)
    (hcount : s.count<w.rounds) (φ : ℚ) (hD : 0<w.recordGrid φ)
    (hw : gridWidth (w.recordGrid φ) (w.recordMass m)≤b) (hn : n≤2^b)
    (hr : ∀ a∈r.records, GridBound (w.recordGrid φ) (w.recordMass m) a.amount) :
    HistoryRep p (s.advance blocked r) w b (HistoryReplay.guarded (h,(replyWords r).1)) := by
  let es : List (Edge ℚ n) := r.records.map fun a => ⟨a.tail,a.head,a.amount⟩
  have he : es.map ReplayWords.edgeWords=(replyWords r).1 := by
    simp [es,replyWords,List.map_map,Function.comp_def,ReplayWords.edgeWords,recordWords]
  have hclip : ∀ e∈es, HistoryReplay.clip (HistoryReplay.cap h) (ReplayWords.edgeWords e)=ReplayWords.edgeWords e := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    rw [hh.cap]
    exact record_guard hD hw hn _ (hr a ha)
  have hround : HistoryReplay.rounds h=s.count := hh.rows.count.trans s.replayHistory_length
  have hslot : HistoryReplay.rounds h<(HistoryReplay.counts h).length := by rwa [hround,hh.counts]
  have hroom : HistoryReplay.stride h*HistoryReplay.rounds h+min (HistoryReplay.stride h) es.length≤(HistoryReplay.history h).length := by
    rw [hh.stride,hround,hh.arena]
    have hm := Nat.mul_le_mul_left (m+2*n) (show s.count+1≤w.rounds by omega)
    rw [Nat.mul_succ] at hm
    omega
  have hnew := HistoryWords.guarded_rep hh.rows es hclip hroom hslot
  have hhistory : (s.advance blocked r).replayHistory=s.replayHistory++[es.take (HistoryReplay.stride h)] := by
    simp [State.advance,State.replayHistory,capRecords,es,hh.stride,List.map_take]
  rw [he,← hhistory] at hnew
  have hshape := HistoryReplay.commit_shape (h,HistoryReplay.guardRows (h,(replyWords r).1))
  exact ⟨hnew,hh.cap,hh.grid,hh.stride,hshape.1.trans hh.counts,hshape.2.trans hh.arena⟩

end HistoryRep
end BlockFlow.Impl.CMGGame
