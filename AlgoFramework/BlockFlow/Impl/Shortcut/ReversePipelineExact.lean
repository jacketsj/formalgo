import BlockFlow.Impl.Shortcut.ControlGlobalExact
import BlockFlow.Impl.Shortcut.InitGridWords
import BlockFlow.Impl.Shortcut.PruneWordsOutput
import Engine.Library.ShortcutReversePipeline

/-! # Exact physical common-grid matching

The compiled reverse-cursor pipeline realizes the very same
initialized elimination, ordered terminal records, greedy
pruning and counters as the mathematical indexed service.
The result's logical prefix excludes only unused allocated
rows. Balanced source input, including the empty graph,
never takes the failure or premature fuel-exit branch. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.FixedGrid Engine.Library Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {n m : Nat} (G : Digraph n m)

def pipelineInput (D F : Nat) (f : Fin m → Parts) (b : Fin n → Parts) (wanted : Fin n → Nat) : ShortcutPipeline.Input :=
  (n,m,D,F,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn f,List.ofFn b,List.ofFn wanted)

structure PipelineExact (D F : Nat) (target : Fin n → Nat) (z : ShortcutPipeline.Output) (out : IndexedDecomposition n) : Prop where
  grid : z.1 = D*F
  records : List.Forall₂ (ArcRep (D*F) (Function.Embedding.refl (Fin n))) (z.2.2.1.take z.2.1)
    (greedyPrune (fun v => (target v : ℝ)/F) out.records)
  count : z.2.1 = out.records.length
  counters : z.2.2.2 = (1,out.pairs,out.handles,out.skipped,out.pushes,out.pops,out.comparisons)

-- Sketch: Initialization gives the same ordered cleaned
-- terminal embedding on a common denominator. Its inner
-- vertices are balanced, so the seed/run theorem applies.
-- Endpoint legality is preserved by elimination, allowing
-- exact newest-first greedy extraction of terminal records.
theorem reverse_pipeline_exact (D F : Nat) (hD : 0 < D) (hF : 0 < F)
    (f : Fin m → Parts) (b : Fin n → Parts) (wanted : Fin n → Nat)
    (hdiv : ∀ v, G.inflow (flowVal D f) v = sinkVal D b v - sourceVal D b v) :
    ∃ out, decomposeIndexed G (flowVal D f) (sourceVal D b) (sinkVal D b)=some out ∧
      PipelineExact D F wanted (ShortcutPipeline.reverseOutput (pipelineInput G D F f b wanted)) out := by
  let x := pipelineInput G D F f b wanted
  let R := m+2*n
  let P := pairBound (n,R)
  let H := heapDepth (n,R)
  let a := initInput G P f b
  let s := (ShortcutInitWords.output a).2
  let es := initialArcs G (flowVal D f) (sourceVal D b) (sinkVal D b)
  let vs := TerminalVertex.originalList n
  have hseed := init_grid_rep G D P hD f b
  have hrep : Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) s (ArcStore.insertAll es ArcStore.empty) := hseed.1
  have hcap : (slots s).length = R+2*P := hseed.2.2
  have hlen : es.length ≤ R := initialArcs_length_le G _ _ _
  have hvalid := initialArcs_valid G (flowVal D f) (sourceVal D b) (sinkVal D b)
  have hs : ∀ v, 0 ≤ sourceVal D b v := fun v => div_nonneg (by positivity) (by positivity)
  have ht : ∀ v, 0 ≤ sinkVal D b v := fun v => div_nonneg (by positivity) (by positivity)
  have hbal : ∀ v ∈ vs, balance es v=0 := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    change balance (initialArcs G (flowVal D f) (sourceVal D b) (sinkVal D b)) (.inner u)=0
    rw [initialArcs_balance G _ hs ht]
    change G.inflow (flowVal D f) u+sourceVal D b u-sinkVal D b u=0
    rw [hdiv]; ring
  obtain ⟨t,he,hout,hr⟩ := seeded_run_exact hD hrep hlen hcap.ge (le_refl P) (le_refl H) hvalid hbal
  let y := reverseResult (seed (n,R,P,H,s))
  have hpath := hout.run.path.reach
  rw [GlobalStore.start_logical] at hpath
  have hendpoint := global_endpoints hpath (initialArcs_endpoints G (flowVal D f) (sourceVal D b) (sinkVal D b))
  have hterminal : TerminalOnly t.store.view := terminalOnly_of_eliminated hout.elimination (TerminalVertex.originalList_toFinset n) hendpoint
  let out : IndexedDecomposition n := ⟨t.store.view.map projectArc,t.pairs,t.store.slots.next,t.skipped,t.pushes,t.pops,t.charge⟩
  have hp := prune_output_exact hD hF wanted hr.represented hterminal
  have hvertices : vertices y=n := (reverse_result_shape (seed (n,R,P,H,s)) hrep.room).1
  have he' : (GlobalStore.start (TerminalVertex.originalList n) (initialArcs G (flowVal D f) (sourceVal D b) (sinkVal D b))).run=some t := he
  refine ⟨out,by simp [decomposeIndexed,he',out],?_⟩
  have hz : ShortcutPipeline.reverseOutput x = ShortcutPipeline.pruned (y,D,F,List.ofFn wanted) := rfl
  change PipelineExact D F wanted (ShortcutPipeline.reverseOutput x) out
  rw [hz]
  have hpr : (ShortcutPipeline.prunePrepare (y,D,F,List.ofFn wanted)).1=pruneInput D F wanted (store y) := by
    change (vertices y,D,F,List.ofFn wanted,store y)=(n,D,F,List.ofFn wanted,store y)
    rw [hvertices]
  unfold ShortcutPipeline.pruned ShortcutPipeline.pruneFinish
  rw [hpr]
  refine ⟨rfl,hp.1,by rw [hp.2.1]; simp [out],?_⟩
  change (flag y,pairs y,used (store y),skipped y,pushes y,pops y,comparisons y)=(1,t.pairs,t.store.slots.next,t.skipped,t.pushes,t.pops,t.charge)
  rw [hr.flag_eq,hout.run.done,hr.pair_eq,hr.represented.cursor,hr.skipped_eq,hr.push_eq,hr.pop_eq,hr.comparison_eq]
  rfl

end BlockFlow.Impl.Shortcut.StoreWords
