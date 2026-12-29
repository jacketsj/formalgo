import BlockFlow.Impl.Shortcut.ReverseRecordsExact
import BlockFlow.Impl.CMGPrep.RationalGreedy
import BlockFlow.Impl.CMGPrep.GridInflowLink

/-! The physical matching result, including exact ordered
records and operation counters, identifies the original
rational shortcut-and-greedy continuation. This lets the
round controller replace its scalar source method without
changing the deterministic replay. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.FixedGrid Engine.RationalWords Engine.Library BlockFlow.Gen.Shortcut BlockFlow.Spec
open BlockFlow.Impl.CMGPrep.GridInflowLink

variable {n m : Nat} (G : Digraph n m)

/-- The original rational continuation after the raw
flow, source supplies, and sink supplies have been built. -/
def pruneContinuation (f : Fin m → ℚ) (s t d : Fin n → ℚ) (left : Fin n → Bool) :
    Method (OpRet ℚ) (Option (DecompositionReply ℚ n)) := do
  let dec ← decompose G f s t
  match dec with
  | none => pure none
  | some out =>
    let records ← CMGPrep.greedyPruneM d left (out.records.take (m+2*n))
    pure (some {out with records := records})

def replyWords (r : DecompositionReply ℚ n) : ShortcutRecordsWord.Output :=
  (r.records.map recordWords,1,r.pairs,r.handles,r.skipped,r.pushes,r.pops,r.comparisons)

-- Sketch: Rational casting links the source decomposition
-- to its exact real interpretation and hence to the indexed
-- result. The source greedy scan sees the whole logical
-- list by the proved sparse-length bound. Its pruned real
-- list agrees with the physical numerator representation.
theorem continuation_exact (D F : Nat) (hD : 0 < D) (hF : 0 < F)
    (f : Fin m → Parts) (b : Fin n → Parts) (d : Fin n → ℚ) (left : Fin n → Bool) (wanted : Fin n → Nat)
    (hdiv : ∀ v, G.inflow (flowVal D f) v = sinkVal D b v - sourceVal D b v)
    (hw : ∀ v, (wanted v:ℝ)/F = if left v then (d v:ℝ)/24 else 0) :
    ∃ r, evalRat (pruneContinuation G (decodeCell D ∘ f) (fun v => decodeCell D ((b v).2,0))
        (fun v => decodeCell D ((b v).1,0)) d left) = some (some r) ∧
      ShortcutRecordsWord.output (ShortcutPipeline.reverseOutput (pipelineInput G D F f b wanted)) = replyWords r := by
  let ff := flowVal D f
  let ss := sourceVal D b
  let tt := sinkVal D b
  let rf := decodeCell D ∘ f
  let rs := fun v => decodeCell D ((b v).2,0)
  let rt := fun v => decodeCell D ((b v).1,0)
  let z := ShortcutPipeline.reverseOutput (pipelineInput G D F f b wanted)
  obtain ⟨out,he,hz⟩ := reverse_pipeline_exact G D F hD hF f b wanted hdiv
  have hs : ∀ v, 0 ≤ ss v := by intro v; unfold ss sourceVal; positivity
  have ht : ∀ v, 0 ≤ tt v := by intro v; unfold tt sinkVal; positivity
  obtain ⟨o,ho,hspec⟩ := decomposeIndexed_correct G ff hs ht hdiv
  have heq : o = out := Option.some.inj (ho.symm.trans he)
  subst o
  have hrf : IndexedRep ScalarRep rf ff := fun v => decode_value D (f v)
  have hrs : IndexedRep ScalarRep rs ss := by intro v; unfold rs ss sourceVal ScalarRep; rw [decode_value]; simp [value,raw]
  have hrt : IndexedRep ScalarRep rt tt := by intro v; unfold rt tt sinkVal ScalarRep; rw [decode_value]; simp [value,raw]
  obtain ⟨a,ha,har⟩ := decompose_rat G hrf hrs hrt
  have hreal := decompose_eval G ff hs ht hdiv
  rw [← har,Option.map_map,he] at hreal
  cases a with
  | none => simp at hreal
  | some a =>
    have hdec : a.toReal.interpret=out := Option.some.inj hreal
    have hlen : a.records.length ≤ m+2*n := by
      have hh := congrArg IndexedDecomposition.records hdec
      change (a.records.map BlockFlow.Impl.Shortcut.Record.toReal).map BlockFlow.Impl.Shortcut.Record.arc = out.records at hh
      have hsize := hspec.decomposition.size
      rw [← hh,List.length_map,List.length_map] at hsize
      exact hsize
    let d' (v : Fin n) : ℝ := d v
    obtain ⟨as,has,hcast⟩ := CMGPrep.greedyPruneM_rat (d := d) (e := d') (fun _ => rfl) left a.records
    have hprune := CMGPrep.greedyPruneM_eval d' left (a.records.map BlockFlow.Impl.Shortcut.Record.toReal)
    change as.map BlockFlow.Impl.Shortcut.Record.toReal = _ at hcast
    rw [← hcast] at hprune
    have hobs := congrArg IndexedDecomposition.records hdec
    change (a.records.map BlockFlow.Impl.Shortcut.Record.toReal).map BlockFlow.Impl.Shortcut.Record.arc=out.records at hobs
    rw [hobs] at hprune
    let r := { a with records := as }
    have hrecords : as.map (fun a => a.toReal.arc) = greedyPrune (fun v => (wanted v:ℝ)/F) out.records := by
      rw [List.map_map] at hprune
      have hfun : (fun v => (wanted v:ℝ)/F) = fun v => if left v then d' v / 24 else 0 := funext hw
      rw [hfun]; exact hprune
    have hrec := records_output_eq hz as hrecords
    refine ⟨r,?_,?_⟩
    · unfold pruneContinuation
      rw [evalRat_bind,ha,Option.bind_some]
      change evalRat (CMGPrep.greedyPruneM d left (a.records.take (m+2*n)) >>= fun records => pure (some {a with records := records})) = _
      rw [List.take_of_length_le hlen,evalRat_bind,has]
      rfl
    · apply Prod.ext hrec
      change z.2.2.2 = (1,r.pairs,r.handles,r.skipped,r.pushes,r.pops,r.comparisons)
      rw [hz.counters,← hdec]
      rfl

end BlockFlow.Impl.Shortcut.StoreWords
