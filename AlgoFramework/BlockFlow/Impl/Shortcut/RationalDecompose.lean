import BlockFlow.Impl.Shortcut.RationalGlobal
import BlockFlow.Impl.Shortcut.RationalEmbed
import BlockFlow.Impl.Shortcut.Decompose

/-!
# Rational sparse endpoint decomposition

The initial embedding and global elimination follow the same
structural path under casting. The final allocated-range scan
retains corresponding endpoint records and the original counters.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {n m : ℕ}

/-- Cast scalar record weights, preserving all operation counters. -/
def DecompositionReply.toReal (r : DecompositionReply ℚ n) : DecompositionReply ℝ n :=
  ⟨r.records.map Record.toReal, r.pairs, r.handles, r.skipped, r.pushes, r.pops, r.comparisons⟩

-- Sketch: Extraction has the same allocated range and live reads.
-- Terminal-position projection leaves the amount unchanged in either order.
theorem ofState_toReal (s : GlobalState ℚ (TerminalVertex n) (3*n)) :
    (ofState s).toReal = ofState s.toReal := by
  unfold ofState DecompositionReply.toReal GlobalState.toReal
  simp only [Store.records_toReal, List.map_map]
  rw [show s.store.toReal.slots.size = s.store.slots.size from Array.size_map]
  rfl

-- Sketch: Link embedding and bounded global execution on the
-- related initial records, then map the related store observation.
theorem decompose_rat (G : Digraph n m) {f : Fin m → ℚ} {g : Fin m → ℝ}
    (hf : IndexedRep ScalarRep f g) {s t : Fin n → ℚ} {s' t' : Fin n → ℝ}
    (hs : IndexedRep ScalarRep s s') (ht : IndexedRep ScalarRep t t') :
    RatLink (fun a b => a.map DecompositionReply.toReal = b)
      (decompose G f s t) (decompose G g s' t') := by
  unfold decompose
  refine (initialRecords_rat G hf hs ht).bind fun a b hab => ?_
  change a.map Record.toReal = b at hab
  subst b
  refine (GlobalState.run_rat (terminalIndex n) (TerminalVertex.originalList n) a).bind fun r r' hr => ?_
  change r.map GlobalState.toReal = r' at hr
  subst r'
  apply RatLink.pure
  cases r with
  | none => rfl
  | some s => simpa [Option.map_some] using ofState_toReal s

end BlockFlow.Impl.Shortcut
