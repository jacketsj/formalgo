import BlockFlow.Impl.Shortcut.RationalEmbedBound
import BlockFlow.Impl.Shortcut.Decompose

/-!
# Width of the complete sparse matching decomposition

Each input edge and terminal amount has one shared grid and magnitude
bound. The actual embedding, minimum-degree shortcut elimination and
final slot scan all retain that same bound. No denominator or
magnitude growth depends on the number of surgery operations.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Shortcut

variable {n m D M d l : ℕ}

-- Sketch: Embed the common-grid input, preserve the bound through
-- the global run, and project only checked live records.
theorem decompose_bounded (G : Digraph n m) (f : Fin m → ℚ) (s t : Fin n → ℚ)
    (hf : ∀ e, GridBound D M (f e)) (hs : ∀ v, GridBound D M (s v))
    (ht : ∀ v, GridBound D M (t v)) :
    RatPost (decompose G f s t) (fun out => ∀ u, out = some u →
      ∀ a ∈ u.records, a.Bounded D M) := by
  unfold decompose
  refine (initialRecords_bounded G f s t hf hs ht).bind fun es he => ?_
  refine (GlobalState.run_bounded (terminalIndex n) (TerminalVertex.originalList n) es he).bind
    fun out hout => RatPost.pure ?_
  cases out with
  | none => simp
  | some r =>
    intro u hu
    obtain rfl := Option.some.inj hu
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (hout r rfl).records b hb

-- Sketch: The input embedding uses the common width. The global
-- pairing trace keeps the same bound after every local surgery,
-- and final record collection involves no scalar requests.
theorem decompose_trace (G : Digraph n m) (f : Fin m → ℚ) (s t : Fin n → ℚ)
    (hf : ∀ e, GridBound D M (f e)) (hs : ∀ v, GridBound D M (s v))
    (ht : ∀ v, GridBound D M (t v)) (hD : 0 < D) (hd : D ≤ 2 ^ d) (hm : M ≤ 2 ^ l) :
    RatWidthTrace (d+l+1) (decompose G f s t) := by
  unfold decompose
  have hF := initialRecords_trace G f s t (fun e => (hf e).width hD hd hm)
    (fun v => (hs v).width hD hd hm) (fun v => (ht v).width hD hd hm)
    ((GridBound.zero D M).width hD hd hm)
  refine hF.bind (initialRecords_bounded G f s t hf hs ht) fun es he => ?_
  exact (GlobalState.run_trace (terminalIndex n) (TerminalVertex.originalList n) es
    he hD hd hm).bind (post := fun _ => True) (fun _ _ => trivial) fun _ _ => RatTrace.pure _

end BlockFlow.Impl.Shortcut
