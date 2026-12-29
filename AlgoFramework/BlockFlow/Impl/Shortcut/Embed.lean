import BlockFlow.Impl.Shortcut.Collect
import BlockFlow.Impl.Shortcut.Record
import BlockFlow.Gen.Shortcut.Store.Decompose

/-!
# Opaque signed-flow embedding

Orient a signed original edge according to its sign, discard loops
and zero weights, and emit positive source and sink copy arcs.
Each original edge performs at most two scalar asks and each terminal
at most one. The resulting record list has length at most m+2n for
all replies, and the terminal-copy index has three cells per original
vertex.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {A : Type} {n m : ℕ}

/-- Dense address of the three distinct copies of an original vertex. -/
def terminalIndex (n : ℕ) : TerminalVertex n ↪ Fin (3 * n) where
  toFun
    | .inner v => ⟨v.val, by omega⟩
    | .source v => ⟨n + v.val, by omega⟩
    | .sink v => ⟨2 * n + v.val, by omega⟩
  inj' := by
    intro a b h
    have hv := congrArg Fin.val h
    cases a <;> cases b <;> simp at hv
    all_goals first
      | congr 1
        exact Fin.ext (by omega)
      | omega

/-- Emit an arc of positive weight between specified distinct endpoints. -/
def positiveEmit {V : Type} (zero amount : A) (u v : V) :
    Method (OpRet A) (Option (Record A V)) := do
  let nonpos : Bool ← Method.ask (R := OpRet A) (.le amount zero)
  pure (if nonpos then none else some ⟨u, v, amount⟩)

/-- Emit one oriented nonloop edge of nonzero signed weight. -/
def edgeEmit (G : Digraph n m) (f : Fin m → A) (zero : A) (e : Fin m) :
    Method (OpRet A) (Option (Record A (TerminalVertex n))) :=
  if G.tail e = G.head e then pure none
  else do
    let nonneg : Bool ← Method.ask (R := OpRet A) (.le zero (f e))
    if nonneg then positiveEmit zero (f e) (.inner (G.tail e)) (.inner (G.head e))
    else
      let amount ← Method.ask (R := OpRet A) (.sub zero (f e))
      pure (some ⟨.inner (G.head e), .inner (G.tail e), amount⟩)

/-- Emit a positive supply arc from the dedicated source copy. -/
def sourceEmit (s : Fin n → A) (zero : A) (v : Fin n) :
    Method (OpRet A) (Option (Record A (TerminalVertex n))) :=
  positiveEmit zero (s v) (.source v) (.inner v)

/-- Emit a positive absorption arc to the dedicated sink copy. -/
def sinkEmit (t : Fin n → A) (zero : A) (v : Fin n) :
    Method (OpRet A) (Option (Record A (TerminalVertex n))) :=
  positiveEmit zero (t v) (.inner v) (.sink v)

/-- Construct the cleaned initial sparse record list in three scans. -/
def initialRecords (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    Method (OpRet A) (List (Record A (TerminalVertex n))) := do
  let zero ← Method.ask (R := OpRet A) (.const 0)
  let edges ← collectM (edgeEmit G f zero) (List.finRange m)
  let sources ← collectM (sourceEmit s zero) (List.finRange n)
  let sinks ← collectM (sinkEmit t zero) (List.finRange n)
  pure (edges ++ sources ++ sinks)

-- Sketch: One comparison selects the positive terminal amount.
theorem positiveEmit_within {V : Type} (zero amount : A) (u v : V) (hCost : ℕ) :
    (positiveEmit zero amount u v).Within (opFee hCost) 1 :=
  fun _ => Nat.le_refl _

-- Sketch: A nonloop uses one sign comparison, then either a zero test
-- or one sign-reversing subtraction.
theorem edgeEmit_within (G : Digraph n m) (f : Fin m → A) (zero : A)
    (e : Fin m) (hCost : ℕ) : (edgeEmit G f zero e).Within (opFee hCost) 2 := by
  unfold edgeEmit
  split
  · exact Method.within_pure _ _
  · intro sign
    cases sign
    · exact fun _ => Nat.le_refl _
    · exact fun _ => Nat.le_refl _

-- Sketch: The first constant is shared by all three traversals. The
-- two vertex traversals pay one request per input, and the edge
-- traversal pays two per input.
theorem initialRecords_within (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) (hCost : ℕ) :
    (initialRecords G f s t).Within (opFee hCost) (1 + 2 * m + 2 * n) := by
  have he (zero : A) : (collectM (edgeEmit G f zero) (List.finRange m)).Within (opFee hCost) (2 * m) := by
    simpa [Nat.mul_comm] using collectM_within (edgeEmit G f zero) (List.finRange m) 2 hCost
      (fun e => edgeEmit_within G f zero e hCost)
  have hs (zero : A) : (collectM (sourceEmit s zero) (List.finRange n)).Within (opFee hCost) n := by
    simpa [sourceEmit] using collectM_within (sourceEmit s zero) (List.finRange n) 1 hCost
      (fun v => positiveEmit_within zero (s v) (.source v : TerminalVertex n) (.inner v) hCost)
  have ht (zero : A) : (collectM (sinkEmit t zero) (List.finRange n)).Within (opFee hCost) n := by
    simpa [sinkEmit] using collectM_within (sinkEmit t zero) (List.finRange n) 1 hCost
      (fun v => positiveEmit_within zero (t v) (.inner v : TerminalVertex n) (.sink v) hCost)
  unfold initialRecords
  refine ((Method.within_ask _ _).bind (m := 2 * m + (n + n)) ?_).mono (by simp [opFee]; omega)
  intro zero
  exact (he zero).bind (fun _ => (hs zero).bind (fun _ =>
    (ht zero).bind (m := 0) fun _ => Method.within_pure _ _))

-- Sketch: Every input yields at most one record, so concatenate the three
-- actual output-length bounds. No scalar reply can exceed the envelope.
theorem initialRecords_size (G : Digraph n m) (f : Fin m → A) (s t : Fin n → A) :
    (initialRecords G f s t).Ensures (fun es => es.length ≤ m + 2 * n) := by
  unfold initialRecords
  simp only [Method.ensures_bind]
  apply Method.any_reply
  intro zero
  refine (collectM_size (edgeEmit G f zero) (List.finRange m)).weaken ?_
  intro edges he
  refine (collectM_size (sourceEmit s zero) (List.finRange n)).weaken ?_
  intro sources hs
  refine (collectM_size (sinkEmit t zero) (List.finRange n)).weaken ?_
  intro sinks ht
  simp only [List.length_finRange] at he hs ht
  change (edges ++ sources ++ sinks).length ≤ _
  simp only [List.length_append]
  omega

end BlockFlow.Impl.Shortcut
