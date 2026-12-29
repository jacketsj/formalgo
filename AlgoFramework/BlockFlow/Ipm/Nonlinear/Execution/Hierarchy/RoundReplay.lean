import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.ProjectionCoarse
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Records
import BlockFlow.Impl.CMGGame.RoundedRound

/-!
# Local exact-round replay after arbitrary fair data

Keep a magnitude invariant on actual retained records. The
comparison round produces the same selected cut as the reference
floor, and all subsequent operations are the same. Even an
uncertified fair reply preserves the record magnitude invariant
when exact scalar operations are supplied.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen.Shortcut
open BlockFlow.Impl.CMGGame BlockFlow.Impl.Shortcut
open BlockFlow.Impl.CMGPrep BlockFlow.Impl.Projection

variable {n m : ℕ}

/-- All stored endpoint records have nonnegative bounded weights. -/
def RecordRange (M : ℝ) (s : State ℝ n m) : Prop :=
  ∀ r ∈ s.history, ∀ a ∈ r.records, 0 ≤ a.amount ∧ a.amount ≤ M

-- Sketch: No initial records exist.
theorem recordRange_initial (M : ℝ) : RecordRange M (State.initial ℝ n m) := by
  simp [RecordRange,State.initial]

-- Sketch: Old records are retained and the newly appended records
-- are a truncation of the supplied bounded list.
theorem RecordRange.advance {M : ℝ} {s : State ℝ n m} (hs : RecordRange M s)
    (blocked : Fin n → Bool) (r : DecompositionReply ℝ n)
    (hr : ∀ a ∈ r.records, 0 ≤ a.amount ∧ a.amount ≤ M) :
    RecordRange M (s.advance blocked r) := by
  intro r' h a ha
  change r' ∈ s.history ++ [capRecords m r] at h
  rcases List.mem_append.mp h with h | h
  · exact hs r' h a ha
  · obtain rfl := List.mem_singleton.mp h
    exact hr a (List.mem_of_mem_take ha)

-- Sketch: The list conversion retains the same record amounts
-- and the state's public record count. Use the coarse symmetric
-- row estimate and sign initialization to apply the range theorem.
theorem replayHistory_roundM {M : ℝ} (b D : ℕ) (s : State ℝ n m)
    (d : Fin n → ℝ) (σ : Fin n → Bool) (hD : 0 < D) (hM : 0 ≤ M)
    (hs : RecordRange M s) (hd : ∀ u, 1 ≤ d u)
    (hb : (D:ℝ)*(2+2*((m+2*n:ℕ):ℝ)*M)^s.count ≤ 2^b) :
    evalExact (normalizedReplayM (roundM b D) d s.replayHistory σ) =
      evalExact (normalizedReplayM (fun x => pure (gridFloorReal D x)) d s.replayHistory σ) := by
  rw [normalizedReplayM_eval,normalizedReplayM_eval]
  apply replay_roundM_coarse b D d _ _ 1 (2*((m+2*n:ℕ):ℝ)*M) hD hd
    (by positivity) le_rfl
  · intro es he
    obtain ⟨r,hr,heq⟩ := List.mem_map.mp he
    have hlen := s.replayHistory_bounded r hr
    obtain ⟨out,hout,rfl⟩ := List.mem_map.mp hr
    subst es
    have hA (a : Arc (Fin n)) (ha : a ∈ (out.records.map (fun a : Record ℝ (Fin n) =>
        (⟨a.tail,a.head,a.amount⟩ : Edge ℝ n))).map Edge.arc) : 0 ≤ a.amount ∧ a.amount ≤ M := by
      obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
      obtain ⟨a'',ha'',rfl⟩ := List.mem_map.mp ha'
      exact hs out hout a'' ha''
    refine ⟨symMass_nonneg (fun a ha => (hA a ha).1), fun u => ?_⟩
    refine (symMass_le_length _ M hM (fun a ha => (hA a ha).2) u).trans ?_
    simp only [List.length_map]
    have hR : out.records.length ≤ m+2*n := by simpa using hlen
    gcongr
  · intro u
    cases σ u <;> simp [sgn]
  · simpa [s.replayHistory_length] using hb

-- Sketch: Substitute the identical replay vector into the exact
-- scalar cut selector; all the subsequent arithmetic is identical.
theorem roundedRoundM_roundM (G : Digraph n m) (c : Fin m → ℝ)
    (parent : Fin n → Bool) (φ ε : ℝ) (p : Prepared ℝ n) (call : FairCall ℝ n m)
    (s : State ℝ n m) (σ : Fin n → Bool) (b D : ℕ) (M : ℝ)
    (hD : 0 < D) (hM : 0 ≤ M) (hs : RecordRange M s)
    (hd : ∀ u, 1 ≤ p.weights.padded u)
    (hb : (D:ℝ)*(2+2*((m+2*n:ℕ):ℝ)*M)^s.count ≤ 2^b) :
    evalExact (roundedRoundM G c parent φ ε (roundM b D) p call s σ) =
      evalExact (roundedRoundM G c parent φ ε (fun x => pure (gridFloorReal D x)) p call s σ) := by
  unfold roundedRoundM roundedSelectM
  simp only [evalExact_bind]
  rw [replayHistory_roundM b D s _ σ hD hM hs hd hb]

-- Sketch: On either cut or matching failure there is no next
-- state. On success the raw matching bound and capped append
-- preserve the invariant, regardless of the chosen fair answer.
theorem roundedRoundM_recordRange (G : Digraph n m) (c : Fin m → ℝ)
    (parent : Fin n → Bool) (φ ε : ℝ) (p : Prepared ℝ n) (call : FairCall ℝ n m)
    (s : State ℝ n m) (σ : Fin n → Bool) (round : ℝ → Method (OpRet ℝ) ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hs : RecordRange M s)
    (hd : ∀ u, 0 ≤ p.weights.actual u ∧ p.weights.actual u ≤ M) :
    ∀ t, evalExact (roundedRoundM G c parent φ ε round p call s σ) = some t → RecordRange M t := by
  intro t ht
  unfold roundedRoundM at ht
  simp only [evalExact_bind] at ht
  split at ht
  · simp at ht
  next f hf =>
    simp only [evalExact_bind,evalExact_pure] at ht
    let res :=  evalExact (greedyMatchingM G φ f.f (f.blocked parent)
      (survivingLeft (activeBit p parent s.removedBit)
        (Method.readVector (RowMarks.paint true
          (evalExact (roundedSelectM round p s σ (activeList p parent s.removedBit))).right
          (Vector.replicate n false))) (f.blocked parent)) p.weights.actual)
    cases hr : res with
    | none =>
      change res.map (s.advance (f.blocked parent)) = some t at ht
      simp [hr] at ht
    | some r =>
      change res.map (s.advance (f.blocked parent)) = some t at ht
      simp [hr] at ht
      subst t
      exact hs.advance _ r (greedyMatchingM_abs G φ f.f _ _ p.weights.actual M hM hd r hr)

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
