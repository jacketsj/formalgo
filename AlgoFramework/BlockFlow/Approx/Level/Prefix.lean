import BlockFlow.Approx.Level.Result
import Engine.Duration

/-!
# L10: appending a partition to a hierarchy

LRW §5.1, Claim 5.2. A prefix remembers exactly how many labels
are in use. The next partition may depend on all earlier ones.
The transition relation requires the new level's two certificates.
-/

namespace BlockFlow.Approx.Level

open Engine

variable {n m : ℕ}

/-- Only entries of index less than length have been committed. -/
structure Prefix (n : ℕ) where
  length : ℕ
  labels : ℕ → Fin n → ℕ

namespace Prefix

/-- Level zero consists of the singleton cells. -/
def start (n : ℕ) : Prefix n := ⟨1, fun _ v => v.val⟩

/-- The partition just below the new level. -/
def top (s : Prefix n) : Fin n → ℕ := s.labels (s.length - 1)

/-- Extend the prefix, preserving all earlier labels. -/
def push (s : Prefix n) (Q : Fin n → ℕ) : Prefix n :=
  ⟨s.length + 1, Function.update s.labels s.length Q⟩

variable (G : Digraph n m) (c : Fin m → ℝ)

/-- Invariant of a valid prefix at uniform congestion budgets. -/
def Valid (α β : ℝ) (s : Prefix n) : Prop := Hyp G c s.labels s.length α β

variable {G c} {α β : ℝ}

-- Sketch: All adjacent-level obligations are empty on the starting prefix.
theorem valid_start (ha : 1 ≤ α) (hb : 1 ≤ β) : Valid G c α β (start n) := by
  exact ⟨ha, hb, Nat.zero_lt_one, Fin.val_injective, fun i hi => by simp [start] at hi,
    fun i hi => by simp [start] at hi⟩

-- Sketch: An adjacent pair of levels is either unchanged or precisely
-- the pair certified by the successful call on the old prefix.
theorem Valid.push {s : Prefix n} {Q : Fin n → ℕ} (h : Valid G c α β s)
    (hs : Success G c s.top Q α β) : Valid G c α β (s.push Q) := by
  have hpos := h.pos_L
  have hpair (i : ℕ) (hi : i + 1 < (s.push Q).length) :
      Success G c ((s.push Q).labels i) ((s.push Q).labels (i + 1)) α β := by
    change i + 1 < s.length + 1 at hi
    simp only [Prefix.push, Function.update_of_ne (show i ≠ s.length by omega)]
    by_cases he : i + 1 = s.length
    · rw [he, Function.update_self]
      simpa only [top, ← he, Nat.add_sub_cancel] using hs
    · rw [Function.update_of_ne he]
      exact ⟨h.mixing i (by omega), h.routing i (by omega)⟩
  refine ⟨h.one_le_α, h.one_le_β, Nat.succ_pos _, ?_, fun i hi => (hpair i hi).mixing,
    fun i hi => (hpair i hi).routing⟩
  simpa only [Prefix.push, Function.update_of_ne hpos.ne] using h.singletons

end Prefix

variable (G : Digraph n m) (c : Fin m → ℝ) (α β : ℝ) (L : ℕ)

/-- A transition appends one successful partition to an unfinished prefix. -/
def hierarchy : Dynamics (Prefix n) (ℕ → Fin n → ℕ) where
  step s t := s.length < L ∧ ∃ Q, Success G c s.top Q α β ∧ t = s.push Q
  returns s P := s.length = L ∧ P = s.labels

-- Sketch: Each transition consumes one of the remaining slots.
theorem hierarchy_duration : (hierarchy G c α β L).Duration (fun s => L - s.length) := by
  apply Dynamics.byRank
  rintro s t ⟨h, Q, _, rfl⟩
  simp only [Prefix.push]
  omega

-- Sketch: Transport prefix validity along the transition path.
theorem hierarchy_correct : (hierarchy G c α β L).Correct
    (fun s P => Prefix.Valid G c α β s → Hyp G c P L α β) := by
  refine Dynamics.byInvariant _ _
    (fun s t => Prefix.Valid G c α β s → Prefix.Valid G c α β t) ?_ ?_ ?_
  · intro s
    exact id
  · rintro i s t h ⟨_, Q, hQ, rfl⟩ hi
    exact (h hi).push hQ
  · rintro i s P h ⟨hl, rfl⟩ hi
    rw [← hl]
    exact h hi

end BlockFlow.Approx.Level
