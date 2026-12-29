import BlockFlow.Gen.Shortcut.Store.Pair
import BlockFlow.Gen.Shortcut.LocalContract

/-!
# Indexed elimination of a single vertex

The degree counter supplies a finite loop bound. Each pairing step
strictly decreases it, so the loop ends with the vertex isolated.
The counted pairings, stale stack entries and newly allocated handles
certify the structural work of the loop. Endpoint notifications are
reported as a list of length twice the number of pairs.
-/

namespace BlockFlow.Gen.Shortcut.ArcStore

open Engine

variable {V : Type*} [DecidableEq V]

/-- A complete elimination and its structural work counters. -/
structure LocalRunResult (V : Type*) where
  store : ArcStore V
  pairs : ℕ
  skipped : ℕ
  touched : List V

/-- Execute a bounded loop of live-incidence pairings. -/
noncomputable def runLocalFuel (v : V) (s : ArcStore V) (fuel : ℕ) : Option (LocalRunResult V) :=
  if s.degrees v = 0 then some ⟨s, 0, 0, []⟩
  else match fuel with
    | 0 => none
    | k + 1 => do
      let pair ← pairStep s v
      let rest ← runLocalFuel v pair.store k
      pure ⟨rest.store, 1 + rest.pairs, pair.skipped + rest.skipped, pair.touched ++ rest.touched⟩

/-- Eliminate a balanced vertex, using its live degree as the loop bound. -/
noncomputable def runLocal (s : ArcStore V) (v : V) : Option (LocalRunResult V) :=
  runLocalFuel v s (s.degrees v)

variable [Fintype V]

/-- Representation refinement and resource accounting of the indexed loop. -/
structure LocalRunSpec (s : ArcStore V) (v : V) (r : LocalRunResult V) : Prop where
  valid : r.store.Valid
  complete : LocalElimination v s.view r.store.view r.pairs
  fresh_le : r.store.slots.next ≤ s.slots.next + 2 * r.pairs
  stale_budget : r.store.adjSize + r.skipped ≤ s.adjSize + 4 * r.pairs
  touched_length : r.touched.length = 2 * r.pairs
  degree_other : ∀ w, w ≠ v → w ∉ r.touched → r.store.degrees w = s.degrees w

-- Sketch: At positive degree a balanced vertex has an indexed pair.
-- Its successor degree is strictly smaller and the successor arc list stays
-- balanced and valid. Combine the recursive path and structural counters
-- with the pair step's accounting. At zero degree all counters are zero.
theorem runLocalFuel_correct (v : V) (s : ArcStore V) (fuel : ℕ) (hs : s.Valid)
    (hv : ∀ a ∈ s.view, a.Valid) (hb : balance s.view v = 0) (hf : s.degrees v ≤ fuel) :
    ∃ r, runLocalFuel v s fuel = some r ∧ LocalRunSpec s v r := by
  induction fuel generalizing s with
  | zero =>
    have hz : s.degrees v = 0 := by omega
    exact ⟨⟨s, 0, 0, []⟩, by simp [runLocalFuel, hz],
      hs, ⟨.nil _, (hs.degrees_eq v).symm.trans hz⟩, by simp, by simp, rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    by_cases hz : s.degrees v = 0
    · exact ⟨⟨s, 0, 0, []⟩, by simp [runLocalFuel, hz],
        hs, ⟨.nil _, (hs.degrees_eq v).symm.trans hz⟩, by simp, by simp, rfl, fun _ _ _ => rfl⟩
    obtain ⟨p, hp, hps, hstep, hpf, hpt, hpo⟩ :=
      pairStep_correct hs hv hb (Nat.pos_of_ne_zero hz)
    obtain ⟨lp, hview⟩ := hstep
    have hd : p.store.degrees v < s.degrees v := by
      rw [hps.degrees_eq, hs.degrees_eq, hview]
      exact lp.next_degree_lt
    have hv' : ∀ a ∈ p.store.view, a.Valid := hview ▸ lp.next_valid hv
    have hb' : balance p.store.view v = 0 := hview ▸ (lp.next_balance v).trans hb
    obtain ⟨r, hr, hc⟩ := ih p.store hps hv' hb' (by omega)
    let out : LocalRunResult V :=
      ⟨r.store, 1 + r.pairs, p.skipped + r.skipped, p.touched ++ r.touched⟩
    refine ⟨out, ?_, hc.valid, ⟨.cons ⟨lp, hview⟩ hc.complete.path, hc.complete.isolated⟩,
      ?_, ?_, ?_, ?_⟩
    · simp [runLocalFuel, hz, hp, hr, out]
    · have h := hc.fresh_le
      change r.store.slots.next ≤ s.slots.next + 2 * (1 + r.pairs)
      omega
    · have h₁ := pairStep_stale_budget hp
      have h₂ := hc.stale_budget
      change r.store.adjSize + (p.skipped + r.skipped) ≤ s.adjSize + 4 * (1 + r.pairs)
      omega
    · change (p.touched ++ r.touched).length = 2 * (1 + r.pairs)
      rw [List.length_append, hpt, hc.touched_length]
      omega
    · intro w hw hn
      have hn' : w ∉ p.touched ∧ w ∉ r.touched := by simpa [out] using hn
      exact (hc.degree_other w hw hn'.2).trans (hpo w hw hn'.1)

-- Sketch: The initial fuel is exactly the degree used by the preceding lemma.
theorem runLocal_correct (s : ArcStore V) (v : V) (hs : s.Valid)
    (hv : ∀ a ∈ s.view, a.Valid) (hb : balance s.view v = 0) :
    ∃ r, runLocal s v = some r ∧ LocalRunSpec s v r :=
  runLocalFuel_correct v s _ hs hv hb le_rfl

end BlockFlow.Gen.Shortcut.ArcStore
