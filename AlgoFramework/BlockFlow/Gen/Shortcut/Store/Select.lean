import BlockFlow.Gen.Shortcut.Store.LocalRun
import Engine.HeapWork

/-!
# Lazy minimum-degree selection

A queue entry is a vertex and a snapshot of its live incidence count.
Entries become stale when the degree changes or the vertex is eliminated.
Selection repeatedly pops until the snapshot agrees with the current
indexed cells. Every remaining vertex has a current snapshot, which
certifies the chosen vertex's minimum degree. The loop uses a maintained
queue length as fuel and returns exact pop and comparison counters.
-/

namespace BlockFlow.Gen.Shortcut

open Engine.Priority

variable {V : Type*}

abbrev Snapshot (V : Type*) := V × ℕ

abbrev snapshotKey (s : Snapshot V) : ℕ := s.2

variable {Q : Queue (Snapshot V) snapshotKey} (M : Worklist.Meter Q)

/-- A current-degree snapshot of every active vertex exists in the queue. -/
def SnapshotCover (active : V → Bool) (degrees : V → ℕ) (q : Q.Rep) : Prop :=
  ∀ v, active v = true → (v, degrees v) ∈ Q.contents q

/-- The live minimum and the queue after discarding popped entries. -/
structure SelectResult (Q : Queue (Snapshot V) snapshotKey) where
  vertex : V
  queue : Q.Rep
  pops : ℕ
  charge : ℕ

/-- Pop stale entries until a live minimum appears. Fuel bounds pop calls. -/
def takeLiveFuel (active : V → Bool) (degrees : V → ℕ) :
    ℕ → Q.Rep → Option (SelectResult Q)
  | 0, _ => none
  | k + 1, q => do
    let (snap, rest, cost) ← M.pop q
    if active snap.1 && decide (snap.2 = degrees snap.1) then
      pure ⟨snap.1, rest, 1, cost⟩
    else
      let r ← takeLiveFuel active degrees k rest
      pure ⟨r.vertex, r.queue, r.pops + 1, r.charge + cost⟩

/-- The selection's minimum, remaining snapshot cover, and structural budget. -/
structure SelectSpec (active : V → Bool) (degrees : V → ℕ) (q : Q.Rep)
    (r : SelectResult Q) : Prop where
  live : active r.vertex = true
  minimum : ∀ w, active w = true → degrees r.vertex ≤ degrees w
  valid : Q.Valid r.queue
  cover : ∀ w, active w = true → w ≠ r.vertex → (w, degrees w) ∈ Q.contents r.queue
  length_pops : (Q.contents r.queue).length + r.pops = (Q.contents q).length
  pops_pos : 0 < r.pops

-- Sketch: Pop removes exactly one occurrence. Therefore a current snapshot
-- survives if it differs from the popped one. This fact applies to all active
-- vertices on a stale pop, and to every other active vertex on a live pop.
theorem snapshot_survives {q rest : Q.Rep} {x y : Snapshot V}
    (h : (Q.contents q).Perm (x :: Q.contents rest))
    (hy : y ∈ Q.contents q) (hne : y ≠ x) : y ∈ Q.contents rest :=
  (List.mem_cons.mp (h.mem_iff.mp hy)).resolve_left hne

-- Sketch: Induct on the supplied queue-length bound. A current snapshot
-- ensures that the queue cannot be empty. A live pop is minimal by the queue
-- contract. A stale pop keeps every current snapshot and strictly reduces
-- the queue length. Combine the recursive pop and comparison counters.
theorem takeLiveFuel_correct (active : V → Bool) (degrees : V → ℕ) (fuel : ℕ) (q : Q.Rep)
    (hq : Q.Valid q) (hcover : SnapshotCover (Q := Q) active degrees q)
    (hne : ∃ v, active v = true) (hf : (Q.contents q).length ≤ fuel)
    (cap unit : ℕ) (hcap : (Q.contents q).length ≤ cap)
    (hcost : ∀ {q x rest c}, Q.Valid q → (Q.contents q).length ≤ cap →
      M.pop q = some (x, rest, c) → c ≤ unit) :
    ∃ r, takeLiveFuel M active degrees fuel q = some r ∧
      SelectSpec active degrees q r ∧ r.charge ≤ unit * r.pops := by
  induction fuel generalizing q with
  | zero =>
    obtain ⟨v, hv⟩ := hne
    have h := hcover v hv
    have hnil : Q.contents q = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil] at h
  | succ k ih =>
    cases hp : M.pop q with
    | none =>
      obtain ⟨v, hv⟩ := hne
      have hm := hcover v hv
      have he : Q.pop q = none := (M.pop_eq q).symm.trans (by simp [hp])
      rw [Q.pop_none hq he] at hm
      simp at hm
    | some p =>
      obtain ⟨⟨v, d⟩, rest, cost⟩ := p
      have he : Q.pop q = some ((v, d), rest) := (M.pop_eq q).symm.trans (by simp [hp])
      obtain ⟨hr, hperm, hmin⟩ := Q.pop_some hq he
      have hlen := hperm.length_eq
      simp only [List.length_cons] at hlen
      have hc := hcost hq hcap hp
      by_cases hl : active v = true ∧ d = degrees v
      · let r : SelectResult Q := ⟨v, rest, 1, cost⟩
        refine ⟨r, by simp [takeLiveFuel, hp, hl.1, hl.2, r], ?_, by simpa [r] using hc⟩
        refine ⟨hl.1, ?_, hr, ?_, by simpa [r] using hlen.symm, by simp [r]⟩
        · intro w hw
          have hm := hmin (w, degrees w) (hcover w hw)
          exact hl.2 ▸ hm
        · intro w hw hn
          apply snapshot_survives hperm (hcover w hw)
          exact fun h => hn (congrArg Prod.fst h)
      · have hcover' : SnapshotCover (Q := Q) active degrees rest := by
          intro w hw
          apply snapshot_survives hperm (hcover w hw)
          intro h
          have hv : w = v := congrArg Prod.fst h
          subst w
          exact hl ⟨hw, (congrArg Prod.snd h).symm⟩
        obtain ⟨r, hre, hs, hrc⟩ := ih rest hr hcover' (by omega) (by omega)
        let out : SelectResult Q := ⟨r.vertex, r.queue, r.pops + 1, r.charge + cost⟩
        refine ⟨out, by simp [takeLiveFuel, hp, hl, hre, out], ?_, ?_⟩
        · refine ⟨hs.live, hs.minimum, hs.valid, hs.cover, ?_, by simp [out]⟩
          have h := hs.length_pops
          change (Q.contents r.queue).length + (r.pops + 1) = (Q.contents q).length
          omega
        · change r.charge + cost ≤ unit * (r.pops + 1)
          rw [Nat.mul_succ]
          omega

end BlockFlow.Gen.Shortcut
