import Engine.Library.ArgBest
import Engine.Sweep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

namespace Engine.Priority

open scoped BigOperators

variable {α β : Type*}

/-- An inactive item has zero priority; an active item has positive priority. -/
def priority (live : β → Prop) [DecidablePred live] (h : β → Nat) (v : β) : Nat :=
  if live v then h v + 1 else 0

def winner (xs : List α) (item : α → β) (seed : β)
    (live : β → Prop) [DecidablePred live] (h : β → Nat) : β :=
  Engine.Extremum.best xs item (priority live h) seed

def peak (xs : List α) (item : α → β) (seed : β)
    (live : β → Prop) [DecidablePred live] (h : β → Nat) : Nat :=
  priority live h (winner xs item seed live h)

variable {live : β → Prop} [DecidablePred live] {h : β → Nat}

theorem priority_pos_iff (v : β) : 0 < priority live h v ↔ live v := by
  by_cases hv : live v <;> simp [priority, hv]

theorem priority_eq_zero_iff (v : β) : priority live h v = 0 ↔ ¬ live v := by
  by_cases hv : live v <;> simp [priority, hv]

variable (xs : List α) (item : α → β) (seed : β)
variable (live : β → Prop) [DecidablePred live] (h : β → Nat)

theorem le_peak
    (coverage : ∀ v, live v → ∃ a ∈ xs, item a = v) (v : β) :
    priority live h v ≤ peak xs item seed live h := by
  by_cases hv : live v
  · obtain ⟨a, ha, rfl⟩ := coverage v hv
    exact Engine.Extremum.le_best item (priority live h) seed ha
  · simp [priority, hv]

theorem peak_zero_iff
    (coverage : ∀ v, live v → ∃ a ∈ xs, item a = v) :
    peak xs item seed live h = 0 ↔ ∀ v, ¬ live v := by
  constructor
  · intro hp v hv
    have hl := le_peak xs item seed live h coverage v
    have hpos : 0 < priority live h v := (priority_pos_iff v).2 hv
    omega
  · intro hn
    exact (priority_eq_zero_iff _).2 (hn _)

theorem peak_le (H : Nat) (bound : ∀ v, h v ≤ H) :
    peak xs item seed live h ≤ H + 1 := by
  unfold peak priority
  split
  · have hw := bound (winner xs item seed live h)
    omega
  · omega

/-- Increasing heights increases their sum and bounds the change in the peak
by the change in that sum. Equality of the sums forces equality of heights. -/
theorem monotone_drift [Fintype β] [DecidableEq β]
    (k : β → Nat) (hk : ∀ v, h v ≤ k v) :
    (∑ v, h v) ≤ (∑ v, k v) ∧
    peak xs item seed live k + (∑ v, h v) ≤
      peak xs item seed live h + (∑ v, k v) ∧
    ((∑ v, h v) = (∑ v, k v) → h = k) := by
  have hs : (∑ v, h v) ≤ (∑ v, k v) := Finset.sum_le_sum fun v _ => hk v
  have hcoord (v : β) :
      k v + (∑ u, h u) ≤ h v + (∑ u, k u) := by
    have he : (∑ u ∈ Finset.univ.erase v, h u) ≤
        (∑ u ∈ Finset.univ.erase v, k u) :=
      Finset.sum_le_sum fun u _ => hk u
    have hh := Finset.sum_erase_add Finset.univ h (Finset.mem_univ v)
    have hkk := Finset.sum_erase_add Finset.univ k (Finset.mem_univ v)
    omega
  let v := winner xs item seed live k
  have hold : priority live h v ≤ peak xs item seed live h := by
    rcases Engine.Extremum.best_mem (xs := xs) item (priority live k) seed with he | ⟨a, ha, he⟩
    · change v = seed at he
      rw [he]
      exact Engine.Extremum.seed_le_best item (priority live h) seed
    · change v = item a at he
      rw [he]
      exact Engine.Extremum.le_best item (priority live h) seed ha
  have hp : priority live k v + (∑ u, h u) ≤
      priority live h v + (∑ u, k u) := by
    by_cases hv : live v
    · simp only [priority, if_pos hv]
      have hc := hcoord v
      omega
    · simpa [priority, hv] using hs
  refine ⟨hs, ?_, ?_⟩
  · change priority live k v + (∑ u, h u) ≤ _
    omega
  · intro he
    funext u
    have hc := hcoord u
    have hu := hk u
    omega

theorem peak_mono {live' : β → Prop} [DecidablePred live']
    (subset : ∀ v, live' v → live v) :
    peak xs item seed live' h ≤ peak xs item seed live h := by
  have hp (v : β) : priority live' h v ≤ priority live h v := by
    by_cases hv : live' v
    · simp [priority, hv, subset v hv]
    · simp [priority, hv]
  unfold peak winner
  apply (Engine.Extremum.best_le_iff item (priority live' h) seed).2
  exact ⟨(hp seed).trans (Engine.Extremum.seed_le_best item (priority live h) seed),
    fun a ha => (hp (item a)).trans (Engine.Extremum.le_best item (priority live h) seed ha)⟩

/-- A round can change the active set, then raise coordinates. The first
stage cannot raise the peak. When it keeps a positive peak, the second
stage must strictly raise some coordinate. The iteration bound accounts
for both stages, including all subsequent changes of the winning item. -/
theorem settle {α β S : Type*} [Fintype β] [DecidableEq β]
    (xs : List α) (item : α → β) (seed : β)
    (live : S → β → Prop) [∀ s, DecidablePred (live s)]
    (h : S → β → Nat) (start : S) (step : S → S)
    (good : S → Prop) (B : Nat)
    (init : good start)
    (preserve : ∀ s, good s → good (step s))
    (cover : ∀ s, good s → ∀ v, live s v → ∃ a ∈ xs, item a = v)
    (bound : ∀ s, good s → ∀ v, h s v ≤ B)
    (mono : ∀ s, good s → ∀ v, h s v ≤ h (step s) v)
    (sweep : ∀ s, good s →
      peak xs item seed (live (step s)) (h s) ≤ peak xs item seed (live s) (h s))
    (progress : ∀ s, good s → 0 < peak xs item seed (live s) (h s) →
      peak xs item seed (live (step s)) (h s) = peak xs item seed (live s) (h s) →
        ∃ v, h s v < h (step s) v)
    {n : Nat} (hn : 2 * (Fintype.card β * B) + B + 1 ≤ n) :
    good (step^[n] start) ∧ ∀ v, ¬live (step^[n] start) v := by
  let p s := peak xs item seed (live s) (h s)
  refine iterate_by_drift step start good (fun s => ∀ v, ¬live s v)
    (fun s => ∑ v, h s v) p (Fintype.card β * B) init preserve ?_ ?_ ?_ ?_
  · intro s hs quiet
    have hz := (peak_zero_iff xs item seed (live s) (h s) (cover s hs)).2 quiet
    apply (peak_zero_iff xs item seed (live (step s)) (h s)
      (cover _ (preserve s hs))).1
    exact Nat.eq_zero_of_le_zero ((sweep s hs).trans_eq hz)
  · intro s hs
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun v _ => bound s hs v))
  · intro s hs active
    obtain ⟨hm, hp, fixed⟩ :=
      monotone_drift xs item seed (live (step s)) (h s) (h (step s)) (mono s hs)
    have drop := sweep s hs
    refine ⟨hm, hp.trans (Nat.add_le_add_right drop _), ?_⟩
    intro eq
    have he := fixed eq
    have pos : 0 < p s := Nat.pos_of_ne_zero fun hz =>
      active ((peak_zero_iff xs item seed (live s) (h s) (cover s hs)).1 hz)
    change peak xs item seed (live (step s)) (h (step s)) < p s
    rw [← he]
    apply lt_of_le_of_ne drop
    intro same
    obtain ⟨v, hv⟩ := progress s hs pos same
    rw [he] at hv
    exact Nat.lt_irrefl _ hv
  · have hp : p start ≤ B + 1 := peak_le xs item seed (live start) (h start) B (bound _ init)
    omega

end Engine.Priority
