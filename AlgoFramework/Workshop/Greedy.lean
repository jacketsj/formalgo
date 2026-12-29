import Bench.Paths
import Engine.Selection

namespace Workshop.Greedy
open DijkstraTrial Engine.Selection

variable {n : ℕ}

def result (g : Graph n) (source : Fin n) :=
  greedy (Paths.candidates g) Prod.snd (fun s p => settle s p.1 p.2) rank (initial source)

theorem result_spec (g : Graph n) (source : Fin n) :
    (∀ v, Distance g source v (answer (result g source).1 v)) ∧
      (result g source).2 ≤ rank (initial source) := by
  refine greedy_post (Valid g source) (fun s => ∀ v, Distance g source v (answer s v))
    (initial_valid g source) ?_ ?_
  · intro s ⟨v, d⟩ hs hm hmin
    have hc := Paths.mem_candidates.mp hm
    exact ⟨settle_valid hs hc (fun k ⟨u, hu⟩ => hmin (u,k) (Paths.mem_candidates.mpr hu)),
      Finset.card_erase_lt_of_mem hc.1⟩
  · intro s hs empty v
    by_cases hv : v ∈ s.unseen
    · simp only [answer, hv, if_true, Distance]
      intro k walk
      obtain ⟨d, ⟨u, hu⟩, _⟩ := cross_le hs walk hv
      have hm := Paths.mem_candidates.mpr hu
      simp [empty] at hm
    · simpa [answer, hv, Distance] using hs.2 v hv

end Workshop.Greedy
