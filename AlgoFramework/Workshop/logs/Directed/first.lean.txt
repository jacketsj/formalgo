import Bench.Paths
import Engine.Selection

namespace Workshop.Directed

open DijkstraTrial Engine.Selection

variable {n : ℕ}

def run (g : Graph n) (source : Fin n) : State n × ℕ :=
  greedy (Paths.candidates g) Prod.snd (fun s x => settle s x.1 x.2) rank (initial source)

theorem run_correct (g : Graph n) (source : Fin n) :
    (∀ v, Distance g source v (answer (run g source).1 v)) ∧
      (run g source).2 ≤ rank (initial source) := by
  unfold run
  apply greedy_post (Valid g source) (fun s => ∀ v, Distance g source v (answer s v))
  · exact initial_valid g source
  · intro s x hs hx hmin
    obtain ⟨v, d⟩ := x
    have cross : Cross g s d v := Paths.mem_candidates.mp hx
    refine ⟨settle_valid hs cross ?_, ?_⟩
    · rintro k ⟨u, hu⟩
      exact hmin (u, k) (Paths.mem_candidates.mpr hu)
    · exact Finset.card_erase_lt_of_mem cross.1
  · intro s hs hempty v
    by_cases hv : v ∈ s.unseen
    · simp only [answer, if_pos hv, Distance]
      intro k walk
      obtain ⟨d, ⟨u, hu⟩, _⟩ := cross_le hs walk hv
      have hm := Paths.mem_candidates.mpr hu
      rw [hempty] at hm
      exact List.not_mem_nil hm
    · simpa only [answer, if_neg hv, Distance] using hs.2 v hv

end Workshop.Directed
