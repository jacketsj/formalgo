import Engine.NativeRealStack

/-! # One indexed update with a concrete write footprint -/
namespace Engine.NativeReal

open Formalgo

namespace IndexedExpr

def assign (s : ℕ) (p e : IndexedExpr) : Code :=
  ((p.emit s).thenDo (e.emit (s+1))).thenDo (store s (s+1))

variable {t : Memory} {R : ℕ → Prop} {p e : IndexedExpr} {i : ℕ} {v : ℝ}

-- Sketch: The pointer stays at the stack base while the value
-- expression runs. The final store touches only its named target.
theorem assign_runs (hp : Computes t R p i) (he : Computes t R e v)
    (s k : ℕ) (hf : Free R s k) (h₁ : p.space ≤ k) (h₂ : 1+e.space ≤ k) :
    ∃ u, (assign s p e).Runs sem t u (p.work + e.work + 1) ∧ u.read i = v ∧
      PreservesOutside t u (fun j => scratch s k j ∨ j = i) := by
  have hl := hf.slice (p:=s) (n:=p.space) le_rfl (by omega)
  have hr := hf.slice (p:=s+1) (n:=e.space) (by omega) (by omega)
  obtain ⟨u,hu,hi,hs⟩ := hp.runs s hl
  obtain ⟨w,hw,hv,ht⟩ := (he.frame (fun j hj => hs j (hl j hj))).runs (s+1) hr
  have hwx : w.read s = i := (ht s (by unfold scratch; omega)).trans hi
  refine ⟨_,(hu.thenDo hw).thenDo (store_runs w s (s+1) i hwx),?_,?_⟩
  · simp [Tape.write,hv]
  · refine ((hs.trans ht).trans (PreservesOutside.write w i _)).mono ?_
    intro j hj
    simp only [scratch] at hj ⊢
    rcases hj with (h|h)|h <;> omega

/-- The same store realizes a single in-place vector update. -/
theorem assign_segment {b : Segment} {a : Fin b.length → ℝ} {j : Fin b.length}
    (ha : b.Rep a t) (hp : Computes t R p (b.addr j)) (he : Computes t R e v)
    (s k : ℕ) (hf : Free R s k) (h₁ : p.space ≤ k) (h₂ : 1+e.space ≤ k)
    (hb : ∀ i, b.contains i → R i) :
    ∃ u, (assign s p e).Runs sem t u (p.work + e.work + 1) ∧
      b.Rep (Function.update a j v) u ∧
      PreservesOutside t u (fun i => scratch s k i ∨ b.contains i) := by
  obtain ⟨u,hu,hv,hh⟩ := assign_runs hp he s k hf h₁ h₂
  refine ⟨u,hu,?_,hh.mono ?_⟩
  · intro l
    by_cases hl : l = j
    · subst l
      simpa using hv
    rw [Function.update_of_ne hl]
    exact (hh _ (not_or.mpr ⟨hf _ (hb _ (b.contains_addr l)),
      fun h => hl (b.addr_injective h)⟩)).trans (ha l)
  · rintro i (h|rfl)
    · exact Or.inl h
    · exact Or.inr (b.contains_addr j)

end IndexedExpr
end Engine.NativeReal
