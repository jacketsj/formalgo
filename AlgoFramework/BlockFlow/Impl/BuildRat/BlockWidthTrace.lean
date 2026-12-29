import BlockFlow.Impl.BuildRat.CoefficientWidthTrace

/-! The reduced singleton layout writes each block's initial f0
coordinate exactly once. Every accumulator read at such a write is
therefore the original zero, rather than a growing sum of unrelated
rational denominators. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Spec BlockFlow.Gen

variable {N q C : Nat} {block : Fin N → Fin q} {vals : Fin N → ℚ}

theorem blocks_trace_from (hb : Function.Injective block) (hv : ∀ c, RatWidth C (vals c))
    (hz : RatWidth C (0 : ℚ)) (cs : List (Fin N)) (hn : cs.Nodup) (a : Vector ℚ q)
    (ha : ∀ c ∈ cs, Method.readVector a (block c) = 0) :
    RatWidthTrace C (Build.blocks block vals cs a) := by
  induction cs generalizing a with
  | nil => exact RatTrace.pure _
  | cons c cs ih =>
    have ha' := ha c (by simp)
    rw [Build.blocks_eq,l3a_f0Loop]
    have hq : RatWidthTrace C (l3a_add (Method.readVector a (block c)) (vals c)) :=
      RatTrace.ask ⟨ha'.symm ▸ hz,hv c⟩ rfl
    refine hq.atValue rfl ?_
    rw [← Method.readVector_set, ← Build.blocks_eq]
    apply ih (List.nodup_cons.mp hn).2
    intro e he
    rw [Method.readVector_set,Function.update_of_ne]
    · exact ha e (by simp [he])
    · intro h
      exact (List.nodup_cons.mp hn).1 (by simpa [hb h] using he)

theorem blocks_trace (hb : Function.Injective block) (hv : ∀ c, RatWidth C (vals c))
    (hz : RatWidth C (0 : ℚ)) :
    RatWidthTrace C (Build.blocks block vals (List.finRange N) (Vector.replicate q 0)) := by
  apply blocks_trace_from hb hv hz _ (List.nodup_finRange N)
  intro c _
  simp [Method.readVector]

end BlockFlow.Impl.BuildRat
