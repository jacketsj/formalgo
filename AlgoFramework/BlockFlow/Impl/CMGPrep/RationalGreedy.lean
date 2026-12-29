import BlockFlow.Impl.CMGPrep.GreedyMatching
import BlockFlow.Impl.CMGPrep.RationalRaw
import BlockFlow.Impl.Shortcut.RationalDecompose

/-!
# Rational linkage of the greedy matching method

The remaining-target vector and record weights cast exactly. Each
comparison selects the same retained amount, each subtraction
updates the same source cell, and the actual bounded decomposition
and prune traversals return identical endpoint order and counters.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Impl.Shortcut

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: The compared target and amount are related, so the
-- selected amount and remaining-cell subtraction are related.
theorem greedyRecordM_rat {a : Vector ℚ n} {b : Vector ℝ n} (hab : VectorRep ScalarRep a b)
    (r : Record ℚ (Fin n)) : RatLink (ProductRep (VectorRep ScalarRep) Record.RatRep)
      (greedyRecordM a r) (greedyRecordM b r.toReal) := by
  unfold greedyRecordM
  have hr : ScalarRep r.amount r.toReal.amount := rfl
  refine (ratLink_le (hab r.tail) hr).bind_eq fun (test : Bool) => ?_
  have hsel := related_ite (test = true) (hab r.tail) hr
  refine (ratLink_sub (hab r.tail) hsel).bind fun x y hxy => ?_
  exact RatLink.pure ⟨hab.set r.tail hxy, by simpa [Record.RatRep, Record.toReal, ScalarRep, Method.readVector] using hsel⟩

-- Sketch: Induct over the same record list. The related next
-- residual table is the seed for the recursive call.
theorem greedyListM_rat {a : Vector ℚ n} {b : Vector ℝ n} (hab : VectorRep ScalarRep a b)
    (es : List (Record ℚ (Fin n))) : RatLink Record.ListRep
      (greedyListM a es) (greedyListM b (es.map Record.toReal)) := by
  induction es generalizing a b with
  | nil => exact RatLink.pure rfl
  | cons r es ih =>
    simp only [List.map_cons, greedyListM]
    refine (greedyRecordM_rat hab r).bind fun x y hxy => ?_
    obtain ⟨r1,r2⟩ := x
    obtain ⟨s1,s2⟩ := y
    refine (ih hxy.1).bind fun rs ss hss => ?_
    exact RatLink.pure (by simp [Record.ListRep, hxy.2, hss])

-- Sketch: The requested masses are related d/24 or zero. The
-- greedy scan follows related initial residual tables.
theorem greedyPruneM_rat {d : Fin n → ℚ} {e : Fin n → ℝ} (hd : IndexedRep ScalarRep d e)
    (left : Fin n → Bool) (es : List (Record ℚ (Fin n))) : RatLink Record.ListRep
      (greedyPruneM d left es) (greedyPruneM e left (es.map Record.toReal)) := by
  unfold greedyPruneM
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (ratLink_const 24).bind fun a b hab => ?_
  have h : ∀ v, RatLink ScalarRep
      (if left v then Method.ask (R := OpRet ℚ) (.div (d v) a) else pure z)
      (if left v then Method.ask (R := OpRet ℝ) (.div (e v) b) else pure w) := by
    intro v; split
    · exact ratLink_div (hd v) hab
    · exact RatLink.pure hz
  exact (RatLink.gather scalarRep_default h).bind fun x y hxy => greedyListM_rat hxy.ofFn es

-- Sketch: Link raw flow and terminal preparation, then the same
-- bounded decomposition. The prune takes corresponding prefixes,
-- and its related replacement list leaves all counters equal.
theorem greedyMatchingM_rat {φ ψ : _} (hφ : ScalarRep φ ψ)
    {f : Fin (m + (n + (n+n))) → ℚ} {g : Fin (m + (n + (n+n))) → ℝ}
    (hf : IndexedRep ScalarRep f g) (blocked left : Fin n → Bool)
    {d : Fin n → ℚ} {e : Fin n → ℝ} (hd : IndexedRep ScalarRep d e) :
    RatLink (fun a b => a.map DecompositionReply.toReal = b)
      (greedyMatchingM G φ f blocked left d) (greedyMatchingM G ψ g blocked left e) := by
  unfold greedyMatchingM
  refine (rawM_rat G hφ hf blocked).bind fun a b hab => ?_
  refine (decompose_rat G hab.flow hab.source hab.sink).bind fun x y hxy => ?_
  change x.map DecompositionReply.toReal = y at hxy
  subst y
  cases x with
  | none => exact RatLink.pure rfl
  | some r =>
    simp only [Option.map_some, DecompositionReply.toReal]
    rw [← List.map_take]
    refine (greedyPruneM_rat hd left (r.records.take (m+2*n))).bind fun es es' hes => ?_
    exact RatLink.pure (by simp [DecompositionReply.toReal, Record.ListRep] at *; rw [hes])

end BlockFlow.Impl.CMGPrep
