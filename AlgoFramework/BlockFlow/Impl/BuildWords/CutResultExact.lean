import BlockFlow.Impl.BuildWords.CutScatterExact
import BlockFlow.Impl.BuildWords.CutNumerator

/-! Combine the original two scalar accumulators with the exact
oriented crossing fold. Empty cut rows return zero and do not modify
the table. On nonempty rows the original total rational divisions
and signed width are exactly the listed coefficient formula. -/

namespace BlockFlow.Impl.BuildWords.CutEvents
open Engine BlockFlow.Spec

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ)

def cutMass (k : Fin L) : ℚ := mass x (crossings x (Build.member x k) (x.cuts k))

def cutNumerator (k : Fin L) : ℚ := CutNumerator.numerator x bal cap (x.cuts k)

/-- Original source offset and both open tables are exact even for
zero width, repeated cut membership, or an empty cut. -/
theorem cut_result (k : Fin L) (s : Build.Entries ℚ m J L K) :
    RatPost (Build.cut x bal cap k 0 (Build.member x k) s) (fun z =>
      z.1 = cutNumerator x bal cap k / cutMass x k / x.h ∧
      z.2 = (crossings x (Build.member x k) (x.cuts k)).foldl
        (pushEvent x k (cutMass x k) (-cutMass x k)) s) := by
  have hwidth := scan_width x bal cap (Build.member x k) 0 0 false (x.cuts k)
  have hnum := CutNumerator.scan_num x bal cap (Build.member x k) 0 0 false (x.cuts k)
  have hp : RatPost (Build.width x bal cap (Build.member x k) 0 0 false (x.cuts k))
      (fun st => st.1=cutMass x k ∧ st.2.1=cutNumerator x bal cap k) :=
    fun st hs => ⟨by simpa only [cutMass,zero_add] using hwidth st hs,
      by simpa only [cutNumerator,zero_add] using hnum st hs⟩
  unfold Build.cut
  refine hp.bind ?_
  intro st hs
  rw [hs.1,hs.2]
  cases hb : x.cuts k with
  | nil =>
    dsimp only [List.isEmpty,Bool.not_true,l3a_cond,if_false,Bool.false_eq_true]
    apply RatPost.pure
    simp [cutMass,cutNumerator,hb,crossings,active,mass,CutNumerator.numerator]
  | cons u us =>
    simp only [List.isEmpty,Bool.not_false,l3a_cond,if_true]
    have hg : RatPost (do
      let q ← l3a_div (cutNumerator x bal cap k) (cutMass x k)
      l3a_div q x.h) (fun g => g=cutNumerator x bal cap k/cutMass x k/x.h) := by
      refine RatPost.atValue (p := l3a_div _ _) _ rfl ?_
      intro a ha
      exact Option.some.inj ha.symm
    refine hg.bind ?_
    intro g hg'
    refine RatPost.atValue (p := l3a_sub 0 (cutMass x k)) (0-cutMass x k) rfl ?_
    rw [zero_sub]
    exact (scan_scatter x k (Build.member x k) (cutMass x k) (-cutMass x k) s (u::us)).bind
      (fun a ha => RatPost.pure ⟨hg',ha⟩)

end BlockFlow.Impl.BuildWords.CutEvents
