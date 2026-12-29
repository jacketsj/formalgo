import BlockFlow.Impl.BuildRat.ResidualCaps
import BlockFlow.Impl.Build.Width
import Engine.RationalSegmentExact

/-! The cut numerator is a sum of split-vertex residuals. Compute
each original-vertex adjustment once, then reuse it in every cut
membership row. The equality preserves repeated vertices and repeated
incidences, independently of the width or membership marks. -/

namespace BlockFlow.Impl.BuildWords.CutNumerator
open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ)

/-- Each occurrence of an incidence with this head subtracts its
capacity residual. -/
def headKeys (v : Fin n) : List (Fin m) := (x.inc v).filter (fun e => decide (x.head e = v))

def headSum (v : Fin n) : ℚ := ((headKeys x v).map cap).sum

def vertex (u : Fin (n+m)) : ℚ :=
  match finSumFinEquiv.symm u with
  | .inl v => bal v - headSum x cap v
  | .inr e => cap e

def numerator (us : List (Fin (n+m))) : ℚ := (us.map (vertex x bal cap)).sum

private theorem condPost {A : Type} {a : A} {p : Method (OpRet ℚ) A} {Q : A → Prop}
    (b : Bool) (hp : RatPost p Q) (ha : Q a) : RatPost (l3a_cond b p a) Q := by
  cases b
  · exact RatPost.pure ha
  · exact hp

/-- The incidence-level numeric numerator is independent of the
crossing scan. -/
theorem incidence_num (mark : Fin (n+m)→Bool) (v : Fin n) (w a : ℚ) (b : Bool) (es : List (Fin m)) :
    RatPost (Build.widthInc x cap mark v w a b es) (fun z =>
      z.2.1 = a - (((es.filter fun e => decide (x.head e = v)).map cap).sum)) := by
  induction es generalizing w a b with
  | nil => exact RatPost.pure (by simp)
  | cons e es ih =>
    rw [Build.widthInc]
    by_cases he : x.head e = v
    · simp only [he,decide_true,Bool.true_and,l3a_cond,if_true]
      refine RatPost.atValue (p := l3a_sub a (cap e)) (a-cap e) rfl ?_
      apply RatPost.next
      intro w'
      apply RatPost.next
      intro w''
      refine (ih w''.1 (a-cap e) w''.2).mono ?_
      intro z hz
      rw [hz,List.filter_cons]
      simp only [he,decide_true,if_true,List.map_cons,List.sum_cons]
      ring
    · simp only [he,decide_false,Bool.false_and,l3a_cond,if_false,pure_bind,Bool.false_eq_true]
      apply RatPost.next
      intro w'
      refine (ih w'.1 a w'.2).mono ?_
      intro z hz
      rw [hz,List.filter_cons]
      simp only [he,decide_false,Bool.false_eq_true,if_false]

/-- The complete original scan has this numerator even on malformed
lists or arbitrary scratch membership bits. -/
theorem scan_num (mark : Fin (n+m)→Bool) (w a : ℚ) (b : Bool) (us : List (Fin (n+m))) :
    RatPost (Build.width x bal cap mark w a b us)
      (fun z => z.2.1 = a + numerator x bal cap us) := by
  induction us generalizing w a b with
  | nil => exact RatPost.pure (by simp [numerator])
  | cons u us ih =>
    cases hu : finSumFinEquiv.symm u with
    | inl v =>
      rw [Build.width,hu]
      refine RatPost.atValue (p := l3a_add a (bal v)) (a+bal v) rfl ?_
      refine (incidence_num x cap mark v w (a+bal v) b (x.inc v)).bind ?_
      intro z hz
      refine (ih z.1 z.2.1 z.2.2).mono ?_
      intro t ht
      rw [ht,hz]
      simp only [numerator,List.map_cons,List.sum_cons,vertex,hu,headSum,headKeys]
      ring
    | inr e =>
      rw [Build.width,hu]
      refine RatPost.atValue (p := l3a_add a (cap e)) (a+cap e) rfl ?_
      apply RatPost.next
      intro z
      apply RatPost.next
      intro t
      refine (ih t.1 (a+cap e) t.2).mono ?_
      intro s hs
      rw [hs]
      simp only [numerator,List.map_cons,List.sum_cons,vertex,hu]
      ring

end BlockFlow.Impl.BuildWords.CutNumerator
