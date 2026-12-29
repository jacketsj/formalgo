import BlockFlow.Spec.RationalPost
import BlockFlow.Gen.CommonDenominator
import BlockFlow.Impl.Fair.Mean

/-!
# Denominators of directed routing actions

The optimizer reads potentials only in comparisons. Regardless of
the row normalizations, every proposed action lies on the common
box grid. The action mean needs just one additional count factor.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

def On (D : ℕ) (f : Fin m → ℚ) := ∀ e, Denom D (f e)

def BoxOn (D : ℕ) (u : BoxData ℚ m) := On D u.fwd ∧ On D u.back

theorem On.mono {f : Fin m → ℚ} (h : On D f) (he : D ∣ E) : On E f :=
  fun i => (h i).mono he

theorem zero : Denom D (default : ℚ) := by
  have he : (default : ℚ) = 0 := by decide
  rw [he]
  exact Denom.zero _

theorem gather {f : Fin m → Method (OpRet ℚ) ℚ}
    (h : ∀ i, RatPost (f i) (Denom D)) : RatPost (Method.gather f) (On D) :=
  RatPost.gather zero h

theorem add {a b : ℚ} (ha : Denom D a) (hb : Denom D b) :
    RatPost (Method.ask (R := OpRet ℚ) (.add a b)) (Denom D) := by
  intro c hc
  rw [evalRat_ask, replyRat] at hc
  exact Option.some.inj hc ▸ ha.add hb

theorem sub {a b : ℚ} (ha : Denom D a) (hb : Denom D b) :
    RatPost (Method.ask (R := OpRet ℚ) (.sub a b)) (Denom D) := by
  intro c hc
  rw [evalRat_ask, replyRat] at hc
  exact Option.some.inj hc ▸ ha.sub hb

theorem mul {a b : ℚ} (ha : Denom D a) (hb : Denom E b) :
    RatPost (Method.ask (R := OpRet ℚ) (.mul a b)) (Denom (D * E)) := by
  intro c hc
  rw [evalRat_ask, replyRat] at hc
  exact Option.some.inj hc ▸ ha.mul hb

theorem optimizer (G : Digraph n m) {u : BoxData ℚ m} (hu : BoxOn D u) (p : Fin n → ℚ) :
    RatPost (optimizerM G u 0 p) (On D) := by
  unfold optimizerM
  refine gather fun e => RatPost.next fun h => ?_
  split
  · exact sub (Denom.zero _) (hu.2 e)
  · exact RatPost.pure (hu.1 e)

theorem response (G : Digraph n m) (d : RowData n m L) (ms : Vector (List (Fin L)) n)
    {u : BoxData ℚ m} (hu : BoxOn D u) (b : Fin n → ℚ)
    (inv : Fin L → ℚ) (w : Fin L → ℚ × ℚ) :
    RatPost (responseM G d ms u b 0 inv w)
      (fun y => ∀ a, y = .inr a → On D a.flow) := by
  unfold responseM
  refine RatPost.next fun p => (optimizer G hu p).bind fun f hf => ?_
  refine RatPost.next fun _ => RatPost.next fun s => ?_
  cases s with
  | some S => exact RatPost.pure (by simp)
  | none => exact RatPost.pure (by simpa using hf)

end BlockFlow.Impl.Fair.Grid
