import BlockFlow.Impl.Fair.CorrectionWords.StepExact

/-! # Forward accumulation is exact over the rationals

The source adds each partial flow after its recursive call.
Move the addition in front of the call using associativity.
The two option layers distinguish evaluation failure and a cut.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

namespace Data

def source (p : Data n m L) (a : Point n m) (j : ℕ) (t : Postorder n m) :=
  correctLoopM p.graph t p.base p.directed 2 p.eta j a.scale a.demand

def answer (p : Data n m L) (a : Point n m) (j : ℕ) (t : Postorder n m) :=
  (evalRat (p.source a j t)).map (Option.map (a.total + ·))

theorem zero_total (ha : a.total = 0) :
    p.answer a j = fun t => evalRat (p.source a j t) := by
  funext t
  simp [answer,ha]

theorem cut (hc : evalRat (p.contract a) = some none) :
    p.answer a (j+1) = fun _ => some none := by
  funext t
  unfold answer source
  unfold contract at hc
  rw [correctLoopM,evalRat_bind,hc]
  rfl

theorem accumulate {f : Fin m → ℚ} {b : Fin n → ℚ}
    (hc : evalRat (p.contract a) = some (some f))
    (hb : evalRat (remainderM p.G a.demand f) = some b) :
    p.answer a (j+1) = p.answer (a.next f b) j := by
  funext t
  unfold answer source
  unfold contract at hc
  unfold G at hb
  rw [correctLoopM,evalRat_bind,hc,Option.bind_some]
  simp only [evalRat_bind,hb,Option.bind_some,evalRat_ask,replyRat,Point.next]
  cases evalRat (correctLoopM p.graph t p.base p.directed 2 p.eta j (a.scale/2) b) with
  | none => rfl
  | some y =>
    cases y with
    | none => rfl
    | some g =>
      have he : evalRat (addRoutingM f g) = some (f+g) := evalRat_gather fun _ => rfl
      simp only [Option.bind_some,evalRat_bind,he,evalRat_pure,Option.map_some,add_assoc]

end Data

end BlockFlow.Impl.Fair.CorrectionWords
