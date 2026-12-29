import BlockFlow.Impl.Finite.OuterCursor
import BlockFlow.Impl.Finite.ReadoutWords.FinishLink

/-! Primitive flat state interface at an outer IPM stage boundary.
The point shares one primal numerator array and one signed price
array. Every exact stage fraction stores its unreduced natural
numerator and denominator. Phase tag zero is penalty, one is
objective. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine Engine.FixedGrid BlockFlow.Impl.Settings

abbrev FractionWords := ℕ × ℕ
abbrev PointWords := List ℕ × List Parts
abbrev StagePairs := FractionWords × List FractionWords × List FractionWords
abbrev Cursor := (ℕ × ℕ × ℕ) × PointWords × StagePairs

def encodeFraction (f : Fraction) : FractionWords := (f.num,f.den)

def encodePoint {n m J : ℕ} (p : PointData n m J) : PointWords :=
  (List.ofFn (primalRead p),List.ofFn (priceRead p))

def encodeStage {m : ℕ} (s : StageData m) : StagePairs :=
  (encodeFraction s.tau,List.ofFn (fun e : Fin m => encodeFraction s.flow[e.val]),
    List.ofFn (fun e : Fin m => encodeFraction s.slack[e.val]))

def phaseTag (p : BlockFlow.Ipm.Driver.Phase) : ℕ :=
  match p with
  | .penalty _ => 0
  | .objective _ => 1

def phaseIndex (p : BlockFlow.Ipm.Driver.Phase) : ℕ :=
  match p with
  | .penalty k | .objective k => k

def encodeCursor (P : BlockFlow.MaxFlow.Input) (c : P.FiniteCursor) : Cursor :=
  ((phaseTag c.phase,phaseIndex c.phase,c.left),encodePoint c.point,encodeStage c.stage)

end BlockFlow.Impl.Finite.Outer.StageWords
