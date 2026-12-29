import BlockFlow.Word.Exit.Region

/-! # Source values of the exit region, and its charge -/

namespace BlockFlow.Word.Exit.Region
open Engine Engine.Library Engine.FixedGrid Engine.Coordinates MachineKit.Control
open Formalgo BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Fair BlockFlow.Word.Eval
open BlockFlow.Word.Exit.Pass Engine.FlagRetry.Glue

set_option maxRecDepth 8192

/-! ## Source values -/

section Values
variable (c : Call)
def graphC : ArcRowsWords.Input := c.1.1
def nC : ℕ := c.1.1.1
def mC : ℕ := c.1.1.2.1
def groupC : List ℕ := c.1.2.1
def coeffC : List ℕ := c.1.2.2.1
def capC : List ℕ := c.1.2.2.2.1
def lowerC : List Parts := c.1.2.2.2.2.1
def demandC : List Parts := c.1.2.2.2.2.2.1
def dirC : List (ℕ × ℕ) := c.1.2.2.2.2.2.2.1
def membersC : List ℕ := c.1.2.2.2.2.2.2.2.1
def collapseC : List ℕ := c.1.2.2.2.2.2.2.2.2.1
def zerosC : List Parts := c.1.2.2.2.2.2.2.2.2.2
def μC : ℕ := c.2.1.1
def αC : ℕ := c.2.1.2.1
def bitsC : ℕ := c.2.1.2.2.1
def SC : ℕ := c.2.1.2.2.2.1
def widthC : ℕ := c.2.1.2.2.2.2.1
def ZC : ℕ := c.2.1.2.2.2.2.2.1
def sortC : ℕ := c.2.1.2.2.2.2.2.2.1
def EC : ℕ := c.2.1.2.2.2.2.2.2.2.1
def UC : ℕ := c.2.1.2.2.2.2.2.2.2.2.1
def εC : ℕ := c.2.1.2.2.2.2.2.2.2.2.2.1
def δC : ℕ := c.2.1.2.2.2.2.2.2.2.2.2.2.1
def θC : ℕ := c.2.1.2.2.2.2.2.2.2.2.2.2.2.1
def GC : ℕ := c.2.1.2.2.2.2.2.2.2.2.2.2.2.2
def flowC : List ℕ := c.2.2.2.1
def slackC : List ℕ := c.2.2.2.2.1
def yC : List Parts := c.2.2.2.2.2

def priceS : List Parts :=
  ExitWords.priceOutput ((c.2.2.1.1, μC c, c.2.2.1.2.1, c.2.2.1.2.2.1, c.2.2.1.2.2.2), yC c)
def capPS : List Parts := (List.range (capC c).length).map (capEntry (capC c))
def wtsS : List (Parts × ℕ) :=
  (List.range (mC c)).map (weightEntry (mC c, flowC c, slackC c))
def blendS : List Parts := ExitWords.blendOutput (1, capPS c, flowC c, slackC c)
def forestIn : ForestWords.Maximum.Input := (graphC c, wtsS c, sortC c)
def orderS : List ℕ := (ForestWords.Maximum.output (forestIn c)).2.2
def parentS : List ℕ := (ForestWords.Maximum.output (forestIn c)).2.1
def rcapS : ℕ := Engine.Library.ForestWords.Cap.output (blendS c, demandC c)
def demandCopyS : List Parts := (List.range (demandC c).length).map (copyEntry (demandC c))
def resS : List Parts :=
  Engine.Library.ForestWords.Residual.output ((graphC c, blendS c), demandCopyS c)
def routeIn : Engine.Library.ForestWords.Route.Input :=
  (orderS c, (graphC c, parentS c, rcapS c), resS c)
def corrS : List Parts := Engine.Library.ForestWords.Route.output (routeIn c)
def shiftedS : List Parts := Engine.Library.ForestWords.Add.output (blendS c, corrS c)

def marginIn : MarginIn := (mC c, capC c, shiftedS c, θC c)
def marginS : ℕ := (List.range (mC c)).foldl (marginStep (marginIn c)) 0
def zeroS : List Parts := (List.range (nC c)).map (zeroEntry (nC c))
def accS : List Parts :=
  (List.range (mC c)).foldl (balanceStep (graphC c, shiftedS c)) (zeroS c)
def badS : ℕ :=
  (List.range (nC c)).foldl (compareStep (nC c, accS c, demandC c)) (marginS c)

def loadInit : List Parts := (List.range (zerosC c).length).map (copyEntry (zerosC c))
def loadS : List Parts :=
  (List.range (mC c)).foldl (loadStep (mC c, groupC c, coeffC c, shiftedS c)) (loadInit c)
def sizeS : ℕ := add2 (Nat.log2 (ZC c))
def tableIn : TableIn := (sizeS c, ZC c)
def tableS : List ℕ :=
  (List.range (sizeS c)).foldl (tableStep (tableIn c))
    ((List.range (sizeS c)).map (tableEntry (tableIn c)))
def envS : Env :=
  (dirC c, membersC c, loadS c, tableS c, bitsC c, SC c, widthC c, mulAct (αC c, μC c), μC c)
def countS : ℕ := (lengthAct (dirC c)).2
end Values

variable {Store : Type} [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
  [Loader Store] [MachineKit.Control.Layout.MetricBound Store]

def startS (c : Call) (s : Store) : Loop Store :=
  (countS c, 0, 0, zerosC c, envS c, s)

def endS (E : Evaluator Store) (c : Call) (s : Store) : Loop Store := loopF E (startS c s)

def gapIn (E : Evaluator Store) (c : Call) (s : Store) : GapIn :=
  (mC c, graphC c, groupC c, coeffC c, capC c, shiftedS c, priceS c, (endS E c s).2.2.2.1, αC c)

def gapS (E : Evaluator Store) (c : Call) (s : Store) : Parts :=
  (List.range (mC c)).foldl (gapStep (gapIn E c s)) (0, 0)

def flagS (E : Evaluator Store) (c : Call) (s : Store) : ℕ :=
  testAct (gapS E c s, (endS E c s).2.2.1, GC c, αC c, μC c, EC c, mC c, countS c, UC c, εC c,
    δC c)

theorem iterate_step (E : Evaluator Store) (k : ℕ) (y : Loop Store) :
    ((step E)^[k] y).2.1 = y.2.1 + k ∧ ((step E)^[k] y).2.2.2.2.1 = y.2.2.2.2.1 ∧
      ((step E)^[k] y).2.2.2.2.2 = y.2.2.2.2.2 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, h2, (E.keeps _).trans h3⟩
    change ((step E)^[k] y).2.1 + 1 = _
    omega

theorem end_env (E : Evaluator Store) (c : Call) (s : Store) :
    (endS E c s).2.2.2.2.1 = envS c := (iterate_step E _ _).2.1

theorem end_store (E : Evaluator Store) (c : Call) (s : Store) :
    (endS E c s).2.2.2.2.2 = s := (iterate_step E _ _).2.2

def liveS (s : Store) (c : Call) : Live Store :=
  (graphC c, groupC c, coeffC c, capC c, lowerC c, dirC c, membersC c, collapseC c, zerosC c,
    shiftedS c, priceS c, μC c, αC c, bitsC c, SC c, widthC c, ZC c, EC c, UC c, εC c, δC c,
    GC c, s)

theorem pre_eq (E : Evaluator Store) (z : Store × Call) :
    preF E z = (badS z.2, liveS z.1 z.2) := rfl

set_option maxHeartbeats 4000000 in
-- Eleven stages compose definitionally.
theorem verdict_raw (E : Evaluator Store) (s : Store) (c : Call) (bad : ℕ) :
    verdictF E (bad, liveS s c) =
      (testAct (gapS E c s, (endS E c s).2.2.1, GC c, αC c, (endS E c s).2.2.2.2.1.μ, EC c,
          mC c, countS c, UC c, εC c, δC c),
        (lowerC c, shiftedS c, collapseC c, priceS c, (endS E c s).2.2.2.2.1.μ,
          (endS E c s).2.2.2.2.2)) := rfl

theorem verdict_eq (E : Evaluator Store) (s : Store) (c : Call) (bad : ℕ) :
    verdictF E (bad, liveS s c) =
      (flagS E c s, (lowerC c, shiftedS c, collapseC c, priceS c, μC c, s)) := by
  rw [verdict_raw, end_env, end_store]
  rfl

theorem post_eq (E : Evaluator Store) (flag : ℕ) (k : Kept Store) :
    postF E (flag, k) = (k.2.2.2.2.2, flag,
      Engine.Library.ForestWords.Add.output (k.1, k.2.1),
      (List.range k.2.2.1.length).map (gatherEntry (k.2.2.1, k.2.2.2.1)), k.2.2.2.2.1) := rfl

end BlockFlow.Word.Exit.Region
