import Engine.RationalRowBatchBuild
import Engine.Coordinates

/-! Shared load-group residual batch for the reduced unit-coefficient
instance. Each group references a contiguous membership segment and
a shared flow table. The terminal query subtracts the group sum from
its original load. Under the source width contract, every member's
coefficient is one, so the sum uses the unchanged stored flow word. -/

namespace BlockFlow.Impl.BuildWords.LoadBatch
open Engine.RationalWords

abbrev Graph := List Words × List Nat
abbrev Header := Nat × Nat × Words
abbrev View := Nat × Nat × Graph
abbrev Env := RowBatch.Env Graph Header
abbrev Input := RowBatch.Input Graph Header

def view (g : Graph) (r : Header) : View := (r.1,r.2.1,g)
def restore (p : View) : Graph := p.2.2

def size (p : View) : Nat := min p.2.1 (p.2.2.2.length-p.1)

def term (p : View) (i : Nat) : Nat × Words :=
  (1, Engine.Coordinates.read p.2.2.1
    (Engine.Coordinates.read p.2.2.2 (p.1 + (size p - 1 - i))))

def post (r : Header) (w : Words) : Service.Query := (2,r.2.2,w)

def build (x : Env) : Input := RowBatch.build size term view post x

def work (x : Env) : Nat := RowBatch.buildWork size view x

def plan : Engine.Algorithm build := RowBatch.buildPlan size term view post

open Formalgo.Lib.IR

theorem rowSize_metric (x : Env) (i : Nat) : size (view x.2.1 (RowBatch.header x i)) ≤ inputMetric x := by
  have hx := (Engine.WordMetric.prod_iff (inputMetric x) x.1 x.2).mp (Engine.WordMetric.fits_metric x)
  have hy := (Engine.WordMetric.prod_iff (inputMetric x) x.2.1 x.2.2).mp hx.2
  have hg := (Engine.WordMetric.prod_iff (inputMetric x) x.2.1.1 x.2.1.2).mp hy.1
  have hk := (Engine.WordMetric.list_iff _ _).mp hg.2 |>.1
  exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans hk

end BlockFlow.Impl.BuildWords.LoadBatch
