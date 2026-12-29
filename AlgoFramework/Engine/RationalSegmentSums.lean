import Engine.RationalRowBatchBuild
import Engine.Coordinates

/-!
# Shared rational values and sparse incidence segments

Read the incidence payload in forward order, resetting the exact
accumulator at each row. The postprocessing request keeps the
canonical sum and explicitly checks its width. Overlapping and
empty segments are valid. Invalid lengths are clamped.
-/

namespace Engine.RationalWords.SegmentSums
open Engine.RationalWords

abbrev Graph := List Words × List Nat
abbrev Header := Nat × Nat
abbrev View := Nat × Nat × Graph
abbrev Env := RowBatch.Env Graph Header
abbrev Input := RowBatch.Input Graph Header

def view (g : Graph) (r : Header) : View := (r.1,r.2,g)
def restore (p : View) : Graph := p.2.2

def size (p : View) : Nat := min p.2.1 (p.2.2.2.length-p.1)

def term (p : View) (i : Nat) : Nat × Words :=
  (1, Engine.Coordinates.read p.2.2.1
    (Engine.Coordinates.read p.2.2.2 (p.1 + i)))

def post (_ : Header) (w : Words) : Service.Query := (0,w,zero)

def build (x : Env) : Input := RowBatch.build size term view post x

def work (x : Env) : Nat := RowBatch.buildWork size view x

def plan : Engine.Algorithm build := RowBatch.buildPlan size term view post

open Formalgo.Lib.IR

-- Sketch: The length of the shared payload bounds each clamped interval.
theorem rowSize_metric (x : Env) (i : Nat) : size (view x.2.1 (RowBatch.header x i)) ≤
    inputMetric x := by
  have hx :=
    (Engine.WordMetric.prod_iff (inputMetric x) x.1 x.2).mp (Engine.WordMetric.fits_metric x)
  have hy :=
    (Engine.WordMetric.prod_iff (inputMetric x) x.2.1 x.2.2).mp hx.2
  have hg :=
    (Engine.WordMetric.prod_iff (inputMetric x) x.2.1.1 x.2.1.2).mp hy.1
  have hk := (Engine.WordMetric.list_iff _ _).mp hg.2 |>.1
  exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans hk

end Engine.RationalWords.SegmentSums
