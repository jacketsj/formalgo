import Engine.RationalRowBatchBuild

/-! Capacity residuals are independent fixed-length rational rows.
The three source fields are stored as their original canonical words.
Two additions from zero and the terminal subtraction use the same
bounded exact rational accumulator as the sparse row batches. -/

namespace BlockFlow.Impl.BuildWords.CapacityBatch
open Engine.RationalWords

abbrev Header := Words × Words × Words
abbrev View := Nat × Header
abbrev Env := RowBatch.Env Nat Header
abbrev Input := RowBatch.Input Nat Header

def view (p : Nat) (r : Header) : View := (p,r)
def restore (v : View) : Nat := v.1

def size (_ : View) : Nat := 2

def term (v : View) (i : Nat) : Nat × Words :=
  if i = 0 then (1,v.2.1) else (1,v.2.2.1)

def post (r : Header) (w : Words) : Service.Query := (2,w,r.2.2)

def build (x : Env) : Input := RowBatch.build size term view post x

def work (x : Env) : Nat := RowBatch.buildWork size view x

def plan : Engine.Algorithm build := RowBatch.buildPlan size term view post

open Formalgo.Lib.IR

theorem rowSize_metric (x : Env) (i : Nat) : size (view x.2.1 (RowBatch.header x i)) ≤ inputMetric x := by
  apply le_trans (b := (Formalgo.Code.encode (Value := Nat) x).length)
  · change 2 ≤ (Formalgo.Code.encode (Value := Nat) x).length
    change 2 ≤ (x.1 :: x.2.1 :: x.2.2.1 :: x.2.2.2.length :: _).length
    simp
  · exact length_le_inputMetric x

end BlockFlow.Impl.BuildWords.CapacityBatch
