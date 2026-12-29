import Engine.NaturalMassTreeUpdate
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! The point update's indexed loop writes in place through the compiler.
Its internal node visits are logarithmic; a standalone TD call also
pays the standard input/output encoding cost of the whole heap. -/

namespace Engine.NaturalMassTree

def replacePlan : Algorithm replace :=
  ((Algorithm.iterateWith refresh).prepare (fun x : ReplaceInput =>
    let a := x.2.1+x.2.2.2.1
    let t := x.2.2.1
    let new := x.2.2.2.2
    (x.1+1,(read t a,new,read t 1+new),(t,a)))).map Prod.fst

def replaceWork (x : ReplaceInput) : Nat := 2*(x.1+1)+6

theorem replacePlan_cost_le (x : ReplaceInput) : replacePlan.cost x ≤ replaceWork x := by
  change 1+(2*(x.1+1)+4)+1 ≤ _
  unfold replaceWork
  omega

theorem replaceSolves : replacePlan.kernel.Solves (fun x y => y=replace x) replaceWork :=
  replacePlan.correct.bound replacePlan_cost_le

build_word replaceCompiled from replaceSolves

end Engine.NaturalMassTree
