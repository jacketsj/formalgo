import BlockFlow.Impl.Fair.CorrectionWords.Full
import BlockFlow.Impl.Fair.CorrectionWords.LeafExact
import BlockFlow.Impl.Fair.CorrectionWords.Time
import BlockFlow.Impl.Fair.ForestWords.GraphCost

/-! # Cost of the entire correction, including its postorder input

The postorder has one parent code per vertex. Its traversal list
is charged at its actual length, independently of any structural
hypothesis on the supplied forest.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords.Full
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open Formalgo MachineKit.Control

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

variable (t : Postorder n m)

def input (p : Data n m L) (a : Point n m) (j : ℕ) : Input :=
  (p.start a j,Leaf.order t)

def leafCost (W : ℕ) :=
  1+(1+(3*m+t.vertices.length*(Data.unitFee W+1)+8)+1+(m*Data.unitFee W+3)+1)

theorem leaf_price (p : Data n m L) (a : Point n m) :
    Leaf.work (input t p a 0) = leafCost t p.W := by
  have hu : Leaf.useTree (input t p a 0) := rfl
  have hg : Guard.work (2^p.W,0,zero,zero)+5 = Data.unitFee p.W+1 :=
    congrArg (·+1) (BalanceWords.guard_work p.W)
  rw [Leaf.work,if_pos hu,Leaf.price,input,Leaf.sumRequest,Leaf.ready_eq]
  simp only [Leaf.align,RationalForestRoute.work,ForestWords.Route.sourceInput,
    ZipFold.work,ScatterFold.work,ZipFold.size,ArcRowsWords.sourceInput,
    NaturalIncidence.Endpoint.finiteInput,BlockFlow.Gen.ForestRoute.Words.postorderWords,
    List.length_map,hg,BalanceWords.guard_work,leafCost,Data.unitFee]

theorem leaf_le {y : Loop.State} (h : Result p a D l j y) :
    Leaf.work (y,Leaf.order t) ≤ leafCost t p.W := by
  rcases h with ⟨hs,_⟩ | ⟨b,_,_,rfl,_⟩
  · rw [Leaf.work,if_neg (show ¬Leaf.useTree (y,Leaf.order t) from hs)]
    unfold leafCost
    omega
  · exact (leaf_price t p b).le

def length (p : Data n m L) := Loop.length p + (n+t.vertices.length+2)
def budget (p : Data n m L) (j : ℕ) := j*(p.stepCap+3)+1+leafCost t p.W

theorem input_length (p : Data n m L) (a : Point n m) (j : ℕ) :
    (words (input t p a j)).length = length t p := by
  rw [ForestWords.pair_length]
  exact congrArg₂ Nat.add (Loop.input_length p a j) (ForestWords.postorderWords_length t)

theorem work_le (h : Room p a D d w l j) (v : Valid p l r) :
    work (input t p a j) ≤ budget t p j :=
  Nat.add_le_add (Loop.cost h v) (leaf_le t (h.output_exact v))

end BlockFlow.Impl.Fair.CorrectionWords.Full
