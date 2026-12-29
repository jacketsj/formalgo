import Engine.Library.StoredDecision
import Engine.TreeDecision
import Engine.Device

/-! A stored recursive decision can implement a stateful service while
retaining its table and reusable continuation stack across requests. -/

namespace Engine.Stored.DecisionCode

open BinaryStore
variable {α S I O F X G : Type}

private def prepareCall (z : ((Store α × X) × List G) × I) :
    (Store α × (I × X)) × List G :=
  ((z.1.1.1, z.2, z.1.1.2), z.1.2)

private def finishCall (z : (Store α × (X × O)) × List G) :
    ((Store α × X) × List G) × O :=
  (((z.1.1, z.1.2.1), z.2), z.1.2.2)

section General

variable {state : Stored α S X} {frame : Stored α F G}
  {step : I × S → Decision (I × S) F (S × O)} {resume : F → S × O → S × O}
  [Inhabited I] [Inhabited O] [Inhabited X] [Inhabited G]

variable (code : DecisionCode ((plain α I).prod state) ((plain α I).prod state)
  frame (state.prod (plain α O)) step)
  (combine : Write (frame.prod (state.prod (plain α O))) (state.prod (plain α O))
    (fun p => resume p.1 p.2))

/-- Initialize a device with a represented state and an empty
continuation stack. Each call reuses the store and stack. -/
def deviceFrom (seed : Store α × X) : Device I O where
  State := (Store α × X) × List G
  start := (seed, [])
  call := ((code.physical combine).planWithFrames.prepare prepareCall).map finishCall

variable [Inhabited S] [Inhabited F]

/-- The recursive plan's local representation proof gives a device
implementation from any represented initial state. -/
theorem deviceFrom_implements {seed : Store α × X} {initial : S}
    (related : StateRep state seed initial)
    {f : I × S → S × O} {rank : I × S → Nat}
    (solved : (Recursion.ofDecision step resume).Solves (fun _ => True) f rank) :
    Device.Implements initial (fun i s => f (i, s)) (fun i s => rank (i, s))
      (code.deviceFrom combine seed) := by
  let rep (x : (code.deviceFrom combine seed).State) (s : S) :=
    StateRep state x.1 s ∧ x.2 = []
  refine ⟨5, rep, ⟨related, rfl⟩, ?_⟩
  rintro i ⟨⟨rows,x⟩, stack⟩ s ⟨hs, empty⟩
  change stack = [] at empty
  subst stack
  have ready : StateRep ((plain α I).prod state) (rows, i, x) (i, s) :=
    ⟨hs.1, rfl, hs.2⟩
  have run := (code.represents combine).meetsWithFrames solved ready trivial
  have prepared := Kernel.Meets.prepare prepareCall (x := (((rows, x), []), i)) run
  refine (prepared.map finishCall (fun y hy => ?_)).weaken (fun _ hz => hz) ?_
  · exact ⟨⟨⟨hy.1.1, hy.1.2.1⟩, hy.2⟩, hy.1.2.2⟩
  · change 1 + (4 * rank (i, s) + 3) + 1 ≤ 5 * (rank (i, s) + 1)
    omega

end General

section Tree

variable {frame : Stored α F G}
  {step : I × BinaryTree α → Decision (I × BinaryTree α) F (BinaryTree α × O)}
  {resume : F → BinaryTree α × O → BinaryTree α × O}
  [Inhabited I] [Inhabited O] [Inhabited G]

/-- Start a tree-valued device at the empty tree and empty backing store. -/
def device
    (code : DecisionCode ((plain α I).prod (tree α)) ((plain α I).prod (tree α))
      frame ((tree α).prod (plain α O)) step)
    (combine : Write (frame.prod ((tree α).prod (plain α O))) ((tree α).prod (plain α O))
      (fun p => resume p.1 p.2)) : Device I O :=
  code.deviceFrom combine ([], 0)

variable [Inhabited F]

theorem device_implements
    (code : DecisionCode ((plain α I).prod (tree α)) ((plain α I).prod (tree α))
      frame ((tree α).prod (plain α O)) step)
    (combine : Write (frame.prod ((tree α).prod (plain α O))) ((tree α).prod (plain α O))
      (fun p => resume p.1 p.2))
    {f : I × BinaryTree α → BinaryTree α × O} {rank : I × BinaryTree α → Nat}
    (solved : (Recursion.ofDecision step resume).Solves (fun _ => True) f rank) :
    Device.Implements BinaryTree.nil (fun i s => f (i, s)) (fun i s => rank (i, s))
      (code.device combine) :=
  code.deviceFrom_implements combine (seed := ([], 0)) (initial := BinaryTree.nil)
    ⟨WellFormed.empty, Rep.empty []⟩ solved

/-- For a structural single-child tree traversal, no rank proof is
required: the abstract price is the tree's height. -/
theorem tree_implements {q : TreeRecursion α I F (BinaryTree α × O)}
    (code : DecisionCode ((plain α I).prod (tree α)) ((plain α I).prod (tree α))
      frame ((tree α).prod (plain α O)) q.step)
    (combine : Write (frame.prod ((tree α).prod (plain α O))) ((tree α).prod (plain α O))
      (fun p => q.resume p.1 p.2)) :
    Device.Implements BinaryTree.nil (fun i s => q.eval i s) (fun _ s => s.height)
      (code.device combine) :=
  code.device_implements combine q.solves

end Tree
end Engine.Stored.DecisionCode
