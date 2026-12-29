import Engine.Library.UnionFind.Work
import Engine.Library.BitLength
import Engine.RetainedFold
import Engine.PlanAllocation
import MachineKit.QuoteInvariantProgram

/-! Primitive union-by-size storage with self-parent roots.
A fixed bounded parent walk reads both query endpoints. Each
join updates at most one parent and one receiving size, and
caps the receiving size at the declared population. The cap
makes malformed inputs total and does not change valid unions. -/
namespace Engine.Library.UnionFindWords
open Engine MachineKit.Control

abbrev Table := List Nat × List Nat
abbrev Roots := Nat × Nat
/-- Walk count, population cap, table, two endpoint indices. -/
abbrev JoinInput := Nat × Nat × Table × Roots
abbrev JoinOutput := Table × Nat

def start (n : Nat) : Table := (List.range n,List.replicate n 1)

def startPlan : Algorithm start :=
  ((Algorithm.tabulateAction (fun n : Nat => n) (fun _ i => i)).thenDo
    (Algorithm.appendRowsNat List.length (fun _ => 1))).congr (fun n => by simp [start])

def parent (s : Table) (v : Nat) : Nat := Coordinates.read s.1 v
def size (s : Table) (v : Nat) : Nat := Coordinates.read s.2 v

def advance (x : JoinInput) (r : Roots) (_ : Nat) : Roots :=
  (parent x.2.2.1 r.1,parent x.2.2.1 r.2)

def roots (x : JoinInput) : Roots := (List.range x.1).foldl (advance x) x.2.2.2

def findPlan : Algorithm (fun x : JoinInput => (x,roots x)) :=
  (Algorithm.rangeFoldKeeping advance).prepare (fun x : JoinInput => (x.1,x,x.2.2.2))

def link (n : Nat) (s : Table) (a b : Nat) : Table :=
  (s.1.set a b,s.2.set b (min n (size s b+size s a)))

abbrev Found := JoinInput × Roots

def attach (z : Found) : JoinOutput :=
  let x := z.1
  let s := x.2.2.1
  let a := z.2.1
  let b := z.2.2
  if a=b then (s,0)
  else if size s a ≤ size s b then (link x.2.1 s a b,1)
  else (link x.2.1 s b a,1)

def attachPlan : Algorithm attach :=
  (Algorithm.branch (fun z : Found => z.2.1=z.2.2)
    (Algorithm.act (fun z => (z.1.2.2.1,0)))
    (Algorithm.branch (fun z : Found => size z.1.2.2.1 z.2.1 ≤ size z.1.2.2.1 z.2.2)
      (Algorithm.act (fun z => (link z.1.2.1 z.1.2.2.1 z.2.1 z.2.2,1)))
      (Algorithm.act (fun z => (link z.1.2.1 z.1.2.2.1 z.2.2 z.2.1,1))))).congr
    (fun _ => rfl)

def join (x : JoinInput) : JoinOutput := attach (x,roots x)
def joinPlan : Algorithm join := findPlan.thenDo attachPlan
def joinWork (x : JoinInput) : Nat := 2*x.1+8

theorem joinPlan_cost (x : JoinInput) : joinPlan.cost x ≤ joinWork x := by
  change 1+(2*x.1+3+1)+3 ≤ _
  unfold joinWork
  omega

theorem joinSolves : joinPlan.kernel.Solves (fun x y => y=join x) joinWork :=
  joinPlan.correct.bound joinPlan_cost

instance : Growth joinWork := by unfold joinWork; infer_instance

noncomputable def joinTree : InvariantProgram joinPlan.kernel := .infer _
set_option maxHeartbeats 3000000 in
-- Compile the fixed two-index parent traversal and three root branches.
noncomputable def joinCode := compile_invariant_region(joinTree)
noncomputable def joinCached : InvariantProgram joinPlan.kernel := .cached joinCode joinTree

build_word joinCompiled from (Mobile.certificate joinCode joinSolves)

end Engine.Library.UnionFindWords
