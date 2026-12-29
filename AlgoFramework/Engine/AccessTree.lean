import Engine.AccessContract

namespace Engine.Access
open Formalgo.Lib.IR

inductive Value where
  | size | index | payload | zero | one
  | literal (c : ℕ)
  | localAt (j : ℕ)
  | less (x y : Value)
  | equal (x y : Value)
  | quotient (x y : Value)
  | rem (x y : Value)
  | pred (x : Value)
  | advanceByOne (limit j : Value)
  deriving Repr

def Value.eval (n i x : ℕ) (vs : List ℕ) : Value → ℕ
  | .size => n
  | .index => i
  | .payload => x
  | .zero => 0
  | .one => 1
  | .literal c => c
  | .localAt j => vs[j]?.getD 0
  | .less a b => if a.eval n i x vs < b.eval n i x vs then 1 else 0
  | .equal a b => if a.eval n i x vs = b.eval n i x vs then 1 else 0
  | .quotient a b => a.eval n i x vs / b.eval n i x vs
  | .rem a b => a.eval n i x vs % b.eval n i x vs
  | .pred a => a.eval n i x vs - 1
  | .advanceByOne lim j => advance (lim.eval n i x vs) (j.eval n i x vs)

/-- Largest explicit literal used by a value. -/
def Value.floor : Value → ℕ
  | .literal c => c
  | .less a b | .equal a b | .quotient a b | .rem a b | .advanceByOne a b =>
    max a.floor b.floor
  | .pred a => a.floor
  | _ => 0

structure Context (m n i x : ℕ) (vs : List ℕ) (s : State) : Prop where
  positive : 1 ≤ m
  size : n ≤ m
  index : i ≤ m
  payload : x ≤ m
  arg1 : s.env 1 = n
  arg2 : s.env 2 = i
  arg3 : s.env 3 = x
  locals : ∀ j (h : j < vs.length), s.env (4+j) = vs[j]
  bounds : ∀ v ∈ vs, v ≤ m

inductive Tree where
  | finish (y : Value)
  | fetch (key : Value) (next : Tree)
  | put (key val : Value) (next : Tree)
  | branch (test : Value) (yes no : Tree)
  deriving Repr

/-- Largest explicit literal used anywhere in the transaction. -/
def Tree.floor : Tree → ℕ
  | .finish y => y.floor
  | .fetch k t => max k.floor t.floor
  | .put k v t => max k.floor (max v.floor t.floor)
  | .branch c t e => max c.floor (max t.floor e.floor)

def Value.select (n i x : ℕ) (vs : List ℕ) (yes no : Txn ℕ) : Value → Txn ℕ
  | .less a b => if a.eval n i x vs < b.eval n i x vs then yes else no
  | .equal a b => if a.eval n i x vs = b.eval n i x vs then yes else no
  | c => if c.eval n i x vs = 0 then no else yes

theorem Value.select_eq (c : Value) (n i x : ℕ) (vs : List ℕ) (yes no : Txn ℕ) :
    c.select n i x vs yes no = if c.eval n i x vs = 0 then no else yes := by
  cases c <;> simp [select, eval]
  split <;> split <;> first | rfl | omega

def Tree.denote (n i x : ℕ) (vs : List ℕ) : Tree → Txn ℕ
  | .finish y => pure (y.eval n i x vs)
  | .fetch k t => do
    let v ← read (k.eval n i x vs)
    t.denote n i x (vs ++ [v])
  | .put k v t => do
    write (k.eval n i x vs) (v.eval n i x vs)
    t.denote n i x vs
  | .branch c t e => c.select n i x vs (t.denote n i x vs) (e.denote n i x vs)

def Tree.request (t : Tree) : Request := fun n i x => t.denote n i x []

end Engine.Access
