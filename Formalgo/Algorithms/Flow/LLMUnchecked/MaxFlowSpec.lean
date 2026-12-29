import Formalgo.Core.TDWordRAM
import Mathlib

set_option linter.all false

/-! # Exact maximum flow on a directed network

The edge index distinguishes parallel arcs. Each trial reads the graph and
a fixed number of bits. Its output is an acceptance flag, the value, the
flow in input edge order and the vertex labels on the source side of the cut.
-/
namespace Formalgo.Algorithms.MaxFlow

structure Network where
  n : ℕ
  m : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  capacity : Fin m → ℕ
  source : Fin n
  sink : Fin n
  distinct : source ≠ sink

/-- The number of independent bits is fixed before the draw. -/
structure Trial (r : Network → ℕ) where
  graph : Network
  bits : Fin (r graph) → Fin 2

/-- Acceptance flag, value, edge flows, source-side labels. -/
abbrev Output := ℕ × ℕ × List ℕ × List ℕ

namespace Network
variable (G : Network)

def netIn (f : Fin G.m → ℕ) (v : Fin G.n) : ℤ :=
  ∑ i, ((if G.head i = v then (f i : ℤ) else 0) -
    (if G.tail i = v then (f i : ℤ) else 0))

def feasible (f : Fin G.m → ℕ) : Prop :=
  (∀ i, f i ≤ G.capacity i) ∧
    ∀ v, v ≠ G.source → v ≠ G.sink → G.netIn f v = 0

def separates (S : Finset (Fin G.n)) : Prop := G.source ∈ S ∧ G.sink ∉ S

def cutCapacity (S : Finset (Fin G.n)) : ℕ :=
  ∑ i, if G.tail i ∈ S ∧ G.head i ∉ S then G.capacity i else 0

def isMaximum (f : Fin G.m → ℕ) : Prop :=
  G.feasible f ∧ ∀ g, G.feasible g → G.netIn g G.sink ≤ G.netIn f G.sink

def isMinimum (S : Finset (Fin G.n)) : Prop :=
  G.separates S ∧ ∀ T, G.separates T → G.cutCapacity S ≤ G.cutCapacity T

/-- Read flows in edge order and interpret labels as a set of vertices.
Both optima must equal the reported value. -/
def optimal (value : ℕ) (flows labels : List ℕ) : Prop :=
  let f := fun i : Fin G.m => flows.getD i.val 0
  let S := Finset.univ.filter fun v : Fin G.n => v.val ∈ labels
  flows.length = G.m ∧
    G.isMaximum f ∧ G.netIn f G.sink = value ∧
    G.isMinimum S ∧ G.cutCapacity S = value

/-- Logarithmic in the vertex range, edge count and maximum capacity. -/
def bits : ℕ :=
  let vertexBits := G.n.log2 + 1
  let edgeBits := Nat.clog 2 (3 * G.m + 4)
  let capacityBits := Nat.clog 2 (Finset.univ.sup G.capacity + 3)
  max vertexBits (4 + 3 * edgeBits + capacityBits) + 1

def time (C d : ℕ) := (G.m + 1) * (C * G.bits ^ d)
end Network

/-- Flag 1 always requires a correct certificate. Flag 0 is allowed
only on an exceptional bit string. All other flags are invalid. -/
def maximumFlow (r : Network → ℕ) (bad : Trial r → Prop) : IOSpec (Trial r) Output where
  valid x y :=
    let (flag, value, flows, labels) := y
    (flag = 1 ∧ x.graph.optimal value flows labels) ∨ (flag = 0 ∧ bad x)

/-- Fraction of all length-r bit strings designated exceptional. -/
noncomputable def failureProbability {r} (bad : Trial r → Prop) (G : Network) : ℚ := by
  classical
  exact ((Finset.univ.filter (fun b : Fin (r G) → Fin 2 => bad ⟨G,b⟩)).card : ℚ) /
    2 ^ r G

/-! ## Serialization

The public code contains only natural numbers, pairs and lists.
The injectivity proof below ensures every trial has a unique encoding.
-/

/-- Vertex count, terminals and ordered (tail, head, capacity) triples. -/
def Network.edges (G : Network) : ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (G.n, G.source.val, G.sink.val,
    List.ofFn fun i => ((G.tail i).val, (G.head i).val, G.capacity i))

def Trial.data {r} (x : Trial r) :=
  (x.graph.edges, (List.ofFn x.bits).map Fin.val)

private theorem edges_injective : Function.Injective Network.edges := by
  rintro ⟨n,m,u,v,c,s,t,h⟩ ⟨n',m',u',v',c',s',t',h'⟩ e
  simp only [Network.edges, Prod.mk.injEq] at e
  obtain ⟨rfl,hs,ht,he⟩ := e
  have hm : m = m' := by simpa using congrArg List.length he
  subst m'
  have edges := List.ofFn_injective he
  have hu : u = u' := by
    funext i
    exact Fin.ext (congrArg Prod.fst (congrFun edges i))
  have hv : v = v' := by
    funext i
    exact Fin.ext (congrArg (fun y => y.2.1) (congrFun edges i))
  have hc : c = c' := by
    funext i
    exact congrArg (fun y => y.2.2) (congrFun edges i)
  cases Fin.ext hs
  cases Fin.ext ht
  cases hu
  cases hv
  cases hc
  rfl

theorem Trial.data_injective {r} : Function.Injective (Trial.data (r := r)) := by
  rintro ⟨G,x⟩ ⟨H,y⟩ h
  obtain ⟨e,b⟩ := Prod.mk.inj h
  cases edges_injective e
  have eq : x = y := List.ofFn_injective (List.map_injective_iff.mpr Fin.val_injective b)
  cases eq
  rfl

instance {r} : Nonempty (Trial r) :=
  ⟨⟨⟨2,0,Fin.elim0,Fin.elim0,Fin.elim0,0,1,by decide⟩,fun _ => 0⟩⟩

noncomputable instance {r} {V : Type*} [Code ℕ V] : Code (Trial r) V :=
  Code.ofInj Trial.data Trial.data_injective

end Formalgo.Algorithms.MaxFlow
