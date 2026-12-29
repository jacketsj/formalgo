import BlockFlow.Impl.Layout.Index
import BlockFlow.Impl.NewPoint

/-!
# Filling the IPM call frame

The static adjacency, group and inverse tables are built independently
of the numerical state. Each call receives the new cut rows and
the six indexed fields of the latest point. No scalar calculations
are needed to assemble these views.
-/

namespace BlockFlow.Impl.Layout

open Engine

/-- Fixed graph and numerical data shared across states. -/
structure Base (V : Type) (n m J K : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n
  group : Fin m → Fin J
  block : Fin J → Fin K
  coeff : Fin m → V
  w : Fin J → V
  demand : Fin n → V
  cap : Fin m → V

/-- Stage fields, independent of any one cut call. -/
structure Stage (V : Type) (m J : ℕ) where
  flow : Fin m → V
  slack : Fin m → V
  load : Fin J → V
  tau : V

variable {V : Type} {n m J K L : ℕ}

/-- Bind the prepared arrays and scalar parameters to the method input. -/
def fill (b : Base V n m J K) (t : Index n m J K) (st : Stage V m J)
    (p : IpmPoint V n m J) (rows : Vector (List (Fin (n + m))) L)
    (α h μ : V) : IpmIn V n m J L K where
  tail := b.tail
  head := b.head
  group := b.group
  groupSize := Method.readVector t.sizes
  blockOf := b.block
  blockInv := Method.readVector t.inverse
  inc := Buckets.row t.inc
  members := Buckets.row t.members
  cuts := Buckets.row rows
  coeff := b.coeff
  flow := p.1
  slack := p.2.1
  load := p.2.2.1
  yBal := p.2.2.2.1
  yCap := p.2.2.2.2.1
  yLoad := p.2.2.2.2.2
  cFlow := st.flow
  cSlack := st.slack
  cLoad := st.load
  tau := st.tau
  w := b.w
  alpha := α
  h := h
  mu := μ
  sDemand := b.demand
  cap := b.cap

variable (I : BlockInstance)

/-- Model observations, specifying the arrays to be supplied. -/
def base (w : Fin I.J → ℝ) : Base ℝ I.n I.m I.J I.K :=
  ⟨I.G.tail, I.G.head, I.group, I.block, I.coeff, w, I.shiftedDemand, I.cap⟩

def stage (st : I.Stage) : Stage ℝ I.m I.J :=
  ⟨fun e => st.c (.inl e), fun e => st.c (.inr (.inl e)),
    fun j => st.c (.inr (.inr j)), st.tau⟩

def point (X : I.Coord → ℝ) (y : I.Row → ℝ) : IpmPoint ℝ I.n I.m I.J :=
  (I.flowOf X, I.slackOf X, I.loadOf X, fun v => y (.inl v),
    fun e => y (.inr (.inl e)), fun j => y (.inr (.inr j)))

/-- Cuts from a sparse producer, with no required vertex ordering. -/
def Rows {N : ℕ} (cs : List (Finset (Fin N))) (rows : Vector (List (Fin N)) cs.length) :
    Prop := ∀ i, (Buckets.row rows i).toFinset = cs.get i ∧ (Buckets.row rows i).Nodup

end BlockFlow.Impl.Layout
