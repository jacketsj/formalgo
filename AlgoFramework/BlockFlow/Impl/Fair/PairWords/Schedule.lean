import BlockFlow.Impl.Fair.PairWords.PackedExact
import BlockFlow.Impl.Fair.TracePair

/-! # One width for both physical directed-routing schedules

The public mass allowance bounds the original denominators and
magnitudes. The implementation additionally reserves the complete
register interpreter and a growth step before the first response.
-/

namespace BlockFlow.Impl.Fair.PairWords.Schedule
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding

def width (l r : ℕ) (a : FairCounts) :=
  let B := Trace.fairMassBits l a
  4*B+6 + Registers.width (B+B+1) 4 +
    RoutingWords.wordBits (B+1) l B B r a.residual +
    RoutingWords.wordBits B l B B r a.correction

variable {n m L E l r W : ℕ}

structure Request (n m L : ℕ) where
  graph : Euler.Input n m
  rows : RowData n m L
  c : Fin m → ℚ
  s : Fin n
  t : Fin n
  ε : ℚ
  q : ℚ
  E : ℕ

def Request.data (x : Request n m L) (a : FairCounts) (l W : ℕ) : Data n m L :=
  ⟨x.graph,x.rows,x.c,x.s,x.t,x.ε,x.q,a.outer,a.residual,a.correction,x.E,
    Trace.fairMassBits l a,W⟩

structure Bounds (x : Request n m L) (a : FairCounts) (l r W : ℕ) : Prop where
  capacity : Trace.Cells x.E l x.c
  grid : GridSize l x.E
  epsilon : RatWidth l x.ε
  quality : RatWidth l x.q
  vertices : n ≤ 2^l
  edges : m ≤ 2^l
  residual : a.residual ≤ 2^l
  correction : a.correction ≤ 2^l
  shape : ∀ S, Trace.Shape (x.rows.extend (storedGraph x.graph) S) l r
  space : width l r a ≤ W

variable {x : Request n m L} {a : FairCounts}

theorem Bounds.valid (h : Bounds x a l r W) : Valid (x.data a l W) l l l r a.outer := by
  let B := Trace.fairMassBits l a
  obtain ⟨hp,hd,hm⟩ := Trace.budget a h.edges
  have hs := h.space
  change 4*B+6 + Registers.width (B+B+1) 4 +
    RoutingWords.wordBits (B+1) l B B r a.residual +
    RoutingWords.wordBits B l B B r a.correction ≤ W at hs
  have hn := (Nat.lt_two_pow_self (n := a.outer)).le
  have hu : 2^B ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨_,_,ht,he⟩ := Params.output_source h.epsilon h.quality hn hp hu
  have hb : l+(1+l)*a.outer ≤ B := by unfold B; omega
  have hg : GridSize B (x.E * Grid.factor a.residual^a.outer) :=
    (h.grid.mul ((show GridSize (1+l) (Grid.factor a.residual) from
      ⟨Grid.factor_pos _,Grid.factor_bound h.residual⟩).pow a.outer)).mono hb
  have h1 : Registers.width (B+B+1) 4 ≤ W := by omega
  have h2 : 4*B+6 ≤ W := by omega
  have h3 : RoutingWords.wordBits (B+1) l B B r a.residual ≤ W := by omega
  have h4 : RoutingWords.wordBits B l B B r a.correction ≤ W := by omega
  exact ⟨h.epsilon,h.quality,hn,hp,h.capacity,h.grid,
    ⟨hg,ht,he,h.vertices,h.edges,h.residual,h.shape,h1,h2,h3⟩,
    h.correction,h4,hd,hm⟩

end BlockFlow.Impl.Fair.PairWords.Schedule
