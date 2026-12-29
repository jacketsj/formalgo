import BlockFlow.Impl.Hierarchy.GraphCost
import BlockFlow.Impl.Hierarchy.DriverLinear

/-! # Factor graph assembly by the public word width

The entire graph setup and hierarchy overhead are linear in
the split graph size for fixed width. No factor for tape length
is needed. The separate level charge can be specialized to a
sparse parent visit bound.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Level BlockFlow.Impl.Services GraphPreambleWords
open BlockFlow.MaxFlow.Input

theorem public_width {B r q W : Nat} (h : hierarchyWidthPolynomial B r q ≤ W) :
    q ≤ W ∧ levelCountBound B ≤ W ∧ logCount B ≤ W ∧ roundBound B r ≤ W ∧
      Nat.clog 2 (r+8) ≤ W := by
  have hu := (node_le_hierarchy B r q).trans h
  have hpre : beforeFairBits B r q ≤ W := by
    unfold publicNodeBits fairInputBits at hu
    omega
  have hd : r+8 ≤ roundBound B r := by
    have hl : 0 < logCount B := logCount_pos B
    unfold roundBound
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 829440))
      (Nat.le_mul_of_pos_right _ (pow_pos hl _))
  have hc : Nat.clog 2 (r+8) ≤ r+8 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold beforeFairBits publicConstantBits at hpre
  unfold levelCountBound at *
  omega

variable (P : BlockFlow.MaxFlow.Input) {ell a g W : Nat}

theorem stage_width (hw : globalCapBits a ell g ≤ W) :
    hierarchyWidthPolynomial (Online.bound ell) (gameExponent (a+1)) (graphStageBits ell g) ≤ W := by
  have h := (le_max_right _ _).trans hw
  unfold graphCapBits at h
  omega

theorem preamble_linear (hw : globalCapBits a ell g ≤ W) :
    1 + publicWorkBound P ell a g W ≤ (P.n+P.redEdges+1)*(3000*(W+1)) := by
  let B := Online.bound ell
  let r := gameExponent (a+1)
  let q := graphStageBits ell g
  have h : hierarchyWidthPolynomial B r q ≤ W := stage_width hw
  obtain ⟨hq,_,hl,ht,hc⟩ := public_width h
  let k := 14*W+2*q+56*logCount B+42*Nat.clog 2 (r+8)+2*roundBound B r+671
  have hk : k ≤ 671*(W+1) := by unfold k; omega
  have hm : 520*((P.n+P.redEdges)+(P.redEdges+P.redEdges)+1)*(q+1) ≤
      520*((P.n+P.redEdges)+(P.redEdges+P.redEdges)+1)*(W+1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hq 1)
  change 1+(k+520*((P.n+P.redEdges)+(P.redEdges+P.redEdges)+1)*(q+1)) ≤ _
  grw [hk,hm]
  ring_nf
  omega

def overhead (W : Nat) := 3000*(W+1) + DriverWords.assembly W W

theorem budget_linear (hw : globalCapBits a ell g ≤ W) (hn : P.n+P.redEdges ≤ 2^W) (price : Nat) :
    budget P ell a g W price ≤ (P.n+P.redEdges+1)*overhead W + W*price := by
  have hj := (public_width (stage_width hw)).2.1
  have hj' := hj.trans Nat.lt_two_pow_self.le
  have h := DriverWords.budget_linear hn hj' price
  have ht : DriverWords.assembly W (levelCountBound (Online.bound ell)) ≤
      DriverWords.assembly W W := by
    unfold DriverWords.assembly
    gcongr
  unfold budget overhead
  rw [← Nat.add_assoc,Nat.mul_add,Nat.add_assoc (_*_) (_*_)]
  exact Nat.add_le_add (preamble_linear P hw) (h.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_right _ hj)))

end BlockFlow.Impl.Hierarchy.GraphMachine
