import BlockFlow.Ipm.Nonlinear.Native.Sampler.UpdateInvariant

/-!
# One physical leaf-delta path step

Add the already computed leaf increment at the current ancestor.
Halve the exact dyadic width, use a native comparison to choose
the next interval, adjust the offset, and decrement the fuel.
Both branches use the same fixed instructions.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram

/-- Persistent register values for the leaf update. The offset is
relative to the current enclosing interval. -/
structure Ready (s : State) (B k h off : Nat) (δ : ℝ) : Prop where
  base : s 0=(B:ℝ)
  index : s 2=(h:ℝ)
  offset : s 3=(off:ℝ)
  fuel : s 4=(k:ℝ)
  one : s 5=1
  two : s 6=2
  zero : s 7=0
  width : s 12=((2^k:Nat):ℝ)
  delta : s 13=δ

namespace Ready
-- Sketch: Every persistent slot differs from the target pointer
-- and temporary value slots eight and nine.
theorem keep {s v : State} {B k h off : Nat} {δ : ℝ}
    (hready : Ready s B k h off δ)
    (hk : ∀ j : Fin 16, j≠8 → j≠9 → v j=s j) : Ready v B k h off δ := by
  constructor
  · exact (hk 0 (by decide) (by decide)).trans hready.base
  · exact (hk 2 (by decide) (by decide)).trans hready.index
  · exact (hk 3 (by decide) (by decide)).trans hready.offset
  · exact (hk 4 (by decide) (by decide)).trans hready.fuel
  · exact (hk 5 (by decide) (by decide)).trans hready.one
  · exact (hk 6 (by decide) (by decide)).trans hready.two
  · exact (hk 7 (by decide) (by decide)).trans hready.zero
  · exact (hk 12 (by decide) (by decide)).trans hready.width
  · exact (hk 13 (by decide) (by decide)).trans hready.delta
end Ready

/-- Advance to the enclosing child after rewriting the current
sum. Width is dyadic, so its division is exact. -/
def advance : Lines :=
  [.binary 12 .div 12 6, .binary 10 .less 3 12, .binary 10 .sub 5 10,
   .binary 2 .mul 2 6, .binary 2 .add 2 10, .binary 14 .mul 12 10,
   .binary 3 .sub 3 14, .binary 4 .sub 4 5]

def nextIndex (h off k : Nat) : Nat := if off<2^k then 2*h else 2*h+1
def nextOffset (off k : Nat) : Nat := if off<2^k then off else off-2^k

-- Sketch: The native division halves the dyadic interval exactly.
-- The inverted comparison is the right-child bit. Natural
-- subtraction is used only when its subtrahend fits.
theorem advanced {s : State} {B k h off : Nat} {δ : ℝ}
    (hs : Ready s B (k+1) h off δ) :
    Ready (run advance s) B k (nextIndex h off k) (nextOffset off k) δ := by
  have hh : (((2^(k+1):Nat):ℝ)/2) = ((2^k:Nat):ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  have hhR : (2:ℝ)^(k+1)/2=2^k := by rw [pow_succ]; ring
  by_cases he : off<2^k
  · have hl : (off:ℝ)<(2:ℝ)^k := by exact_mod_cast he
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [advance,Descend.read_step,Step.target,Step.value,evalOp,
        hs.base,hs.index,hs.offset,hs.fuel,hs.one,hs.two,hs.zero,hs.width,hs.delta,
        hh,hhR,hl,he,nextIndex,nextOffset,Nat.cast_add,Nat.cast_mul,mul_comm]
  · have hle : 2^k≤off := by omega
    have hn : ¬(off:ℝ)<(2:ℝ)^k := by exact_mod_cast he
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [advance,Descend.read_step,Step.target,Step.value,evalOp,
        hs.base,hs.index,hs.offset,hs.fuel,hs.one,hs.two,hs.zero,hs.width,hs.delta,
        hh,hhR,hn,he,nextIndex,nextOffset,Nat.cast_sub hle,Nat.cast_add,Nat.cast_mul,mul_comm]

/-- One fixed twelve-instruction body, with a real in-place store. -/
def step : LocalCode.Block := LocalCode.seq addNode (emit advance)

-- Sketch: Perform the actual indexed increment, then update the
-- bank using the preserved controls. The latter writes only the
-- register segment, leaving the rewritten node intact.
theorem step_runs (r : Nat) {s : State} {B k h off : Nat} {δ : ℝ}
    (hs : Ready s B (k+1) h off δ) (hB : r+16≤B) (t : Memory)
    (ht : (registers r).Rep s t) :
    ∃ z q, (step r).Runs sem t q 12 ∧ (registers r).Rep z q ∧
      Ready z B k (nextIndex h off k) (nextOffset off k) δ ∧
      q.read (B+h)=t.read (B+h)+δ ∧
      PreservesOutside t q (fun a => (registers r).contains a ∨ a=B+h) := by
  obtain ⟨v,w,hw,hrep,hkeep,hval,hframe⟩ :=
    addNode_runs r B h δ s t hs.base hs.index hs.delta hB ht
  obtain ⟨q,hq,hout,hrest⟩ := emit_runs advance v r w hrep
  exact ⟨_,q,hw.thenDo hq,hout,advanced (hs.keep hkeep),
    (hrest _ (bank_outside r _ (by omega))).trans hval,
    fun a ha => (hrest a (fun h => ha (.inl h))).trans (hframe a ha)⟩

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
