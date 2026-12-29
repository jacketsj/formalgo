import BlockFlow.Ipm.Nonlinear.Native.Sampler.DescendStep
import BlockFlow.Ipm.Nonlinear.Native.Sampler.BitValue

/-!
# One actual bit read and radix-two accumulator update

The caller's read-only tape array holds natural-coded replay bits.
The native loop reads a single bit at its runtime cursor, doubles
both the word accumulator and its denominator, and advances the
cursor. No table of mathematical draws is materialized.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Digits
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Gen BinaryReplay

/-- The physical reserved tape prefix contains the exact public
binary replay digits. On a canonical public bit tape this is its
original zero/one cell representation. -/
def TapeRep (B len : Nat) (xs : List Nat) (t : Memory) : Prop :=
  ∀ i<len, t.read (B+i)=((read xs i).val:ℝ)

-- Sketch: A bank-only frame does not affect the read-only bit array.
theorem TapeRep.frame {r B len : Nat} {xs : List Nat} {t u : Memory}
    (h : TapeRep B len xs t) (hf : PreservesOutside t u (registers r).contains)
    (hB : r+16≤B) : TapeRep B len xs u :=
  fun i hi => (hf _ (bank_outside r _ (by omega))).trans (h i hi)

/-- The two retained controls are the public word width and the
first word of a pair. They survive an entire individual word read. -/
structure Ready (s : State) (B i k a D b : Nat) (saved : ℝ) : Prop where
  base : s 0=(B:ℝ)
  cursor : s 1=(i:ℝ)
  fuel : s 2=(k:ℝ)
  accum : s 3=(a:ℝ)
  denom : s 4=(D:ℝ)
  one : s 5=1
  two : s 6=2
  zero : s 7=0
  width : s 10=(b:ℝ)
  first : s 11=saved

def addressLine : Lines := [.binary 8 .add 0 1]

def advance : Lines :=
  [.binary 3 .mul 3 6, .binary 3 .add 3 9, .binary 4 .mul 4 6,
   .binary 1 .add 1 5, .binary 2 .sub 2 5]

/-- One physical digit read, charged at seven instructions. -/
def step : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq (emit addressLine) (readCell 9 8)) (emit advance)

-- Sketch: The cursor and tape base are exact natural addresses.
theorem prepared {s : State} {B i k a D b : Nat} {saved : ℝ}
    (hs : Ready s B i k a D b saved) :
    (run addressLine s) 8=((B+i:Nat):ℝ) := by
  simp +decide [addressLine,Descend.read_step,Step.target,Step.value,evalOp,
    hs.base,hs.cursor,Nat.cast_add]

-- Sketch: Five exact native operations implement one radix-two
-- accumulation and denominator doubling while reducing fuel.
theorem advanced {s : State} {B i k a D b : Nat} {saved : ℝ}
    (hs : Ready s B i (k+1) a D b saved) (digit : Nat) :
    Ready (run advance (Function.update (run addressLine s) (9:Fin 16) (digit:ℝ)))
      B (i+1) k (2*a+digit) (2*D) b saved := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [addressLine,advance,Descend.read_step,Step.target,Step.value,evalOp,
      Function.update_apply,hs.base,hs.cursor,hs.fuel,hs.accum,hs.denom,hs.one,hs.two,
      hs.zero,hs.width,hs.first,Nat.cast_add,Nat.cast_mul,mul_comm]

-- Sketch: Compute the address, perform the actual bit load and
-- advance the controls. Every write is local to the register bank.
theorem step_runs (r : Nat) {s : State} {B i k a D b len : Nat} {saved : ℝ}
    {xs : List Nat} {t : Memory}
    (hs : Ready s B i (k+1) a D b saved) (hB : r+16≤B) (hi : i<len)
    (ht : (registers r).Rep s t) (hrep : TapeRep B len xs t) :
    ∃ v u, (step r).Runs sem t u 7 ∧ (registers r).Rep v u ∧
      Ready v B (i+1) k (2*a+(read xs i).val) (2*D) b saved ∧
      PreservesOutside t u (registers r).contains := by
  obtain ⟨q,hq,hprep,hframe⟩ := emit_runs addressLine s r t ht
  obtain ⟨z,hz,hread,hframe'⟩ := readCell_runs r (B+i) (run addressLine s) q hprep 9 8 (prepared hs)
  have hbit : q.read (B+i)=((read xs i).val:ℝ) :=
    (hframe _ (bank_outside r _ (by omega))).trans (hrep i hi)
  rw [hbit] at hread
  obtain ⟨u,hu,hstate,hrest⟩ := emit_runs advance
    (Function.update (run addressLine s) (9:Fin 16) ((read xs i).val:ℝ)) r z hread
  exact ⟨_,u,(hq.thenDo hz).thenDo hu,hstate,advanced hs _,fun j hj =>
    (hrest j hj).trans ((hframe' j hj).trans (hframe j hj))⟩

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Digits
