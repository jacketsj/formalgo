import BlockFlow.Impl.Fair.TraceBudget
import Engine.RationalRegistersWidth

/-! Pure public arithmetic for the fair routing schedule. Separating
the width formula from the physical callback allows its exact
runtime parameters to be constructed using the source trace bounds.
The callback's existing width definition is linked separately. -/
namespace BlockFlow.Impl.Fair.PairWords.ScheduleFormula

open Engine.RationalWords BlockFlow.Impl.Fair

def initialBits (d l w v k : Nat) :=
  1+(k+1)*Trace.growth d l (Trace.errBits l w) (Trace.paramBits d l w v)

def routingWidth (d l w v r k : Nat) :=
  let B := initialBits d l w v k
  Registers.width B 6+Trace.responseBits d l w (Trace.paramBits d l w v) r B

def fairWidth (l r : Nat) (a : FairCounts) :=
  let B := Trace.fairMassBits l a
  4*B+6+Registers.width (B+B+1) 4+
    routingWidth (B+1) l B B r a.residual+routingWidth B l B B r a.correction

private theorem routingBits_le (d l w v r K t : Nat) (ht : t ≤ 1) :
    routingWidth (d+t) l w v r K ≤ 512*Trace.routeBits d l w v r K := by
  let p := Trace.paramBits d l w v
  let g := Trace.growth d l (Trace.errBits l w) p
  let k := 1+K*g
  let S := 2*k+p+2
  let R := Trace.responseBits d l w p r k
  have hp : Trace.paramBits (d+t) l w v=p+t := by
    unfold p Trace.paramBits Trace.inverseBits
    omega
  have hg : Trace.growth (d+t) l (Trace.errBits l w) (p+t)=g+3*t := by
    unfold g Trace.growth
    omega
  have hg3 : 3 ≤ g := by unfold g Trace.growth; omega
  have hgp : g+3 ≤ 5*p := by
    unfold g p Trace.growth Trace.errBits Trace.paramBits Trace.inverseBits
    omega
  have hgdouble : g+3*t ≤ 2*g := by omega
  have hgs : g+3*t ≤ 5*p := by omega
  let b := initialBits (d+t) l w v K
  have hb : b ≤ 2*k+5*p := by
    unfold b initialBits
    rw [hp,hg,Nat.add_mul,Nat.one_mul]
    have h : K*(g+3*t) ≤ 2*(K*g) :=
      (Nat.mul_le_mul_left K hgdouble).trans_eq (by ring)
    unfold k
    omega
  have h1 : b+1 ≤ 5*S := by unfold S; omega
  have h2 : b+b+1+(p+t)+1 ≤ 12*S := by unfold S; omega
  have hR : R=(r+1)*S+d+(l+Trace.errBits l w)+1 := by
    unfold R Trace.responseBits S
    rw [show k+k+1+p+1=2*k+p+2 by omega]
  have hSR : S ≤ R := by
    have h := Nat.mul_le_mul_right S (show 1 ≤ r+1 by omega)
    rw [Nat.one_mul] at h
    omega
  have hresp : Trace.responseBits (d+t) l w (p+t) r b ≤ 12*R+1 := by
    have h : (r+1)*(b+b+1+(p+t)+1) ≤ 12*((r+1)*S) :=
      (Nat.mul_le_mul_left (r+1) h2).trans_eq (by ring)
    unfold Trace.responseBits
    rw [hR]
    omega
  have hreg : Registers.width b 6 ≤ 320*R := by
    unfold Registers.width
    have h := Nat.mul_le_mul_left 64 (h1.trans (Nat.mul_le_mul_left 5 hSR))
    omega
  change Registers.width b 6+
    Trace.responseBits (d+t) l w (Trace.paramBits (d+t) l w v) r b ≤
      512*(p+R)
  rw [hp]
  omega

theorem width_le_trace (l r : Nat) (a : FairCounts) :
    fairWidth l r a ≤ 512*Trace.fairBits l r a := by
  let B := Trace.fairMassBits l a
  have h1 := routingBits_le B l B B r a.residual 1 (by decide)
  have h2 := routingBits_le B l B B r a.correction 0 (by decide)
  simp only [Nat.add_zero] at h2
  change 4*B+6+Registers.width (B+B+1) 4+
    routingWidth (B+1) l B B r a.residual+
    routingWidth B l B B r a.correction ≤
      512*(4*B+6+Trace.routeBits B l B B r a.residual+Trace.routeBits B l B B r a.correction)
  unfold Registers.width
  omega

end BlockFlow.Impl.Fair.PairWords.ScheduleFormula
