import BlockFlow.Applications.Circuit.Precision.FloatWords

/-! Bounded alignment for floating addition. Only the difference of
the two exponents is used. Once that difference exceeds the mantissa
range, the smaller addend is below the next unit of the larger
mantissa. The capped dyadic primitive therefore suffices for every
possible exponent, including arbitrarily large gaps.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid Engine.Library

def ordered (a c : Words) : Words × Words :=
  if Engine.FixedGrid.le c.1 a.1 then (a,c) else (c,a)

theorem ordered_spec (a c : Words) :
    let z := ordered a c
    ((z.1 = a ∧ z.2 = c) ∨ (z.1 = c ∧ z.2 = a)) ∧ integer z.2.1 ≤ integer z.1.1 := by
  have hle : ∀ p q : Parts, Engine.FixedGrid.le p q = true ↔ integer p ≤ integer q := by
    intro p q
    unfold Engine.FixedGrid.le integer
    rw [decide_eq_true_eq]
    omega
  by_cases h : Engine.FixedGrid.le c.1 a.1 = true
  · simp [ordered,h,(hle _ _).mp h]
  · have h' : integer a.1 ≤ integer c.1 := by
      have hh : ¬integer c.1 ≤ integer a.1 := fun hh => h ((hle _ _).mpr hh)
      omega
    simp [ordered,h,h']

def gap (a c : Words) : Nat := (sub a.1 c.1).1

theorem gap_exact (a c : Words) (h : integer c.1 ≤ integer a.1) :
    (gap a c : Int) = integer a.1-integer c.1 := by
  unfold gap sub Engine.FixedGrid.normalize integer at *
  omega

/-- Mantissa alignment with an explicitly supplied positive dyadic
factor. The actual program supplies a capped factor. -/
def aligned (S : Nat) (a c : Words) (q : Nat) : QuotientRequest :=
  let p := a.2*q+c.2
  if a.2=0 then ((c.2,1),c.1) else
  if c.2=0 then ((a.2,1),a.1) else
  if 2*S*q ≤ p then ((p,2*q),add a.1 (1,0)) else ((p,q),a.1)

def alignPowerInput (x : Input) : Nat × Nat :=
  let z := ordered x.2.1 x.2.2
  (gap z.1 z.2,2*x.1)

def addRequest (x : Input) : QuotientRequest :=
  let z := ordered x.2.1 x.2.2
  let p := alignPowerInput x
  aligned x.1 z.1 z.2 (cappedPower p.1 p.2)

def addWords (x : Input) : Words := finish (addRequest x)

/-- Once the alignment factor is at least twice the scale, the
quotient is the larger-exponent mantissa verbatim. This argument
justifies clipping the factor before performing any multiplication. -/
theorem aligned_large (S : Nat) (a c : Words) (q : Nat)
    (hS : 0 < S) (ha : a.2 ≠ 0) (ha' : a.2 < 2*S) (hc : c.2 < 2*S)
    (hq : 2*S ≤ q) : finish (aligned S a c q) = a := by
  by_cases hz : c.2 = 0
  · simp [aligned,finish,ha,hz]
  have hq0 : 0 < q := by omega
  have hp : a.2*q+c.2 < 2*S*q := by
    have hh := Nat.mul_le_mul_right q (show a.2+1 ≤ 2*S by omega)
    rw [Nat.add_mul,one_mul] at hh
    omega
  simp only [aligned,finish,ha,hz,if_false,not_le.mpr hp]
  rw [Nat.mul_comm a.2 q,Nat.mul_add_div hq0,Nat.div_eq_of_lt (show c.2 < q by omega)]
  simp

theorem aligned_request_bits (b : Nat) (a c : Words) (q : Nat)
    (ha : a.2 ≤ 2*scale b) (hc : c.2 ≤ 2*scale b)
    (hq : q ≤ 2*scale b) :
    (aligned (scale b) a c q).1.1 ≤ 2^(2*b+3) := by
  have hS : 1 ≤ scale b := Nat.one_le_two_pow
  have hprod := Nat.mul_le_mul ha hq
  have he : (2*scale b)*(2*scale b)+2*scale b ≤ 2^(2*b+3) := by
    have hbase : (scale b)^2 = 2^(2*b) := by rw [scale,Nat.mul_comm 2 b,Nat.pow_mul]
    rw [Nat.pow_add,← hbase]
    nlinarith only [hS]
  have hp : a.2*q+c.2 ≤ 2^(2*b+3) := (Nat.add_le_add hprod hc).trans he
  have hbase : 2*scale b ≤ 2^(2*b+3) := by omega
  by_cases ha0 : a.2=0
  · simpa [aligned,ha0] using hc.trans hbase
  by_cases hc0 : c.2=0
  · simpa [aligned,ha0,hc0] using ha.trans hbase
  by_cases h : 2*scale b*q ≤ a.2*q+c.2 <;> simpa [aligned,ha0,hc0,h] using hp

theorem add_request_bits (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    (addRequest (scale b,a,c)).1.1 ≤ 2^(2*b+3) := by
  have ha' : a.2 ≤ 2*scale b := by rcases ha with h | h; omega; exact h.2.le
  have hc' : c.2 ≤ 2*scale b := by rcases hc with h | h; omega; exact h.2.le
  unfold addRequest alignPowerInput
  dsimp only
  have h := ordered_spec a c
  rcases h.1 with h | h
  · rw [h.1,h.2]
    exact aligned_request_bits b a c _ ha' hc' (cappedPower_le _ _)
  · rw [h.1,h.2]
    exact aligned_request_bits b c a _ hc' ha' (cappedPower_le _ _)

end BlockFlow.Applications.Circuit.Precision.FloatWords
