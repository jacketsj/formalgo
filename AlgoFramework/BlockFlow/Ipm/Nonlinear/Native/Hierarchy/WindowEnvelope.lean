import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.WindowReplay
import BlockFlow.Impl.Hierarchy.GraphPreambleSize
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Public
import BlockFlow.Impl.Services.RationalGraphWidthGrowth

/-! # Input and work of one call to the shared graph program -/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy

open Engine MachineKit.Control MachineKit.Portable Formalgo Formalgo.Lib.IR
open BlockFlow.Gen BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services BlockFlow.Ipm.Driver PriceRep
open BlockFlow.MaxFlow.WordFlow.Installed

/-- The actual graph request uses the same hierarchy width as the
fixed-grid max-flow program, plus its input-scale reserve. -/
private theorem width_bound (a : ℕ) : ∃ C j : ℕ, ∀ ell, 1≤ell → width ell (a+1)≤C*ell^j := by
  obtain ⟨C,j,h⟩ := graphOperandBits_poly a
  refine ⟨C+61,max j 1,fun ell he => ?_⟩
  have hS : inputDenom ell≤2^(240*ell) := Nat.pow_le_pow_right (by decide) (by omega)
  have hS₀ : 1 ≤ inputDenom ell := Nat.one_le_two_pow
  have hwidth := h ell (inputDenom ell) he hS₀ hS
  change BlockFlow.Impl.Level.hierarchyWidthPolynomial (BlockFlow.Impl.Online.bound ell)
    (gameExponent (a+1)) (graphInputBits (inputDenom ell) ell) ≤ C*ell^j at hwidth
  have hp := Nat.pow_le_pow_right (show 0<ell by omega) (le_max_left j 1)
  have hp' := Nat.pow_le_pow_right (show 0<ell by omega) (le_max_right j 1)
  unfold width
  rw [Nat.add_mul]
  have h1 := hwidth.trans (Nat.mul_le_mul_left C hp)
  have h2 : 60*ell+1≤61*ell^(max j 1) :=
    (show 60*ell+1≤61*ell by omega).trans (Nat.mul_le_mul_left _ (by simpa using hp'))
  omega

-- Sketch: The original sparse rate is jointly polynomial in the
-- public width and the degree-five node price. Substitute its
-- positive-scale width bound.
private theorem rate_bound (a K : ℕ) : ∃ C j : ℕ, ∀ ell, 1≤ell →
    GraphMachine.rate (width ell (a+1)) (K*(width ell (a+1)+1)^5)≤C*ell^j := by
  have hw := PolynomialIn.identity (id : ℕ→ℕ)
  have ha := (PolynomialIn.const (id : ℕ→ℕ) K).mul ((hw.add (PolynomialIn.const id 1)).pow 5)
  obtain ⟨C,p,hC⟩ := (GraphMachine.rate_poly hw ha).bound
  obtain ⟨D,j,hD⟩ := width_bound a
  refine ⟨C*(D+1)^p,j*p,fun ell he => ?_⟩
  have h1 : 1≤ell^j := Nat.one_le_pow _ _ he
  have h : width ell (a+1)+1≤(D+1)*ell^j := by rw [Nat.add_mul]; linarith [hD ell he]
  calc
    _ ≤ C*(width ell (a+1)+1)^p := hC _
    _ ≤ C*((D+1)*ell^j)^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h p)
    _ = _ := by rw [mul_pow,pow_mul]; ring

/-- One allowance for the graph controller, input packet and all
integer fields of that packet. -/
private def coefficient (ell a K : ℕ) : ℕ :=
  3*GraphMachine.rate (width ell (a+1)) (K*(width ell (a+1)+1)^5) +
    7*hierarchyPolynomial (BlockFlow.Impl.Online.bound ell) (a+1) +
    width ell (a+1)+ 36*ell+gameExponent (a+1)+100

-- Sketch: Enlarge the three component monomials and the linear
-- terms to the greatest of their exponents and one.
private theorem coefficient_bound (a K : ℕ) : ∃ C j : ℕ, ∀ ell, 1≤ell →
    coefficient ell a K ≤ C*(ell+1)^j := by
  obtain ⟨A,p,hA⟩ := rate_bound a K
  obtain ⟨B,q,hB⟩ := polylog_online _ (Tape.Installed.hierarchyPolynomial_polylog a)
  obtain ⟨D,r,hD⟩ := width_bound a
  let j := max (max p q) (max r 1)
  refine ⟨3*A+7*B+D+36+gameExponent (a+1)+100,j,fun ell he => ?_⟩
  have hpow (k : ℕ) (hk : k≤j) : ell^k≤(ell+1)^j :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hk)
  have hp := hpow p (le_max_left p q |>.trans (le_max_left _ _))
  have hq := hpow q (le_max_right p q |>.trans (le_max_left _ _))
  have hr := hpow r (le_max_left r 1 |>.trans (le_max_right _ _))
  have h1 : ell≤(ell+1)^j := by simpa using hpow 1 (le_max_right r 1 |>.trans (le_max_right _ _))
  have h0 : 1≤(ell+1)^j := Nat.one_le_pow _ _ (by omega)
  unfold coefficient
  have hA' := Nat.mul_le_mul_left 3 ((hA ell he).trans (Nat.mul_le_mul_left A hp))
  have hB' := Nat.mul_le_mul_left 7 ((hB ell he).trans (Nat.mul_le_mul_left B hq))
  have hD' := (hD ell he).trans (Nat.mul_le_mul_left D hr)
  rw [← Nat.mul_assoc] at hA' hB'
  have h1' := Nat.mul_le_mul_left 36 h1
  have h0' := Nat.mul_le_mul_left (gameExponent (a+1)) h0
  have h0'' := Nat.mul_le_mul_left 100 h0
  rw [Nat.mul_one] at h0' h0''
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

-- Sketch: charge source_length including the local tape, graph_price
-- and the actual graph input metric. Use the public logarithmic width
-- and the split graph dimension bounds for one common polynomial.
theorem window_envelope (a : ℕ) :
    ∃ C j : ℕ, ∀ {I : BlockInstance} (d : Problem I) (X : I.Coord → ℝ)
        (_ : InRange I d.R X) (xs : List ℕ) (i : ℕ),
      let ell := scaleBits d.R
      let N := Tape.Installed.installedHierarchyBudget d a
      let ws := BinaryReplay.window xs i N
      let W := width ell (a+1)
      let z := graphInput (splitGraph I.G) (numerators d X) (cutSize d.R) (a+1) ell W ws 0
      let L := C * (ell+1)^j
      W ≤ L ∧ (words z).length = 6*I.m+N+11 ∧
        total graphRegion.plan.cost z + 1 ≤ (I.m+1)*L ∧ inputMetric z + 2 ≤ 2^L := by
  obtain ⟨K,hK⟩ := graph_price
  obtain ⟨C,j,hC⟩ := coefficient_bound a K
  refine ⟨C,j,?_⟩
  intro I d X hX xs i
  let ell := scaleBits d.R
  let N := Tape.Installed.installedHierarchyBudget d a
  let ws := BinaryReplay.window xs i N
  let W := width ell (a+1)
  let B := cutSize d.R
  let H := hierarchyPolynomial B (a+1)
  let r := gameExponent (a+1)
  let S := inputDenom ell
  let z := graphInput (splitGraph I.G) (numerators d X) B (a+1) ell W ws 0
  let L := C*(ell+1)^j
  let P := coefficient ell a K
  let rate := GraphMachine.rate W (K*(W+1)^5)
  have he : 1≤ell := scaleBits_pos d.data.two_le
  have hP : P≤L := hC ell he
  have hP_eq : P=3*rate+7*H+W+36*ell+r+100 := rfl
  have hW : W≤L := by omega
  let e := hX.envelope d.data.two_le d.size
  have hV : I.n+I.m≤B := e.vertices
  have hE : I.m+I.m≤B := e.edges
  have hME : I.m+I.m≤2*(I.n+I.m) := by omega
  have hu : ∀ e,numerators d X e≤B+1 := fun e => (numerator_bounds d X hX e).2.2.2
  have hm : 1≤I.m := by exact_mod_cast d.edges
  have hn := Work.size_le d.connected hm
  have hz : (words z).length=6*I.m+N+11 := by
    change (words (GraphPreambleWords.sourceInput (splitGraph I.G) B r ell S (2^W)
      (numerators d X) ws 0)).length=_
    rw [GraphPreambleWords.source_length,BinaryReplay.window_length]
    omega
  have hprice := hK (splitGraph I.G) (numerators d X) ell (a+1) ws 0 hV hE hME hu
  change graphRegion.plan.cost z≤(I.n+I.m+1)*rate at hprice
  have hp : graphRegion.plan.cost z≤(I.m+1)*(3*rate) := by
    calc
      _ ≤ (3*(I.m+1))*rate := hprice.trans (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have hN : N=H*(1+(I.n+I.m)+2*(I.m+I.m)) := rfl
  have hN' : N≤(I.m+1)*(7*H) := by
    rw [hN]
    calc
      _ ≤ H*(7*(I.m+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have htime : total graphRegion.plan.cost z+1≤(I.m+1)*L := by
    unfold total
    rw [hz]
    have h0 : 6*I.m+13≤(I.m+1)*100 := by omega
    calc
      _ ≤ (I.m+1)*(3*rate)+(I.m+1)*(7*H)+(I.m+1)*100 := by omega
      _ = (I.m+1)*(3*rate+7*H+100) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  let w := W+H+36*ell+r+5
  have hw : w+5≤L := by unfold w; omega
  have hB : B=2^(35*ell) := rfl
  have hB' : B+1≤2^(35*ell+1) := by
    rw [hB,pow_succ]
    have hpos : 1≤(2:ℕ)^(35*ell) := Nat.one_le_two_pow
    omega
  have hB'' : B+1≤2^w := hB'.trans (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have hdim : 1+(I.n+I.m)+2*(I.m+I.m)≤2^(35*ell+2) := by
    rw [pow_add]
    change _≤(2:ℕ)^(35*ell)*4
    have hpos : 1≤(2:ℕ)^(35*ell) := Nat.one_le_two_pow
    omega
  have hNbits : N≤2^w := by
    rw [hN]
    calc
      _ ≤ (2:ℕ)^H * 2^(35*ell+2) := Nat.mul_le_mul Nat.lt_two_pow_self.le hdim
      _ = 2^(H+(35*ell+2)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have hr : r≤2^w := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have he' : ell≤2^w := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have hSb : S≤2^w := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have hWb : 2^W≤2^w := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have hb : B≤2^w := (Nat.le_succ B).trans hB''
  have hlen : ws.length≤2^w := by
    change (BinaryReplay.window xs i N).length≤2^w
    rw [BinaryReplay.window_length]
    exact hNbits
  have hbit : ∀ v∈ws,v≤2^w := fun v hv =>
    (show v≤1 from by have h := BinaryReplay.window_bit xs i N v hv; omega).trans Nat.one_le_two_pow
  have hmetric := GraphPreambleWords.source_metric_le (splitGraph I.G) (numerators d X) ws 0
    hb hr he' hSb hWb (hV.trans hb) (hE.trans hb) (fun e => (hu e).trans hB'') hlen hbit (Nat.zero_le _)
  change inputMetric z≤2^(w+4) at hmetric
  have hplus : inputMetric z+2≤2^(w+5) := by
    rw [show w+5=w+4+1 by omega,pow_succ]
    have h2 : 2≤(2:ℕ)^(w+4) := by
      change (2:ℕ)^1≤(2:ℕ)^(w+4)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hW,hz,htime,hplus.trans (Nat.pow_le_pow_right (by decide) hw)⟩

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
