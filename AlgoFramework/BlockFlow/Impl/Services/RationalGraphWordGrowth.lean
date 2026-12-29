import BlockFlow.Impl.Services.RationalGraphWordTrace
import BlockFlow.Impl.Services.RationalGraphWidthGrowth

/-!
# Near-linear bound for actual graph scalar machine invocations

The concrete finite graph trace supplies word-machine executions
for every arithmetic query. Multiply the measured query count by
the public polynomial per-query bound, then factor out the
original graph incidence size. The fixed exponent is allowed to
depend on the requested failure exponent.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Approx.Level
open BlockFlow.Impl.Finite.RationalService
open Formalgo MachineKit.Portable

-- Sketch: Combine two all-path output assertions on the same
-- method by following each admissible reply simultaneously.
private theorem ensures_and {Q A : Type} {R : Q → Type} {p : Method R A}
    {P Q' : A → Prop} (h : p.Ensures P) (h' : p.Ensures Q') :
    p.Ensures (fun a => P a ∧ Q' a) := by
  induction p with
  | done a => exact ⟨h,h'⟩
  | call q k ih => exact fun x => ih x (h x) (h' x)

-- Sketch: The actual mixed computation has the counted scalar
-- machine time. The already proved structural/query meter bounds
-- that count by the public work polynomial times incidence size.
-- The width-growth theorem absorbs the per-query machine factor.
theorem finiteGraphGrid_word_nearLinear (a : ℕ) :
    ∃ (C d : ℕ) (PC : Type) (_ : Fintype PC)
      (p : BlockFlow.Impl.Finite.RationalService.Program PC),
      ∀ {n m : ℕ} (G : Digraph n m) (num : Fin m → ℕ) (S ell : ℕ),
        1 ≤ ell → 1 ≤ S → S ≤ 2^(240*ell) →
        n ≤ Online.bound ell → m ≤ Online.bound ell →
        (∀ e, |(2:ℚ)^(25*ell)*((num e:ℚ)/S)| ≤ (Online.bound ell : ℚ)+1) →
        (finiteGraphSplitMeasuredM G (fun e => (num e:ℚ)/S) ell a).Ensures (fun out =>
          ∃ value work time, out.1 = value.1 ∧ out.2.2 = work ∧
            MixedCalls p (graphOperandBits ell a (graphInputBits S ell))
              (scaledMeasuredBuilder G (fun e => (num e:ℚ)/S) ell a) value work time ∧
            time ≤ C*ell^d*(1+n+2*m)) := by
  obtain ⟨Cm,PC,inst,p,hword⟩ := finiteGraphGrid_word_trace
  obtain ⟨C,d,hpoly⟩ := finiteGraphArithmeticFee_poly a Cm
  refine ⟨C,d,PC,inst,p,?_⟩
  intro n m G num S ell he hS hS' hn hm hc
  have h := hword G num S ell a hn hm hS hc
  have hw := finiteGraphSplitMeasuredM_work G (fun e => (num e:ℚ)/S) ell a
  refine (ensures_and h hw).weaken ?_
  intro out hout
  obtain ⟨⟨value,work,time,hv,hq,hcalls,htime⟩,hbound⟩ := hout
  have hw' : work ≤ finiteGraphWorkPolynomial ell a * (1+n+2*m) := by omega
  refine ⟨value,work,time,hv,hq,hcalls,?_⟩
  calc
    _ ≤ work*(Cm*(24*graphOperandBits ell a (graphInputBits S ell)+77)) := htime
    _ ≤ (finiteGraphWorkPolynomial ell a*(1+n+2*m))*
      (Cm*(24*graphOperandBits ell a (graphInputBits S ell)+77)) :=
      Nat.mul_le_mul_right _ hw'
    _ = (finiteGraphWorkPolynomial ell a*(Cm*(24*graphOperandBits ell a (graphInputBits S ell)+77)))*
      (1+n+2*m) := by ring
    _ ≤ C*ell^d*(1+n+2*m) := Nat.mul_le_mul_right _ (hpoly ell S he hS hS')

end BlockFlow.Impl.Services
