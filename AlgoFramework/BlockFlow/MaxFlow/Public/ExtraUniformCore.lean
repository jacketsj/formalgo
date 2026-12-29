import BlockFlow.MaxFlow.Public.ExtraEnvelope
import BlockFlow.MaxFlow.Public.SizeRun

/-! # One uniform public tape, reserve, block width and clock

All coefficients are selected before the instance and its sampled
bits. The tape envelope uses only the original edge span and label
scale; the enlarged reserve and clock cover the same installed
portable program. -/
namespace BlockFlow.MaxFlow.Public.Extra

open Engine Formalgo Formalgo.Lib.IR MachineKit.Control WordFlow Size

-- Sketch: The common polynomial allowance includes the sparse
-- budget and the logarithm of the extracted value bound, with
-- strict room for the original reserve exponent.
private theorem sizing_factor (K E f A b C d : ℕ) :
    ∃ D j : ℕ, ∀ P : Input,
      let v := Pack.labelBits P+1
      let L := D*v^j
      C*v^d<L ∧ E+(C*v^d)*f≤L ∧ K*A*v^b≤L := by
  have hu := monomial_small C d
  have hp := (constant E).add (hu.mul (constant f))
  have hb := monomial_small (K*A) b
  obtain ⟨D,j,h⟩ := ((((constant 1).add hu).add hp).add hb).bound
  refine ⟨D,j,fun P => ?_⟩
  have hP := h P
  dsimp only at hP ⊢
  omega

-- Sketch: Choose the public padding polynomial from the old
-- tape estimate. Extract once from the original portable program.
-- The padded-tape budget and input metric envelope then give
-- a shared bit width and edge-linear allocation/step clock.
theorem sized_funded_of_budget
    (budget : ∀ (a : ℕ) {W N : Input → ℕ}, Small W →
      (∀ P, reserve P a≤W P) → Linear N → (∀ P, tapeLength P a≤N P) →
      ∃ C d : ℕ, ∀ (P : Input) (xs : List (Fin 2)), xs.length=N P →
        total (WordFlow.charge WordFlow.Installed.search.plan) (WordFlow.input P a (2^W P) xs)+1≤
          C*(P.m+1)*(Pack.labelBits P+1)^d) :
    ∃ p : Prog, ∀ a : ℕ, ∃ A b R r D j : ℕ, ∀ P : Input,
      let v := Pack.labelBits P+1
      let N := (P.m+1)*(A*v^b)
      let W := R*v^r
      let L := D*v^j
      let T := (P.m+1)*L
      reserve P a≤W ∧ W<L ∧ tapeLength P a≤N ∧ N≤T ∧
      ∀ xs : List (Fin 2), xs.length=N → Size.SizedRun p P a W L T xs := by
  obtain ⟨p,cert⟩ := WordFlow.portable_certificate Installed.search
  obtain ⟨K,E,f,hrun⟩ := MachineKit.Wide.extract cert
  refine ⟨p,fun a => ?_⟩
  obtain ⟨A,b,ht⟩ := tape_monomial a
  let N := fun P : Input => (P.m+1)*(A*(Pack.labelBits P+1)^b)
  have hn : Linear N := Extra.tape_linear A b
  obtain ⟨R,r,hres⟩ := reserve_monomial a
  let W := fun P : Input => R*(Pack.labelBits P+1)^r
  have hw : Small W := monomial_small R r
  obtain ⟨B,e,hB⟩ := budget a hw hres hn ht
  obtain ⟨C,d,hC⟩ := Extra.input_envelope a hw hn
  obtain ⟨D,j,hD⟩ := sizing_factor K E f B e C d
  refine ⟨A,b,R,r,D,j,fun P => ?_⟩
  let v := Pack.labelBits P+1
  let L := D*v^j
  let T := (P.m+1)*L
  let u := C*v^d
  obtain ⟨hu,hc,hb⟩ := hD P
  obtain ⟨_,ht',hw'⟩ := hC P (List.replicate (N P) (0 : Fin 2)) (by simp)
  refine ⟨hres P,hw'.trans_lt hu,ht P,ht'.trans (Nat.mul_le_mul_left _ hu.le),fun xs hlen => ?_⟩
  let z := WordFlow.input P a (2^W P) xs
  obtain ⟨y,stf,k,cap,maxMem,maxTape,hy,hr,hwork,hcap,hp,hm,htp,hinit,hroom,hpre,hpost⟩ :=
    hrun z
  change y=output Installed.call z at hy
  subst y
  obtain ⟨hmetric,_,_⟩ := hC P xs hlen
  have hT : k+maxMem+maxTape+(Code.encode (Value := ℕ) (output Installed.call z)).length≤T := by
    refine hwork.trans ((Nat.mul_le_mul_left K (hB P xs hlen)).trans ?_)
    change K*(B*(P.m+1)*v^e)≤(P.m+1)*L
    rw [show K*(B*(P.m+1)*v^e)=(P.m+1)*(K*B*v^e) by ring]
    exact Nat.mul_le_mul_left _ hb
  have hpower : cap≤2^L := by
    calc
      cap≤E*(inputMetric z+2)^f := hcap
      _ ≤ E*(2^u)^f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmetric _)
      _ ≤ 2^E*(2^u)^f := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(E+u*f) := by rw [← pow_mul,← pow_add]
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hc
  exact ⟨stf,k,cap,maxMem,maxTape,hr,hT,hp,hpower,hm,htp,hinit,hroom,hpre,hpost⟩

end BlockFlow.MaxFlow.Public.Extra
