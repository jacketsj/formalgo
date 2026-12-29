import BlockFlow.MaxFlow.Public.SizeBudget
import BlockFlow.MaxFlow.Public.SizeEnvelope
import BlockFlow.MaxFlow.Public.SizeRun

/-! # Uniform explicit public dimensions

A single installed natural program works at every adequately
funded cap. For each risk exponent, choose a monomial reserve,
then a larger monomial block width and an edge-linear clock.
All choices precede the actual tape and the instance.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Engine Formalgo Formalgo.Lib.IR MachineKit.Control WordFlow

-- Sketch: The sum of the three polynomial allowances and one unit
-- has a uniform monomial envelope. This also provides strict room
-- for the original reserve exponent inside the binary block width.
private theorem sizing_factor (K E f A b C d : ℕ) :
    ∃ D j : ℕ, ∀ P : Input,
      let v := Pack.labelBits P + 1
      let L := D * v^j
      C*v^d < L ∧ E + (C*v^d)*f ≤ L ∧ K*A*v^b ≤ L := by
  have hu := monomial_small C d
  have hp := (constant E).add (hu.mul (constant f))
  have hb := monomial_small (K*A) b
  obtain ⟨D, j, h⟩ := ((((constant 1).add hu).add hp).add hb).bound
  refine ⟨D, j, fun P => ?_⟩
  have hP := h P
  dsimp only at hP ⊢
  omega

/-- A single compiled natural program and explicit monomial
reserve, width, and clock for each public error exponent. -/
-- Sketch: Reuse the installed portable program. Enlarge its cap by
-- the public reserve monomial, price that same program under this
-- reserve, and apply the extracted compiler run with the common
-- polynomial factor for values and steps.
theorem sized_funded :
    ∃ p : Prog, ∀ a : ℕ, ∃ R r D j : ℕ, ∀ P : Input,
      let v := Pack.labelBits P + 1
      let W := R*v^r
      let L := D*v^j
      let T := (P.m+1)*L
      reserve P a ≤ W ∧ W < L ∧ tapeLength P a ≤ T ∧
      ∀ xs : List (Fin 2), xs.length = tapeLength P a → SizedRun p P a W L T xs := by
  obtain ⟨p, cert⟩ := WordFlow.portable_certificate Installed.search
  obtain ⟨K, E, f, hrun⟩ := MachineKit.Wide.extract cert
  refine ⟨p, fun a => ?_⟩
  obtain ⟨R, r, hres⟩ := reserve_monomial a
  let W := fun P : Input => R * (Pack.labelBits P + 1)^r
  have hw : Small W := monomial_small R r
  obtain ⟨A, b, hA⟩ := budget_bound a hw hres
  obtain ⟨C, d, hC⟩ := input_envelope a hw
  obtain ⟨D, j, hD⟩ := sizing_factor K E f A b C d
  refine ⟨R, r, D, j, fun P => ?_⟩
  let v := Pack.labelBits P + 1
  let L := D*v^j
  let T := (P.m+1)*L
  let u := C*v^d
  obtain ⟨hu, hc, hb⟩ := hD P
  obtain ⟨_, ht, hw'⟩ := hC P (List.replicate (tapeLength P a) (0 : Fin 2)) (by simp)
  refine ⟨hres P, hw'.trans_lt hu, ht.trans (Nat.mul_le_mul_left _ hu.le), fun xs hlen => ?_⟩
  let z := WordFlow.input P a (2^W P) xs
  obtain ⟨y, stf, k, cap, maxMem, maxTape, hy, hr, hB, hcap, hp, hm, htp, hinit, hroom, hpre, hpost⟩ :=
    hrun z
  change y = output Installed.call z at hy
  subst y
  obtain ⟨hmetric, _, _⟩ := hC P xs hlen
  have hT : k + maxMem + maxTape + (Code.encode (Value := ℕ) (output Installed.call z)).length ≤ T := by
    refine hB.trans ((Nat.mul_le_mul_left K (hA P xs hlen)).trans ?_)
    change K*(A*(P.m+1)*v^b) ≤ (P.m+1)*L
    rw [show K*(A*(P.m+1)*v^b) = (P.m+1)*(K*A*v^b) by ring]
    exact Nat.mul_le_mul_left _ hb
  have hpower : cap ≤ 2^L := by
    calc
      cap ≤ E*(inputMetric z + 2)^f := hcap
      _ ≤ E*(2^u)^f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmetric _)
      _ ≤ 2^E*(2^u)^f := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(E+u*f) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hc
  exact ⟨stf, k, cap, maxMem, maxTape, hr, hT, hp, hpower, hm, htp, hinit, hroom, hpre, hpost⟩

end BlockFlow.MaxFlow.Public.Size
