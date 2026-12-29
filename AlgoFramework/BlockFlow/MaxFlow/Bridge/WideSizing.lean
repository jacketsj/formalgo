import BlockFlow.MaxFlow.Bridge.WideEnvelope
import BlockFlow.MaxFlow.Bridge.WideInstalled
import MachineKit.Wide.Extraction

/-! # One public stride and clock for the natural simulation

The extracted run has a polynomial value cap and sparse space and
step bounds. Choose a bit-block width L and a common array and clock
limit T before the sampled tape is known.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open Engine Formalgo Formalgo.Lib.IR

-- Sketch: Replace both exponents by their maximum on the base at
-- least one. The coefficient covers tape, time and the logarithm
-- of the value cap, including the constant compiler overhead.
private theorem sizing_factor (K E f A b C d : ℕ) :
    ∃ D j : ℕ, ∀ v : ℕ,
      let L := D * (v + 1) ^ j
      1 ≤ L ∧ C * (v + 1) ^ d ≤ L ∧
      E + (C * (v + 1) ^ d) * f ≤ L ∧ K * A * (v + 1) ^ b ≤ L := by
  let D := 1 + E + C + C * f + K * A
  refine ⟨D, max b d, fun v => ?_⟩
  let N := (v + 1) ^ max b d
  have hN : 1 ≤ N := Nat.pow_pos (by omega)
  have hb : (v + 1) ^ b ≤ N := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hd : (v + 1) ^ d ≤ N := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  change 1 ≤ D * N ∧ C * (v + 1) ^ d ≤ D * N ∧
    E + C * (v + 1) ^ d * f ≤ D * N ∧ K * A * (v + 1) ^ b ≤ D * N
  have h1 : 1 ≤ D * N := Nat.mul_pos (by unfold D; omega) hN
  have h2 : C * (v + 1) ^ d ≤ D * N :=
    (Nat.mul_le_mul_left _ hd).trans (Nat.mul_le_mul_right _ (by unfold D; omega))
  have h3 : E + C * (v + 1) ^ d * f ≤ D * N := by
    have he : E ≤ E * N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left E hN
    have hcf := Nat.mul_le_mul_right f (Nat.mul_le_mul_left C hd)
    rw [show C * N * f = C * f * N by ring] at hcf
    have hD : E + C * f ≤ D := by unfold D; omega
    have hle := Nat.mul_le_mul_right N hD
    rw [Nat.add_mul] at hle
    omega
  have h4 : K * A * (v + 1) ^ b ≤ D * N :=
    (Nat.mul_le_mul_left _ hb).trans (Nat.mul_le_mul_right _ (by unfold D; omega))
  exact ⟨h1, h2, h3, h4⟩

/-- An extracted run with the common public bit width and storage/step
limit. The retained tape prefix includes the exact installed output. -/
def SizedRun (p : Prog) (P : Input) (a L T : ℕ) (xs : List (Fin 2)) : Prop :=
  let x := Code.encode (Value := ℕ) (funded P a xs)
  let y := Code.encode (Value := ℕ) (output call (funded P a xs))
  ∃ (stf : NatState) (k W maxMem maxTape : ℕ),
    NatRun (MachineKit.Portable.flat p) W maxMem maxTape (MachineKit.Wide.initial x) stf k ∧
    k + maxMem + maxTape + y.length ≤ T ∧
    1 < W ∧ W ≤ 2 ^ L ∧ maxMem ≤ W ∧ maxTape ≤ W ∧
    (∀ i, (MachineKit.Wide.initial x).tape i < W) ∧
    3 + 3 * (x.length + y.length) ≤ maxTape ∧
    (∀ i < 3 + 3 * x.length, stf.tape i = (MachineKit.Wide.initial x).tape i) ∧
    (∀ j (hj : j < y.length),
      let base := 3 + 3 * x.length
      stf.tape (base + 3 * j) = 1 ∧
        stf.tape (base + 3 * j + 1) = y[j] ∧
        stf.tape (base + 3 * j + 2) = 0)

-- Sketch: Extract once from the installed portable certificate.
-- For each risk exponent, take the common factor of the sparse
-- step/space bound and the logarithm of the value bound. This
-- fixes the public stride and clock before the tape is observed.
theorem sized_funded :
    ∃ p : Prog, ∀ a : ℕ, ∃ D j : ℕ, ∀ P : Input,
      let L := D * (Pack.labelBits P + 1) ^ j
      let T := (P.m + 1) * L
      1 ≤ L ∧ tapeLength P a ≤ T ∧
      ∀ xs : List (Fin 2), xs.length = tapeLength P a → SizedRun p P a L T xs := by
  obtain ⟨p, budget, cert, hcost⟩ := installed_portable
  obtain ⟨K, E, f, hrun⟩ := MachineKit.Wide.extract cert
  refine ⟨p, fun a => ?_⟩
  obtain ⟨A, b, hA⟩ := hcost a
  obtain ⟨C, d, hC⟩ := funded_scale a
  obtain ⟨D, j, hD⟩ := sizing_factor K E f A b C d
  refine ⟨D, j, fun P => ?_⟩
  let v := Pack.labelBits P
  let L := D * (v + 1) ^ j
  let T := (P.m + 1) * L
  let u := C * (v + 1) ^ d
  obtain ⟨hL, hu, hw, hb⟩ := hD v
  have ht : tapeLength P a ≤ T := by
    have h := (hC P (List.replicate (tapeLength P a) (0 : Fin 2)) (by simp)).2
    exact h.trans (Nat.mul_le_mul_left _ hu)
  refine ⟨hL, ht, fun xs hlen => ?_⟩
  obtain ⟨y, stf, k, W, maxMem, maxTape, hy, hr, hB, hW, hp, hm, htp, hinit, hroom, hpre, hpost⟩ :=
    hrun (funded P a xs)
  change y = output call (funded P a xs) at hy
  subst y
  obtain ⟨hmetric, _⟩ := hC P xs hlen
  have hT : k + maxMem + maxTape + (Code.encode (Value := ℕ) (output call (funded P a xs))).length ≤ T := by
    refine hB.trans ((Nat.mul_le_mul_left K (hA P xs hlen)).trans ?_)
    change K * (A * (P.m + 1) * (v + 1)^b) ≤ (P.m + 1) * L
    rw [show K * (A * (P.m + 1) * (v + 1)^b) = (P.m + 1) * (K * A * (v + 1)^b) by ring]
    exact Nat.mul_le_mul_left _ hb
  have hpower : W ≤ 2 ^ L := by
    calc
      W ≤ E * (inputMetric (funded P a xs) + 2)^f := hW
      _ ≤ E * (2 ^ u)^f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmetric _)
      _ ≤ 2^E * (2 ^ u)^f := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (E + u * f) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hw
  exact ⟨stf, k, W, maxMem, maxTape, hr, hT, hp, hpower, hm, htp, hinit, hroom, hpre, hpost⟩

end BlockFlow.MaxFlow.WordFlow.Installed
