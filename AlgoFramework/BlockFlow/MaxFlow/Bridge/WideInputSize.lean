import BlockFlow.MaxFlow.Bridge.WideInput
import Engine.WordMetricRows
import Engine.WordMetricPairs

/-! # Logarithmic physical words for binary-block inputs

The program table is fixed. The binary bank has linear sparse size
times a polynomial in the original input bits, so its own input
metric only requires a logarithmic physical word width.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open Formalgo Formalgo.Lib.IR Engine Engine.Wide Input.Resource

-- Sketch: The header consists of five scalar cells and the fixed
-- instruction list. The bank contributes its encoded list length.
theorem smallInput_length (p : Prog) (P : Input) (a L T : ℕ) (xs : List (Fin 2)) :
    (Code.encode (Value := ℕ) (smallInput p P a L T xs)).length =
      6 + (Code.encode (Value := ℕ) (VM.table (MachineKit.Portable.flat p))).length +
        (16 + T + T) * L := by
  let q := VM.table (MachineKit.Portable.flat p)
  let b := MachineKit.Wide.seed L T (Code.encode (Value := ℕ) (funded P a xs))
  have hlen := MachineKit.Wide.seed_length L T (Code.encode (Value := ℕ) (funded P a xs))
  change b.length = _ at hlen
  have h := WordMetric.listLength b (k := 1) (fun _ => rfl)
  change ([T] ++ ([0] ++ ([0] ++ ([L] ++ ([T] ++ Code.encode (Value := ℕ) q)))) ++
    Code.encode (Value := ℕ) b).length = 6 + (Code.encode (Value := ℕ) q).length + _
  simp only [List.length_append, List.length_cons, List.length_nil, h, Nat.mul_one, hlen]
  omega

-- Sketch: The static table fits its own input metric. Every bank
-- cell is a bit, and the list header is bounded by the bank length.
theorem smallInput_metric (p : Prog) (P : Input) (a L T : ℕ) (xs : List (Fin 2)) :
    inputMetric (smallInput p P a L T xs) ≤
      7 + inputMetric (VM.table (MachineKit.Portable.flat p)) + (16 + T + T) * L + L + T := by
  let q := VM.table (MachineKit.Portable.flat p)
  let b := MachineKit.Wide.seed L T (Code.encode (Value := ℕ) (funded P a xs))
  let M := 7 + inputMetric q + (16 + T + T) * L + L + T
  change inputMetric (((T, 0, 0, L, T, q), b) : VM.State) ≤ M
  have hT : T ≤ M := by unfold M; omega
  have hL : L ≤ M := by unfold M; omega
  have hz : 0 ≤ M := Nat.zero_le _
  have hq : WordMetric.Fits M q := fun w hw => (le_inputMetric q hw).trans (by unfold M; omega)
  have hb : WordMetric.Fits M b := by
    apply WordMetric.list
    · rw [show b.length = (16 + T + T) * L from MachineKit.Wide.seed_length ..]
      unfold M; omega
    · intro w hw
      apply WordMetric.nat
      exact (MachineKit.Wide.seed_bit L T _ hw).trans (by unfold M; omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.prod (WordMetric.nat hT)
      (WordMetric.prod (WordMetric.nat hz) (WordMetric.prod (WordMetric.nat hz)
        (WordMetric.prod (WordMetric.nat hL) (WordMetric.prod (WordMetric.nat hT) hq))))) hb
  · have h := smallInput_length p P a L T xs
    change (Code.encode (Value := ℕ) (((T, 0, 0, L, T, q), b) : VM.State)).length =
      6 + (Code.encode (Value := ℕ) q).length + (16 + T + T) * L at h
    have hq' := length_le_inputMetric q
    rw [h]
    unfold M
    omega

-- Sketch: Substitute the public clock and width. The two banks
-- contribute a term quadratic in the block width, while the
-- smaller scalar counters are absorbed by the linear term.
private theorem factor_bank (M D j v m : ℕ) :
    let L := D * (v + 1)^j
    let T := (m + 1) * L
    M + (16 + T + T) * L + L + T ≤
      (m + 1) * ((M + 18 * D + 2 * D * D) * (v + 1)^(2*j)) := by
  let S := (v + 1)^j
  let L := D * S
  let T := (m + 1) * L
  have hS : 1 ≤ S := Nat.pow_pos (by omega)
  have hN : S*S = (v + 1)^(2*j) := by rw [Nat.mul_comm 2 j, pow_mul, pow_two]
  have h1 : 1 ≤ S*S := Nat.mul_pos hS hS
  have hS' : S ≤ S*S := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left S hS
  change M + (16 + T + T) * L + L + T ≤ _
  rw [← hN]
  calc
    _ = M + 17 * L + (m + 1) * L + (m + 1) * (2 * D * D * (S*S)) := by unfold T L; ring
    _ ≤ (m + 1) * (M + 18 * L + 2 * D * D * (S*S)) := by
      have h := Nat.mul_le_mul_right (M + 17 * L) (show 1 ≤ m + 1 by omega)
      rw [Nat.one_mul] at h
      rw [show (m + 1) * (M + 18 * L + 2 * D * D * (S*S)) =
        (m + 1) * (M + 17 * L) + (m + 1) * L + (m + 1) * (2 * D * D * (S*S)) by ring]
      omega
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      have hm : M ≤ M * (S*S) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left M h1
      have hs := Nat.mul_le_mul_left (18 * D) hS'
      change M + 18 * (D*S) + _ ≤ _
      rw [Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc 18 D S]
      omega

-- Sketch: A polynomial in v+1 is bounded by an exponential whose
-- exponent is a fixed multiple of v+1; the edge count has the
-- same logarithmic envelope.
private theorem log_bank (E b m v : ℕ) (hm : m + 1 ≤ 2^v) :
    (m + 1) * (E * (v + 1)^b) ≤ 2 ^ ((E + b + 1) * (v + 1)) := by
  have h := Nat.lt_two_pow_self (n := v + 1)
  calc
    _ ≤ 2^v * (2^E * (2^(v + 1))^b) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h.le _))
    _ = 2^(v + (E + (v + 1)*b)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      simp only [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm b (v+1), Nat.mul_add E, Nat.mul_one]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- Every correctly sized public bank needs only logarithmic physical
words and a near-linear encoding length. The estimates are independent
of the values and even of the length of the supplied tape. -/
-- Sketch: Bound the actual encoded input with the static table metric
-- and the allocated binary bank. Then use the original edge-count and
-- label-bit envelope to convert the metric bound to a logarithmic one.
theorem smallInput_size (p : Prog) (D j : ℕ) :
    ∃ C b : ℕ, ∀ (P : Input) (a : ℕ) (xs : List (Fin 2)),
      let L := D * (Pack.labelBits P + 1)^j
      let T := (P.m + 1) * L
      inputMetric (smallInput p P a L T xs) ≤ 2^(C * (Pack.labelBits P + 1)) ∧
      (Code.encode (Value := ℕ) (smallInput p P a L T xs)).length ≤
        (P.m + 1) * (C * (Pack.labelBits P + 1)^b) := by
  let M := 7 + inputMetric (VM.table (MachineKit.Portable.flat p))
  let E := M + 18 * D + 2 * D * D
  refine ⟨E + 2*j + 1, 2*j, fun P a xs => ?_⟩
  let v := Pack.labelBits P
  let L := D * (v + 1)^j
  let T := (P.m + 1) * L
  have hM : inputMetric (smallInput p P a L T xs) ≤ M + (16 + T + T) * L + L + T :=
    smallInput_metric p P a L T xs
  have hpoly := hM.trans (factor_bank M D j v P.m)
  have hm : P.m + 1 ≤ 2^v := (edges_pow P).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  refine ⟨hpoly.trans (log_bank E (2*j) P.m v hm), ?_⟩
  exact (length_le_inputMetric _).trans (hpoly.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (by omega))))

end BlockFlow.MaxFlow.WordFlow.Installed
