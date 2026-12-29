import MachineKit.SumGrowth

/-! Polynomial aggregate charges over lists, using the lengths and values
already measured by their encoded input metric. -/
namespace MachineKit.Control.Growth
open Formalgo Formalgo.Lib.IR

variable {A X : Type} [Code A Nat]

private theorem metric_le_of_bounds (a : A) (cap : Nat)
    (hlen : (Code.encode (Value := Nat) a).length ≤ cap)
    (hword : ∀ w ∈ Code.encode (Value := Nat) a, w ≤ cap) : inputMetric a ≤ cap :=
  List.foldrRecOn (motive := fun n => n ≤ cap) _ Nat.max hlen
    (fun _ ih w hw => max_le (hword w hw) ih)

/-- An element's encoded words form a sublist of the encoded input list. -/
theorem metric_mem_le {a : A} {xs : List A} (ha : a ∈ xs) :
    inputMetric a ≤ inputMetric xs := by
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem ha
  have hsub : List.Sublist (Code.encode (Value := Nat) a)
      (Code.encode (Value := Nat) (pre ++ a :: rest)) := by
    change List.Sublist (Code.encode (Value := Nat) a)
      ((pre ++ a :: rest).length :: (pre ++ a :: rest).flatMap Code.encode)
    rw [List.flatMap_append, List.flatMap_cons]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).cons _
  exact metric_le_of_bounds a _ (hsub.length_le.trans (length_le_inputMetric _))
    (fun _ hw => le_inputMetric _ (hsub.subset hw))

/-- Encoding a pair concatenates the two encodings. -/
theorem metric_pair_le [Code X Nat] (x : X) (a : A) :
    inputMetric (x, a) ≤ inputMetric x + inputMetric a := by
  apply metric_le_of_bounds (x, a)
  · change (Code.encode (Value := Nat) x ++ Code.encode (Value := Nat) a).length ≤ _
    simpa only [List.length_append] using
      Nat.add_le_add (length_le_inputMetric x) (length_le_inputMetric a)
  · intro w hw
    change w ∈ Code.encode (Value := Nat) x ++ Code.encode (Value := Nat) a at hw
    rcases List.mem_append.mp hw with hx | ha
    · exact (le_inputMetric x hx).trans (Nat.le_add_right _ _)
    · exact (le_inputMetric a ha).trans (Nat.le_add_left _ _)

private theorem listLength_le (xs : List A) : xs.length ≤ inputMetric xs :=
  le_inputMetric xs (by change xs.length ∈ xs.length :: xs.flatMap Code.encode; simp)

omit [Code A Nat] in
private theorem sum_le_mul (xs : List A) (f : A → Nat) (cap : Nat)
    (bound : ∀ a ∈ xs, f a ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  by_cases h : xs.map f = []
  · simp [h]
  · have hm : (xs.map f).max h ≤ cap := by
      obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.max_mem h)
      rw [← he]
      exact bound a ha
    calc
      (xs.map f).sum ≤ (xs.map f).max h * (xs.map f).length :=
        List.sum_le_max_mul_length_nat h
      _ ≤ xs.length * cap := by
        rw [List.length_map, Nat.mul_comm xs.length cap]
        exact Nat.mul_le_mul_right _ hm

/-- A polynomial charge per element induces a polynomial charge per list. -/
instance listSum (f : A → Nat) [h : Growth f] :
    Growth (fun xs : List A => (xs.map f).sum) := by
  obtain ⟨C, d, hc⟩ := h.bound
  refine ⟨⟨C, d + 1, fun xs => ?_⟩⟩
  let m := inputMetric xs + 2
  calc
    (xs.map f).sum ≤ xs.length * (C * m^d) := by
      apply sum_le_mul
      intro a ha
      exact (hc a).trans (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_left (Nat.add_le_add_right (metric_mem_le ha) 2) d))
    _ ≤ m * (C * m^d) := Nat.mul_le_mul_right _
      ((listLength_le xs).trans (Nat.le_add_right _ _))
    _ = C * m^(d + 1) := by rw [Nat.pow_succ]; ac_rfl

instance listSumNat : Growth (fun xs : List Nat => xs.sum) := by
  have h := listSum (fun n : Nat => n)
  simpa using h

/-- A list computed from an input may be charged by a polynomial fee in
both the original input and each item, provided its encoded metric grows
polynomially. -/
theorem listSumWith [Code X Nat] (items : X → List A) (fee : X → A → Nat)
    [Growth (fun x : X => inputMetric (items x))]
    [hfee : Growth (fun z : X × A => fee z.1 z.2)] :
    Growth (fun x => ((items x).map (fee x)).sum) := by
  obtain ⟨C, d, hc⟩ := hfee.bound
  let cap (x : X) := C * (inputMetric x + inputMetric (items x) + 2)^d
  letI : Growth cap := by
    dsimp [cap]
    infer_instance
  apply Growth.of_le (g := fun x => inputMetric (items x) * cap x)
  intro x
  calc
    ((items x).map (fee x)).sum ≤ (items x).length * cap x := by
      apply sum_le_mul
      intro a ha
      have hm := (metric_pair_le x a).trans
        (Nat.add_le_add_left (metric_mem_le ha) (inputMetric x))
      exact (hc (x, a)).trans (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) d))
    _ ≤ inputMetric (items x) * cap x := Nat.mul_le_mul_right _ (listLength_le _)

/-- Sum a projected list of natural numbers, preserving its metric bound. -/
instance (priority := low) projectedSum [Code X Nat] (u : X → List Nat) [h : MetricPath u] :
    Growth (fun x => (u x).sum) :=
  Growth.comp (fun xs : List Nat => xs.sum) u h.le

/-- A projected list may also be traversed with an input-dependent fee. -/
instance (priority := low) projectedMapSum [Code X Nat] (u : X → List A)
    (fee : X → A → Nat) [MetricPath u] [Growth (fun z : X × A => fee z.1 z.2)] :
    Growth (fun x => ((u x).map (fee x)).sum) :=
  listSumWith u fee

end MachineKit.Control.Growth
