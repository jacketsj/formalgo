import Formalgo.Lib.IR.Specification
import Mathlib.Data.Nat.Size

/-! Polynomial envelopes for natural-valued resource budgets. -/

namespace MachineKit.Control
open Formalgo Formalgo.Lib.IR

/-- A budget admits a polynomial upper bound in the encoded input metric. -/
class Growth {A : Type} [Code A Nat] (cost : A → Nat) : Prop where
  bound : ∃ C d : Nat, ∀ x, cost x ≤ C * (inputMetric x + 2)^d

namespace Growth

variable {A B : Type} [Code A Nat]

theorem of_le {f g : A → Nat} [h : Growth g] (le : ∀ x, f x ≤ g x) :
    Growth f := by
  obtain ⟨C, d, hg⟩ := h.bound
  exact ⟨⟨C, d, fun x => (le x).trans (hg x)⟩⟩

instance metric : Growth (inputMetric (Input := A)) where
  bound := ⟨1, 1, fun _ => by simp⟩

instance constant (n : Nat) : Growth (fun _ : A => n) where
  bound := ⟨n, 0, fun _ => by simp⟩

instance identity : Growth (fun n : Nat => n) where
  bound := ⟨1, 1, fun n => by
    have hn := le_inputMetric n (n := n) (by change n ∈ [n]; simp)
    simpa using hn.trans (Nat.le_add_right (inputMetric n) 2)⟩

instance length : Growth (fun xs : List A => xs.length) where
  bound := ⟨1, 1, fun xs => by
    have h := le_inputMetric xs (n := xs.length) (by
      change xs.length ∈ xs.length :: xs.flatMap Code.encode
      simp)
    simpa using h.trans (Nat.le_add_right (inputMetric xs) 2)⟩

private theorem foldr_max_le (xs : List Nat) {init b : Nat} (hinit : init ≤ b)
    (hmem : ∀ n ∈ xs, n ≤ b) : xs.foldr max init ≤ b := by
  induction xs with
  | nil => exact hinit
  | cons a rest ih =>
    exact max_le (hmem a (by simp)) (ih (fun n hn => hmem n (by simp [hn])))

private theorem metric_le_of_sublist [Code B Nat] (x : A) (y : B)
    (h : List.Sublist (Code.encode (Value := Nat) x) (Code.encode (Value := Nat) y)) :
    inputMetric x ≤ inputMetric y :=
  foldr_max_le _ (h.length_le.trans (length_le_inputMetric y))
    (fun _ hn => le_inputMetric y (h.subset hn))

/-- A metric-nonincreasing map preserves polynomial growth. -/
theorem comp [Code B Nat] (f : A → Nat) [h : Growth f] (u : B → A)
    (le : ∀ x, inputMetric (u x) ≤ inputMetric x) :
    Growth (fun x => f (u x)) := by
  obtain ⟨C, d, hf⟩ := h.bound
  refine ⟨⟨C, d, fun x => (hf _).trans (Nat.mul_le_mul_left C ?_)⟩⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (le x) 2) d

theorem fst [Code B Nat] (f : A → Nat) [Growth f] :
    Growth (fun x : A × B => f x.1) :=
  comp f Prod.fst (fun x => metric_le_of_sublist x.1 x (List.sublist_append_left _ _))

theorem snd [Code B Nat] (f : B → Nat) [Growth f] :
    Growth (fun x : A × B => f x.2) :=
  comp f Prod.snd (fun x => metric_le_of_sublist x.2 x (List.sublist_append_right _ _))

/-- A projection path into an input preserves the input metric. -/
class MetricPath [Code B Nat] (u : A → B) : Prop where
  le : ∀ x, inputMetric (u x) ≤ inputMetric x

namespace MetricPath

variable {C : Type} [Code B Nat] [Code C Nat]

instance identity : MetricPath (fun x : A => x) := ⟨fun _ => le_rfl⟩

instance fstDirect : MetricPath (@Prod.fst B C) :=
  ⟨fun x => metric_le_of_sublist x.1 x (List.sublist_append_left _ _)⟩

instance sndDirect : MetricPath (@Prod.snd B C) :=
  ⟨fun x => metric_le_of_sublist x.2 x (List.sublist_append_right _ _)⟩

instance fst (u : A → B × C) [h : MetricPath u] :
    MetricPath (fun x => (u x).1) :=
  ⟨fun x => (fstDirect.le (u x)).trans (h.le x)⟩

instance snd (u : A → B × C) [h : MetricPath u] :
    MetricPath (fun x => (u x).2) :=
  ⟨fun x => (sndDirect.le (u x)).trans (h.le x)⟩

end MetricPath

instance (priority := low) projectedNat (u : A → Nat) [h : MetricPath u] : Growth u :=
  comp (fun n : Nat => n) u h.le

instance projectedLength [Code B Nat] (u : A → List B) [h : MetricPath u] :
    Growth (fun x => (u x).length) :=
  comp (fun xs : List B => xs.length) u h.le

instance projectedMetric [Code B Nat] (u : A → B) [h : MetricPath u] :
    Growth (fun x => inputMetric (u x)) :=
  comp inputMetric u h.le

variable {f g : A → Nat}

instance add [hf : Growth f] [hg : Growth g] : Growth (fun x => f x + g x) where
  bound := by
    obtain ⟨C, d, hC⟩ := hf.bound
    obtain ⟨D, e, hD⟩ := hg.bound
    refine ⟨C + D, d + e, fun x => ?_⟩
    let m := inputMetric x + 2
    have hm : 0 < m := by omega
    calc
      f x + g x ≤ C * m^d + D * m^e := Nat.add_le_add (hC x) (hD x)
      _ ≤ C * m^(d+e) + D * m^(d+e) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hm (Nat.le_add_right _ _)))
          (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hm (Nat.le_add_left _ _)))
      _ = (C + D) * m^(d+e) := (Nat.add_mul _ _ _).symm

instance mul [hf : Growth f] [hg : Growth g] : Growth (fun x => f x * g x) where
  bound := by
    obtain ⟨C, d, hC⟩ := hf.bound
    obtain ⟨D, e, hD⟩ := hg.bound
    refine ⟨C * D, d + e, fun x => ?_⟩
    let m := inputMetric x + 2
    calc
      f x * g x ≤ (C * m^d) * (D * m^e) := Nat.mul_le_mul (hC x) (hD x)
      _ = (C * D) * m^(d+e) := by simp only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]

instance max [Growth f] [Growth g] : Growth (fun x => max (f x) (g x)) :=
  of_le (g := fun x => f x + g x) (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

instance min [Growth f] : Growth (fun x => min (f x) (g x)) :=
  of_le (g := f) (fun _ => min_le_left _ _)

instance sub [Growth f] : Growth (fun x => f x - g x) :=
  of_le (g := f) (fun _ => Nat.sub_le _ _)

instance pow (n : Nat) [hf : Growth f] : Growth (fun x => f x ^ n) where
  bound := by
    obtain ⟨C, d, hC⟩ := hf.bound
    exact ⟨C^n, d*n, fun x => by
      calc
        f x ^ n ≤ (C * (inputMetric x + 2)^d)^n := Nat.pow_le_pow_left (hC x) _
        _ = C^n * (inputMetric x + 2)^(d*n) := by rw [Nat.mul_pow, Nat.pow_mul]⟩

instance size [Growth f] : Growth (fun x => (f x).size) :=
  of_le (g := f) (fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)

instance log (b : Nat) [Growth f] : Growth (fun x => Nat.log b (f x)) :=
  of_le (g := f) (fun _ => Nat.log_le_self _ _)

instance sizeNat : Growth Nat.size :=
  size (f := fun n : Nat => n)

instance log2 [Growth f] : Growth (fun x => Nat.log2 (f x)) :=
  of_le (g := f) (fun x => Nat.log2_le_self (f x))

instance log2Nat : Growth Nat.log2 := log2 (f := fun n : Nat => n)

instance logNat (b : Nat) : Growth (Nat.log b) :=
  log (f := fun n : Nat => n) b

instance addNat (n : Nat) : Growth (fun x : Nat => n + x) :=
  add (f := fun _ => n) (g := fun x => x)

instance mulNat (n : Nat) : Growth (fun x : Nat => n * x) :=
  mul (f := fun _ => n) (g := fun x => x)

instance subNat (n : Nat) : Growth (fun x : Nat => n - x) :=
  sub (f := fun _ => n) (g := fun x => x)

theorem combine [Growth f] [Growth g] :
    ∃ C d : Nat, ∀ x, f x + g x ≤ C * (inputMetric x + 2)^d :=
  (inferInstance : Growth (fun x => f x + g x)).bound

end Growth
end MachineKit.Control
