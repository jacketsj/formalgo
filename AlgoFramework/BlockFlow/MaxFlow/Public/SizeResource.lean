import BlockFlow.MaxFlow.Bridge.WideInstalled

/-! # Polynomial allowances including original labels

The explicit reserve may depend on the original label range, even
though every internal geometric bound uses the packed graph. Keep
the leading sparse factor separate from the polynomial allowance.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Engine

abbrev Small := PolynomialIn Pack.labelBits

def Linear (f : Input → ℕ) : Prop :=
  ∃ g, Small g ∧ ∀ P, f P ≤ (P.m + 1) * g P

variable {f g : Input → ℕ}

theorem liftSmall (h : Input.Resource.Small f) : Small f := by
  obtain ⟨C, d, hc⟩ := h.bound
  exact ⟨C, d, fun P => (hc P).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) _) _))⟩

theorem liftLinear (h : Input.Resource.Linear f) : Linear f := by
  obtain ⟨g, hg, hh⟩ := h
  exact ⟨g, liftSmall hg, hh⟩

theorem constant (c : ℕ) : Small (fun _ => c) := PolynomialIn.const _ c

theorem ofSmall (h : Small f) : Linear f :=
  ⟨f, h, fun P => Nat.le_mul_of_pos_left (f P) (Nat.succ_pos P.m)⟩

theorem fixed (c : ℕ) : Linear (fun _ => c) := ofSmall (constant c)

theorem Linear.mono (h : Linear f) (hg : ∀ P, g P ≤ f P) : Linear g := by
  obtain ⟨u, hu, hf⟩ := h
  exact ⟨u, hu, fun P => (hg P).trans (hf P)⟩

theorem Linear.add (hf : Linear f) (hg : Linear g) : Linear (fun P => f P + g P) := by
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨v, hv, hgv⟩ := hg
  exact ⟨_, hu.add hv, fun P => by rw [Nat.mul_add]; exact Nat.add_le_add (hfu P) (hgv P)⟩

theorem Linear.mul (hf : Linear f) (hg : Small g) : Linear (fun P => f P * g P) := by
  obtain ⟨u, hu, hfu⟩ := hf
  exact ⟨_, hu.mul hg, fun P => by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (hfu P)⟩

theorem Linear.left (hf : Small f) (hg : Linear g) : Linear (fun P => f P * g P) := by
  simpa only [Nat.mul_comm] using hg.mul hf

theorem Linear.scale (hf : Linear f) (k : ℕ) : Linear (fun P => k * f P) :=
  Linear.left (constant k) hf

theorem Linear.bound (h : Linear f) :
    ∃ C d : ℕ, ∀ P : Input, f P ≤ C * (P.m + 1) * (Pack.labelBits P + 1)^d := by
  obtain ⟨g, hg, hfg⟩ := h
  obtain ⟨C, d, hb⟩ := hg.bound
  refine ⟨C, d, fun P => (hfg P).trans ?_⟩
  rw [Nat.mul_comm C (P.m+1), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hb P)

end BlockFlow.MaxFlow.Public.Size
