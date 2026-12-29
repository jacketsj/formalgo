import BlockFlow.Applications.Circuit.Precision.Ratio.Normalize

/-! # Widths of rational literals and input words -/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
open Engine.FixedGrid Engine.Library Precision.Physical.Width

-- Proof-only completion on all real literals. On every rational
-- value the compiled converter has exactly the same word encoding.
noncomputable def literalRound (b : ℕ) (x : ℝ) : Words := pack (encode b x)

theorem literal_valid (b : ℕ) (x : ℝ) : Valid b (literalRound b x) ∧
    real b (literalRound b x)=floatingRound b x := by
  refine ⟨?_,?_⟩
  · by_cases hx : x≤0
    · simp [literalRound,encode,hx,pack,Valid]
    · exact Or.inr (encode_bounds b x (lt_of_not_ge hx))
  · unfold literalRound real floatingRound
    rw [model_pack]

theorem convert_real (b n d : Nat) :
    Valid b (convert (scale b,n,d)) ∧
      real b (convert (scale b,n,d))=floatingRound b ((n:ℝ)/d) := by
  rw [convert_pack]
  exact literal_valid _ _

theorem div_exponent_bound (x : Input) :
    magnitude (divWords x).1 ≤ magnitude x.2.1.1 + magnitude x.2.2.1 + 1 := by
  unfold divWords finish divRequest
  dsimp only
  split
  · simp [zeroRequest,magnitude]
  · split
    · exact (sub_magnitude _ _).trans (Nat.le_add_right _ _)
    · exact (sub_magnitude _ _).trans (Nat.add_le_add_right (sub_magnitude _ _) _)

theorem exponent_bound (x : RatInput) :
    magnitude (convert x).1 ≤ x.2.1.log2 + x.2.2.log2 + 1 := by
  unfold convert
  dsimp only
  refine (div_exponent_bound _).trans ?_
  unfold aligned
  split <;> simp [magnitude]

-- Sketch: valid mantissa and canonical exponent follow from exact
-- encoding, while the stored exponent magnitude follows directly
-- from the two input logarithms, never from the decoded real value.
theorem convert_width (b W n d : Nat) (hn : n≤2^W) (hd : d≤2^W) :
    LeafWidth b (2*W+1) (convert (scale b,n,d)) := by
  have hc := (convert_real b n d).1
  have he := exponent_bound (scale b,n,d)
  have h1 : n.log2 ≤ W := by simpa [← Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hn
  have h2 : d.log2 ≤ W := by simpa [← Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hd
  refine ⟨hc,?_,?_,by dsimp only at he; omega⟩
  · rw [convert_pack]
    unfold pack integerParts
    split <;> simp [canonical]
  · intro hz
    rw [convert_pack] at hz ⊢
    have h : ((n:ℝ)/d)≤0 := by
      by_contra! hp
      have hh := (encode_bounds b _ hp).1
      change (encode b ((n:ℝ)/d)).mantissa=0 at hz
      rw [hz] at hh
      unfold scale at hh
      have hp : 0<2^b := by positivity
      omega
    simp [encode,h,pack,integerParts]

def inputWords {J : ℕ} (b : ℕ) (n d : Fin J→Nat) (j : Fin J) : Words :=
  convert (scale b,n j,d j)

theorem input_rep {J : ℕ} (b : ℕ) (n d : Fin J→Nat) (x : Fin J→ℝ)
    (hx : ∀ j, x j=(n j:ℝ)/d j) :
    LeafRep b (literalRound b) (inputWords b n d) x := by
  refine ⟨fun a _=>literal_valid b a,fun j=>?_⟩
  rw [hx]
  exact convert_real b (n j) (d j)

-- Literal values are nonnegative rationals in the input. Preserve
-- the exact literal at each constant vertex under the global
-- mathematical completion used by LeafRep.
def RationalLiterals {J : ℕ} (W : ℕ) : {n : ℕ} → DAG J n → Prop
  | _, .empty => True
  | _, .snoc d g => RationalLiterals W d ∧
    match g with
    | .constant a _ => ∃ n d : Nat, n≤2^W ∧ d≤2^W ∧ a=(n:ℝ)/d
    | _ => True

theorem literal_widths {J n : ℕ} (b W : ℕ) (dag : DAG J n) (h : RationalLiterals W dag) :
    LiteralWidths b (2*W+1) (literalRound b) dag := by
  induction dag with
  | empty => trivial
  | snoc d g ih =>
    refine ⟨ih h.1,?_⟩
    cases g with
    | constant a ha =>
      obtain ⟨n,d,hn,hd,he⟩ := h.2
      change LeafWidth b (2*W+1) (literalRound b a)
      rw [he]
      change LeafWidth b (2*W+1) (pack (encode b ((n:ℝ)/d)))
      rw [← convert_pack]
      exact convert_width b W n d hn hd
    | input => trivial
    | add => trivial
    | mul => trivial
    | div => trivial

end BlockFlow.Applications.Circuit.Precision.FloatWords.Ratio
