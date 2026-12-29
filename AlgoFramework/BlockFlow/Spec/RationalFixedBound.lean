import BlockFlow.Spec.GridWidthBounds

/-!
# Fixed-depth arithmetic width checks

For public scalar formulas and a constant number of intermediate
expressions, the conservative operation-width lemmas compose
directly. Sparse scans instead use shared denominator invariants.
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Gen

variable {k W : ℕ} {a b : ℚ}

-- Sketch: A checked constant returns its exact rational input.
theorem fixedConst (ha : RatWidth k a) (hk : k ≤ W) :
    WidthBounded W (Method.ask (R := OpRet ℚ) (.const a)) (RatWidth k) :=
  (widthBounded_ask W (.const a) (ha.mono hk) rfl).mono (fun _ h => h.symm ▸ ha)

-- Sketch: Exact addition has the standard two-operand bit bound.
theorem fixedAdd (ha : RatWidth k a) (hb : RatWidth k b) (hk : k ≤ W) :
    WidthBounded W (Method.ask (R := OpRet ℚ) (.add a b)) (RatWidth (4*k+2)) :=
  (widthBounded_ask W (.add a b) ⟨ha.mono hk,hb.mono hk⟩ rfl).mono
    (fun _ h => h.symm ▸ (ha.add hb).mono (by omega))

-- Sketch: Subtraction has the same field-width allowance.
theorem fixedSub (ha : RatWidth k a) (hb : RatWidth k b) (hk : k ≤ W) :
    WidthBounded W (Method.ask (R := OpRet ℚ) (.sub a b)) (RatWidth (4*k+2)) :=
  (widthBounded_ask W (.sub a b) ⟨ha.mono hk,hb.mono hk⟩ rfl).mono
    (fun _ h => h.symm ▸ (ha.sub hb).mono (by omega))

-- Sketch: Multiplication's canonical bound comes from the
-- two product fields.
theorem fixedMul (ha : RatWidth k a) (hb : RatWidth k b) (hk : k ≤ W) :
    WidthBounded W (Method.ask (R := OpRet ℚ) (.mul a b)) (RatWidth (4*k+1)) :=
  (widthBounded_ask W (.mul a b) ⟨ha.mono hk,hb.mono hk⟩ rfl).mono
    (fun _ h => h.symm ▸ (ha.mul hb).mono (by omega))

-- Sketch: The reciprocal has the original canonical width, so
-- exact division uses the multiplication allowance.
theorem fixedDiv (ha : RatWidth k a) (hb : RatWidth k b) (hk : k ≤ W) :
    WidthBounded W (Method.ask (R := OpRet ℚ) (.div a b)) (RatWidth (4*k+1)) :=
  (widthBounded_ask W (.div a b) ⟨ha.mono hk,hb.mono hk⟩ rfl).mono
    (fun _ h => h.symm ▸ (ha.div hb).mono (by omega))

-- Sketch: The comparison inspects two bounded operands and
-- returns only a bit.
theorem fixedLe (ha : RatWidth k a) (hb : RatWidth k b) (hk : k ≤ W) :
    WidthBounded W (Method.ask (R := OpRet ℚ) (.le a b)) (fun _ => True) :=
  (widthBounded_ask W (.le a b) ⟨ha.mono hk,hb.mono hk⟩ rfl).mono (by simp)

end BlockFlow.Spec
