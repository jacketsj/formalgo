import Engine.NaturalRawFlow
import BlockFlow.Impl.CMGPrep.RawScaleWord
import BlockFlow.Impl.CMGPrep.GridInflowLink
import BlockFlow.Spec.EvalRatGather

/-! # The physical raw flow lies on the represented product grid

The signed original fair vector is lifted to its supplied common
integer grid and multiplied by the numerator of the exact raw
scale. Its denominator is exactly `rawGrid`. Blocked edges vanish.
The physical signed endpoint scan therefore sees precisely the
same rational flow as the represented matching preparation.
-/

namespace BlockFlow.Impl.CMGPrep.RawFlowWordLink

open Engine Engine.FixedGrid Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx

variable {n m : Nat} (G : Digraph n m)

def maskWord (b : Bool) : Nat := if b then 1 else 0

def source (D C : Nat) (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool) : NaturalRawFlow.Input :=
  (D,C,n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn (maskWord ∘ blocked),
    List.ofFn (encode ∘ f),encode (rawScale φ))

def masked (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool) (e : Fin m) : ℚ :=
  if blocked (G.tail e) || blocked (G.head e) then 0 else f (x4e_oEdge n m e)

def rawFlow (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool) (e : Fin m) : ℚ :=
  rawScale φ * masked G f blocked e

-- Sketch: Each endpoint lookup sees the original mask bit.
-- A surviving edge reads its original fair answer coordinate.
theorem edge_eq (D C : Nat) (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool) (e : Fin m) :
    NaturalRawFlow.edge (source G D C φ f blocked) e.val = encode (masked G f blocked e) := by
  have he : e.val < m+(n+(n+n)) := (x4e_oEdge n m e).isLt
  unfold NaturalRawFlow.edge masked
  simp only [NaturalRawFlow.ends,NaturalRawFlow.blocked,NaturalRawFlow.fair,source,Coordinates.read,List.getElem?_ofFn,
    e.isLt,he,dif_pos,Option.getD_some,Function.comp_apply]
  have ht := (G.tail e).isLt
  have hh := (G.head e).isLt
  simp only [ht,hh,dif_pos,Option.getD_some,Function.comp_apply]
  cases ht' : blocked (G.tail e) <;> cases hh' : blocked (G.head e) <;>
    simp [maskWord,ht',hh',x4e_oEdge] <;> rfl

-- Sketch: Lifting by the fair denominator and multiplying
-- the signed scale numerator yield the exact product-grid
-- value of the represented masked flow.
theorem rawCell_value (D C : Nat) (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool)
    (hf : ∀ e, Denom D (f e)) (hD : 0 < D) (e : Fin m) :
    value (rawGrid D φ) (NaturalRawFlow.rawCell (source G D C φ f blocked) e.val) =
      (rawFlow G φ f blocked e : ℝ) := by
  let q := masked G f blocked e
  have hq : D % q.den = 0 := by
    have hd : Denom D q := by unfold q masked; split; exact Denom.zero D; exact hf _
    exact Nat.mod_eq_zero_of_dvd hd
  have hdvd : q.den ∣ D := Nat.dvd_of_mod_eq_zero hq
  unfold NaturalRawFlow.rawCell
  rw [edge_eq G D C φ f blocked e]
  change value ((rawScale φ).den*D) (rawMul (encode (rawScale φ)).1 (GridLift.lift D (encode q))) = _
  have hs := model_encode (rawScale φ)
  change raw (encode (rawScale φ)).1 / ((rawScale φ).den : ℝ) = _ at hs
  have hS : ((rawScale φ).den : ℝ) ≠ 0 := by exact_mod_cast (rawScale φ).den_pos.ne'
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hs' := (div_eq_iff hS).mp hs
  rw [value,raw_rawMul,GridLift.raw_lift hdvd,hs']
  unfold rawFlow
  push_cast
  change _ = ((rawScale φ):ℝ)*(q:ℝ)
  field_simp

-- Sketch: Integer multiplication normalizes the signed
-- numerator. Its magnitude is therefore the absolute product
-- grid value times the positive output denominator.
theorem rawCell_magnitude (D C : Nat) (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool)
    (hf : ∀ e, Denom D (f e)) (hD : 0 < D) (M : Nat)
    (hm : ∀ e, |rawFlow G φ f blocked e| ≤ M) (e : Fin m) :
    magnitude (NaturalRawFlow.rawCell (source G D C φ f blocked) e.val) ≤ rawGrid D φ*M := by
  let a := NaturalRawFlow.rawCell (source G D C φ f blocked) e.val
  have hc : canonical a := by unfold a NaturalRawFlow.rawCell rawMul; exact normalize_canonical _
  have hE : 0 < rawGrid D φ := Nat.mul_pos (rawScale φ).den_pos hD
  have hr := rawCell_value G D C φ f blocked hf hD e
  change raw a / (rawGrid D φ : ℝ) = _ at hr
  have hE' : (rawGrid D φ : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have he := (div_eq_iff hE').mp hr
  have hh : |(rawFlow G φ f blocked e : ℝ)| ≤ (M:ℝ) := by exact_mod_cast hm e
  have hmag : (magnitude a : ℝ) ≤ (rawGrid D φ*M : Nat) := by
    rw [magnitude_eq_abs _ hc,he,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ rawGrid D φ by positivity),Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (rawGrid D φ:ℝ))).trans_eq (mul_comm _ _)
  exact_mod_cast hmag

-- Sketch: Exact rational scalar evaluation of the opaque
-- raw-edge gather is the same common-scale masked vector.
theorem rawFlow_eval (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool) :
    evalRat (rawFlowM G φ f blocked) = some (rawFlow G φ f blocked) := by
  unfold rawFlowM
  simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some]
  apply evalRat_gather
  intro e
  unfold rawFlow masked rawEdge rawScale
  split
  · simp
  · change some ((1 / (12 * φ)) * _) = _
    simp [div_eq_mul_inv, mul_comm]

end BlockFlow.Impl.CMGPrep.RawFlowWordLink
