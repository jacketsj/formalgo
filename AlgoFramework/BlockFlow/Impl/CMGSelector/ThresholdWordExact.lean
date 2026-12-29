import BlockFlow.Impl.CMGSelector.ThresholdWords
import BlockFlow.Impl.CMGSelector.EnergyWordExact
import Engine.RationalRegisterTableTrace

/-! Exact squared threshold classifications. Word comparisons
are proved against their rational interpretation, including the
orientation switch. The active row order is unchanged. -/

namespace BlockFlow.Impl.CMGSelector.ThresholdWords

open Engine Engine.RationalWords

variable {n : Nat}

def source (C : Nat) (d p : Fin n → ℚ) (μ r t : ℚ) (reflect : Bool) (active : List (Fin n)) : Input :=
  (C,(List.ofFn (encode ∘ d),List.ofFn (encode ∘ p),encode μ,encode r,encode t,if reflect then 1 else 0),
    active.length,active.map Fin.val)

def oriented (q : ℚ) (reflect : Bool) : ℚ := if reflect then -q else q

def near (r q : ℚ) : Prop := 0 ≤ q ∨ q^2 ≤ r
instance (r q : ℚ) : Decidable (near r q) := inferInstanceAs (Decidable (_ ∨ _))

def far (t q : ℚ) : Prop := q < 0 ∧ t ≤ q^2
instance (t q : ℚ) : Decidable (far t q) := inferInstanceAs (Decidable (_ ∧ _))

def classify (d r t q : ℚ) : Row :=
  (1,if near r q then 1 else 0,if far t q then 1 else 0,if 0 < q then 1 else 0,
    encode (if near r q then d else 0))

def values (d p : Fin n → ℚ) (μ r t : ℚ) (reflect : Bool) (active : List (Fin n)) : List Row :=
  active.map (fun v => classify (d v) r t (oriented (p v-μ) reflect))

-- Sketch: This is the arithmetic comparison used by the
-- rational dispatcher, with its signed cross products inlined.
theorem wordLe_exact (a b : ℚ) : wordLe (encode a) (encode b) ↔ a ≤ b := by
  have h := congrArg (· = true) (le_encode a b)
  simpa [wordLe,le,Engine.FixedGrid.le,Engine.FixedGrid.scale] using h

theorem positive_encode (q : ℚ) : (encode q).1.2 < (encode q).1.1 ↔ 0 < q := by
  have h := le_encode q 0
  change le (encode q,zero) = decide (q ≤ 0) at h
  unfold le Engine.FixedGrid.le Engine.FixedGrid.scale zero at h
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.add_zero] at h
  have hh : (encode q).1.1 ≤ (encode q).1.2 ↔ q ≤ 0 := by
    have he := congrArg (· = true) h
    simpa [decide_eq_true_eq] using he
  exact (lt_iff_not_ge.trans (not_congr hh)).trans not_le

-- Sketch: Reflection exchanges numerator parts. The two
-- ordered sign comparisons therefore exchange their roles.
theorem orient_negative (q : ℚ) (reflect : Bool) :
    let v := orient (flagWord (if reflect then 1 else 0)) (encode q)
    v.1.1 < v.1.2 ↔ oriented q reflect < 0 := by
  cases reflect
  · exact EnergyWords.negative_encode q
  · change (encode q).1.2 < (encode q).1.1 ↔ -q < 0
    rw [positive_encode]
    exact neg_neg_iff_pos.symm

theorem orient_positive (q : ℚ) (reflect : Bool) :
    let v := orient (flagWord (if reflect then 1 else 0)) (encode q)
    v.1.2 < v.1.1 ↔ 0 < oriented q reflect := by
  cases reflect
  · exact positive_encode q
  · change (encode q).1.1 < (encode q).1.2 ↔ 0 < -q
    rw [EnergyWords.negative_encode]
    exact neg_pos.symm

-- Sketch: Sign reflection leaves the square unchanged. The
-- observed sign and square conditions are precisely the
-- mathematical near, far and positive predicates.
theorem classify_exact (d r t q : ℚ) (reflect : Bool) :
    observe (1,[encode d,zero,zero,encode r,encode t,flagWord (if reflect then 1 else 0),encode q,encode (q^2)]) =
      classify d r t (oriented q reflect) := by
  have hs : (oriented q reflect)^2 = q^2 := by cases reflect <;> simp [oriented]
  have hn := orient_negative q reflect
  have hp := orient_positive q reflect
  unfold observe classify near far
  simp only [Coordinates.read,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  dsimp only at hn hp
  simp only [hn,hp,wordLe_exact,hs]
  by_cases h₁ : oriented q reflect < 0 <;> by_cases h₂ : q^2 ≤ r <;>
    by_cases h₃ : t ≤ q^2 <;> by_cases h₄ : 0 < oriented q reflect <;>
    simp [h₁,h₂,h₃,h₄,show (0 ≤ oriented q reflect) ↔ ¬ oriented q reflect < 0 from not_lt.symm] <;> rfl

-- Sketch: Subtract and square in the guarded scratch bank.
-- Apply the exact sign and threshold observation after those
-- two instructions to every active input row.
theorem rows_exact (C : Nat) (d p : Fin n → ℚ) (μ r t : ℚ) (reflect : Bool) (active : List (Fin n))
    (hp : ∀ v ∈ active, Guard.within C (encode (p v))) (hμ : Guard.within C (encode μ))
    (hq : ∀ v ∈ active, Guard.within C (encode (p v-μ)))
    (hs : ∀ v ∈ active, Guard.within C (encode ((p v-μ)^2))) :
    (build (source C d p μ r t reflect active)).2.2 = values d p μ r t reflect active := by
  let b : ℚ := if reflect then 1 else 0
  let regs (i : Fin active.length) : List ℚ := [d (active.get i),p (active.get i),μ,r,t,b,0,0]
  let y (i : Fin active.length) : Row := classify (d (active.get i)) r t (oriented (p (active.get i)-μ) reflect)
  have hlist : List.ofFn y = values d p μ r t reflect active := by
    apply List.ext_getElem
    · simp [values]
    · intro i hi hj
      simp [y,values]
  rw [← hlist]
  apply RegisterBatch.table_exact_steps 2 8 field observe instruction (source C d p μ r t reflect active) regs y rfl
    (by intro i; rfl)
  · intro i j hj
    have hv := List.get_mem active i
    interval_cases j <;> constructor <;> simp [Registers.instruction,RegisterBatch.params,source,instruction,
      Registers.partialRegs,Registers.ratStep,regs,Coordinates.read,Registers.operation,List.range_succ,
      ← pow_two] <;> first | exact hp _ hv | exact hμ | exact hq _ hv | exact hs _ hv
  · intro i
    have hi : i.val < (active.map Fin.val).length := by simpa using i.isLt
    have h := (active.get i).isLt
    cases reflect <;> simp [field,flagWord,source,RegisterBatch.header,Coordinates.read,List.getElem?_eq_getElem hi,
      h,List.range_succ,regs,b,Function.comp_apply,zero,encode,MachineKit.Signed.domain_encode,
      MachineKit.Signed.pos,MachineKit.Signed.neg]
  · intro i
    have hb : encode b = flagWord (if reflect then 1 else 0) := by cases reflect <;> rfl
    simp only [Registers.partialRegs,List.range_succ,List.range_zero,List.nil_append,List.foldl_append,
      List.foldl_cons,List.foldl_nil,Registers.ratStep,Registers.instruction,RegisterBatch.params,
      source,instruction,regs,Registers.operation,Coordinates.read]
    change observe (1,[encode (d (active.get i)),encode (p (active.get i)),encode μ,encode r,encode t,
      encode b,encode (p (active.get i)-μ),encode ((p (active.get i)-μ)*(p (active.get i)-μ))]) = _
    rw [hb,←pow_two]
    have h := classify_exact (d (active.get i)) r t (p (active.get i)-μ) reflect
    unfold observe Coordinates.read at h ⊢
    exact h

end BlockFlow.Impl.CMGSelector.ThresholdWords
