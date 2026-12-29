import BlockFlow.Applications.Circuit.Precision.Relative
import BlockFlow.Applications.Circuit.Validity
import BlockFlow.Applications.Circuit.Degree

/-! # Forward evaluation at local relative accuracy

The reference is the actual DAG evaluation, with one rounding at
each stored vertex. The operation error adds to the predecessor
errors at a product or division, and only to their maximum at a
sum. Constants and input vertices also undergo local rounding.
-/
namespace BlockFlow.Applications.Circuit.Precision

variable {J n : Nat}

/-- The local arithmetic contract includes zero preservation and
positivity, and applies to the unrounded result at every gate. -/
def Rounds (η : ℝ) (round : ℝ → ℝ) : Prop :=
  ∀ x, 0 ≤ x → Rel η x (round x)

noncomputable def forward (round : ℝ → ℝ) (x : Fin J → ℝ) :
    {n : Nat} → DAG J n → Vector ℝ n
  | _, .empty => #v[]
  | _, .snoc d g =>
    let v := forward round x d
    v.push (round (g.eval x v))

@[simp] theorem forward_last (round : ℝ → ℝ) (x : Fin J → ℝ)
    (d : DAG J n) (g : Gate J n) :
    (forward round x (d.snoc g))[n] = round (g.eval x (forward round x d)) := by
  simp [forward]

@[simp] theorem forward_prior (round : ℝ → ℝ) (x : Fin J → ℝ)
    (d : DAG J n) (g : Gate J n) (i : Fin n) :
    (forward round x (d.snoc g))[i.val] = (forward round x d)[i.val] := by
  simp [forward,Vector.getElem_push_lt i.isLt]

/-- Definedness on the reference implies definedness for a
componentwise relatively accurate predecessor table. -/
theorem gate_defined (g : Gate J n) {v w : Vector ℝ n} {e : Fin n → ℝ}
    (h : ∀ i : Fin n, Rel (e i) v[i.val] w[i.val]) (hd : g.Defined v) :
    g.Defined w := by
  cases g with
  | div i j =>
    change v[j.val] ≠ 0 at hd
    exact ((h j).approx_pos (lt_of_le_of_ne (h j).nonneg hd.symm)).ne'
  | _ => trivial

-- Sketch: Give both incoming errors the common scale T; the
-- gate degree scales exactly by the same operation on degrees.
theorem gate_rel (g : Gate J n) (x : Fin J → ℝ)
    (v w : Vector ℝ n) (D : Vector Nat n) {T : ℝ}
    (hT : 0 ≤ T) (hx : ∀ j, 0 ≤ x j)
    (h : ∀ i : Fin n, Rel (T*D[i.val]) v[i.val] w[i.val]) (hd : g.Defined v) :
    Rel (T*g.degree D) (g.eval x v) (g.eval x w) := by
  cases g with
  | input j => exact (Rel.refl (hx j)).mono (by simp [Gate.degree,hT])
  | constant a ha => exact (Rel.refl ha).mono (by simp [Gate.degree,hT])
  | add i j =>
    simp only [Gate.degree,Gate.eval,Nat.cast_max]
    by_cases hle : D[i.val] ≤ D[j.val]
    · rw [max_eq_right (by exact_mod_cast hle)]
      exact ((h i).mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hT)).add_same (h j)
    · have hge : D[j.val] ≤ D[i.val] := by omega
      rw [max_eq_left (by exact_mod_cast hge)]
      exact (h i).add_same ((h j).mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hge) hT))
  | mul i j =>
    simp only [Gate.degree,Gate.eval,Nat.cast_add,mul_add]
    exact (h i).mul (h j)
  | div i j =>
    change v[j.val] ≠ 0 at hd
    simp only [Gate.degree,Gate.eval,Nat.cast_add,mul_add]
    exact (h i).div (h j) (lt_of_le_of_ne (h j).nonneg hd.symm)

-- Sketch: The intermediate gate has error n*degree*η from its
-- predecessors. Its local rounding adds η, at most degree*η
-- since the degree is positive. Earlier vertices retain their
-- values, and their error allowance only increases.
theorem forward_rel (d : DAG J n) (x : Fin J → ℝ)
    (round : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) (hr : Rounds η round)
    (hs : d.Defined (fun _ => 0)) (hx : x ∈ Nonneg J) :
    ∀ i : Fin n, Rel ((n : ℝ)*η*d.degrees[i.val])
      (d.values x)[i.val] (forward round x d)[i.val] := by
  induction d with
  | empty => intro i; exact i.elim0
  | @snoc n d g ih =>
    have hprev := ih hs.1
    have hd : g.Defined (d.values x) := ((d.snoc g).defined_of_safe hs hx).2
    have h := gate_rel g x (d.values x) (forward round x d) d.degrees
      (mul_nonneg (Nat.cast_nonneg _) hη) hx hprev hd
    have hround := hr _ h.approx_nonneg
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last,DAG.degrees_last,DAG.values_last,forward_last]
      have hdegree : (1 : ℝ) ≤ g.degree d.degrees := by
        have hp := ((d.snoc g).degree_bounds (Fin.last n)).1
        simp only [Fin.val_last,DAG.degrees_last] at hp
        exact_mod_cast hp
      apply (h.trans hround).mono
      push_cast
      nlinarith [mul_nonneg hη (sub_nonneg.mpr hdegree)]
    | cast i =>
      simp only [Fin.val_castSucc,DAG.degrees_prior,DAG.values_prior,forward_prior]
      apply (hprev i).mono
      push_cast
      have hnon : (0 : ℝ) ≤ η*d.degrees[i.val] := mul_nonneg hη (Nat.cast_nonneg _)
      nlinarith

theorem forward_safe (d : DAG J n) (x : Fin J → ℝ) (round : ℝ → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hr : Rounds η round)
    (hs : d.Defined (fun _ => 0)) (hx : x ∈ Nonneg J) :
    ∀ i : Fin n, (forward round x d)[i.val] = 0 ↔ (d.values x)[i.val] = 0 :=
  fun i => (forward_rel d x round hη hr hs hx i).zero_iff

noncomputable def value (c : Circuit J) (x : Fin J → ℝ) (round : ℝ → ℝ) : ℝ :=
  (forward round x c.dag)[c.out.val]

theorem value_rel (c : Circuit J) (x : Fin J → ℝ) (round : ℝ → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hr : Rounds η round) (hs : c.SafeAtZero) (hx : x ∈ Nonneg J) :
    Rel ((c.size : ℝ)*η*c.formalDegree) (c.cost x) (value c x round) :=
  forward_rel c.dag x round hη hr hs hx c.out

theorem value_error (c : Circuit J) (x : Fin J → ℝ) (round : ℝ → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hr : Rounds η round) (hs : c.SafeAtZero) (hx : x ∈ Nonneg J)
    (hsmall : (c.size : ℝ)*η*c.formalDegree ≤ 1) :
    |value c x round-c.cost x| ≤ 3*((c.size : ℝ)*η*c.formalDegree)*c.cost x :=
  (value_rel c x round hη hr hs hx).abs_error (by positivity) hsmall

end BlockFlow.Applications.Circuit.Precision
