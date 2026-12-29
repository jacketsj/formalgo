import Engine.FixedGridTrim
import BlockFlow.Impl.BuildData
import BlockFlow.Ipm.Trim

/-! The fixed-grid trim contract for actual BlockFlow group data.
The original exact trimming theorem is unchanged. This interface
specifies the finite input agreement and accuracy margins under which
the rounded algorithm returns an admissible mathematical trim. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl Finset

variable {I : BlockInstance} {L : Nat}

/-- Each stored member list enumerates its group exactly once. -/
def Members (I : BlockInstance) (members : Fin I.J → List (Fin I.m)) : Prop :=
  ∀ j, (members j).Nodup ∧ ∀ e, e ∈ members j ↔ I.group e = j

namespace Members
variable {members : Fin I.J → List (Fin I.m)}

theorem set (h : Members I members) (j : Fin I.J) :
    (members j).toFinset = univ.filter (fun e => I.group e = j) := by
  ext e
  simpa using (h j).2 e

theorem length (h : Members I members) (j : Fin I.J) :
    (members j).length = I.groupSize j := by
  rw [← List.toFinset_card_of_nodup (h j).1, h.set]
  rfl

end Members

/-- The finite row data consists of the original scaled coefficient and
flow fields. Their product is computed inside the grid fraction. -/
def rows (x : IpmIn Nat n m J L K) (j : Fin J) : List FixedGridFraction.Row :=
  (x.members j).map fun e => (x.coeff e, x.flow e)

def chooseIndices (x : IpmIn Nat n m J L K) (S nb : Nat) : Fin J → Nat :=
  fun j => FixedGridTrim.chooseIndex S (x.load j) nb (rows x j)

noncomputable def decode (x : IpmIn Nat n m J L K) (S nb : Nat) : Fin J → ℝ :=
  fun j => point S (chooseIndices x S nb j)

/-- Mathematical group products in exactly the stored member order. -/
noncomputable def products (I : BlockInstance) (X : I.Coord → ℝ)
    (members : List (Fin I.m)) : List ℝ :=
  members.map (fun e => I.coeff e * I.flowOf X e)

theorem products_sum (X : I.Coord → ℝ) {members : Fin I.J → List (Fin I.m)}
    (h : Members I members) (j : Fin I.J) :
    (products I X (members j)).sum = I.P (I.flowOf X) j := by
  rw [products, l3a_list_sum_toFinset (members j) (h j).1, h.set]
  rfl

/-- The mathematical fraction sum of a group equals its actual group
load after applying the trimming multiplier to the point. -/
theorem group_sum (X : I.Coord → ℝ) (lam : Fin I.J → ℝ)
    {members : Fin I.J → List (Fin I.m)} (h : Members I members) (j : Fin I.J) :
    NonnegativeFraction.sum (products I X (members j)) (lam j) =
      I.P (I.flowOf (Trim.trimmed I X lam)) j := by
  rw [NonnegativeFraction.sum_eq_map, products, List.map_map,
    l3a_list_sum_toFinset (members j) (h j).1, h.set]
  unfold BlockInstance.P
  apply Finset.sum_congr rfl
  intro e he
  have hg : I.group e = j := (Finset.mem_filter.mp he).2
  simp only [Function.comp_apply, NonnegativeFraction.term, BlockInstance.flowOf, Trim.trimmed, hg]
  rw [← mul_assoc]
  ring

/-- The finite grid representation and the two error caps used for each
group. The load coordinate encloses the true lifted load from above. -/
structure Agreement (I : BlockInstance) (X : I.Coord → ℝ)
    (x : IpmIn Nat I.n I.m I.J L I.K) (S : Nat) (ep M : Fin I.J → ℝ) : Prop where
  members : Members I x.members
  loadLower : ∀ j, I.loadOf X j ≤ point S (x.load j)
  loadUpper : ∀ j, point S (x.load j) ≤ (11/10 : ℝ) * I.loadOf X j
  products : ∀ j e, e ∈ x.members j →
    FixedGridFraction.RowApprox S (ep j) (M j) (x.coeff e, x.flow e) (I.coeff e * I.flowOf X e)

/-- Each error source has its own margin. In particular the grid spacing
is independent of the exact-field bisection depth. -/
structure Accuracy (I : BlockInstance) (X : I.Coord → ℝ)
    (S nb : Nat) (ep M : Fin I.J → ℝ) : Prop where
  scale_pos : 0 < S
  estimation : ∀ j, (I.groupSize j : ℝ) * (ep j + (1 + M j) / S) ≤ I.loadOf X j / 8
  spacing : ∀ j, (I.P (I.flowOf X) j)^2 / (S : ℝ) ≤ I.loadOf X j / 8
  bisection : ∀ j, (I.P (I.flowOf X) j)^2 *
    (I.groupSize j / I.loadOf X j) / 2^nb ≤ I.loadOf X j / 8

private theorem rowAgreement {X : I.Coord → ℝ} {x : IpmIn Nat I.n I.m I.J L I.K}
    {S : Nat} {ep M : Fin I.J → ℝ} (h : Agreement I X x S ep M) (j : Fin I.J) :
    List.Forall₂ (FixedGridFraction.RowApprox S (ep j) (M j))
      (rows x j) (products I X (x.members j)) := by
  let a : Fin I.m → FixedGridFraction.Row := fun e => (x.coeff e, x.flow e)
  let b : Fin I.m → ℝ := fun e => I.coeff e * I.flowOf X e
  change List.Forall₂ _ ((x.members j).map a) ((x.members j).map b)
  have each : ∀ e ∈ x.members j,
      FixedGridFraction.RowApprox S (ep j) (M j) (a e) (b e) := h.products j
  generalize x.members j = es at each ⊢
  induction es with
  | nil => exact .nil
  | cons e rest ih =>
    exact .cons (each e (List.mem_cons_self ..))
      (ih (fun k hk => each k (List.mem_cons_of_mem _ hk)))

/-- The finite, rounded trimming algorithm meets the same mathematical
admissibility and upper-load contract as the original exact P4b method,
when the explicit representation and accuracy margins hold. -/
theorem decode_good {X : I.Coord → ℝ} (hX : I.Pos X)
    (x : IpmIn Nat I.n I.m I.J L I.K) (S nb : Nat) {ep M : Fin I.J → ℝ}
    (h : Agreement I X x S ep M) (ha : Accuracy I X S nb ep M) :
    Trim.Admissible I X (decode x S nb) ∧
      ∀ j, I.P (I.flowOf (Trim.trimmed I X (decode x S nb))) j ≤ 3 * I.loadOf X j := by
  have perGroup (j : Fin I.J) :
      0 ≤ decode x S nb j ∧
      decode x S nb j * I.loadOf X j ≤ I.groupSize j ∧
      (0 < decode x S nb j →
        2 * I.loadOf X j ≤ I.P (I.flowOf (Trim.trimmed I X (decode x S nb))) j) ∧
      I.P (I.flowOf (Trim.trimmed I X (decode x S nb))) j ≤ 3 * I.loadOf X j := by
    have hz : 0 < I.loadOf X j := hX (.inr (.inr j))
    have hlen : (rows x j).length = I.groupSize j := by
      simp [rows, h.members.length j]
    have hp := products_sum X h.members j
    have herror := ha.estimation j
    rw [← hlen] at herror
    have hspacing := ha.spacing j
    rw [← hp] at hspacing
    have hdepth := ha.bisection j
    rw [← hp, ← hlen] at hdepth
    have hg := FixedGridTrim.choose_good S (x.load j) nb ha.scale_pos hz
      (h.loadLower j) (h.loadUpper j) (rowAgreement h j) herror hspacing hdepth
    change 0 ≤ decode x S nb j ∧
      decode x S nb j * I.loadOf X j ≤ (rows x j).length ∧
      (0 < decode x S nb j → 2 * I.loadOf X j ≤
        NonnegativeFraction.sum (products I X (x.members j)) (decode x S nb j)) ∧
      NonnegativeFraction.sum (products I X (x.members j)) (decode x S nb j) ≤
        3 * I.loadOf X j at hg
    rw [hlen, group_sum X (decode x S nb) h.members j] at hg
    exact hg
  exact ⟨fun j => ⟨(perGroup j).1, (perGroup j).2.1, (perGroup j).2.2.1⟩,
    fun j => (perGroup j).2.2.2⟩

end BlockFlow.Ipm.GridTrim
