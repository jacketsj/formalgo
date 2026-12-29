import BlockFlow.Impl.Finite.OuterPublicWidth
import BlockFlow.MaxFlow.GridExactDataPlan
import Engine.Library.MergeSort.Enumeration

/-! The persistent outer point has a common physical word envelope.
A charged guard visits each of its actual three primal and three
signed price arrays before a refinement and on an observed result.
The comparison magnitude also bounds both unsigned price parts. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl.Settings BlockFlow.Gen BlockFlow.MaxFlow.Input

/-- All stored outer words fit one public exponent. -/
def PointData.WordFits {n m J : ℕ} (p : PointData n m J) (W : ℕ) : Prop :=
  (∀ i, NatFits (p.primalNum i) W) ∧ p.PriceBound (2^W)

namespace PointData

variable {n m J W Z : ℕ} {p : PointData n m J}

/-- Widening the word envelope retains the same represented point. -/
-- Sketch: Apply monotonicity of each natural power.
theorem WordFits.mono (h : p.WordFits W) (hW : W ≤ Z) : p.WordFits Z :=
  ⟨fun i => (h.1 i).mono hW,fun i => (h.2 i).trans (Nat.pow_le_pow_right (by decide) hW)⟩

/-- Doubling the represented prices needs at most one further bit. -/
-- Sketch: The primal words are unchanged, and each price magnitude
-- is at most twice its old bound.
theorem WordFits.double (h : p.WordFits W) : p.doublePricesPlan.value.WordFits (W+1) := by
  refine ⟨fun i => ?_,?_⟩
  · rw [doublePricesPlan_primal]
    exact (h.1 i).mono (by omega)
  · rw [show 2^(W+1)=2*2^W by rw [pow_succ,mul_comm]]
    exact doublePrices_bound p h.2

end PointData

/-- A complete finite-index guard, with explicit enumeration and
a fixed per-entry predicate evaluation bill. -/
def checkWordsPass {d : ℕ} (test : Fin d → Bool) : List (Fin d) → Charged Bool
  | [] => Charged.pay 1 true
  | i::is => (checkWordsPass test is).thenDo fun ok => Charged.pay 14 (ok && test i)

-- Sketch: Induct over the visited index list.
theorem checkWordsPass_value {d : ℕ} (test : Fin d → Bool) (is : List (Fin d)) :
    (checkWordsPass test is).value=true ↔ ∀ i∈is, test i=true := by
  induction is with
  | nil => simp [checkWordsPass]
  | cons i is ih =>
    simp only [checkWordsPass,Charged.thenDo_value,Charged.pay_value,Bool.and_eq_true,ih,List.mem_cons]
    constructor
    · rintro ⟨hs,hi⟩ j (rfl|hj)
      · exact hi
      · exact hs j hj
    · intro h
      exact ⟨fun j hj => h j (Or.inr hj),h i (Or.inl rfl)⟩

-- Sketch: The predicate and conjunction are charged at every index.
theorem checkWordsPass_cost {d : ℕ} (test : Fin d → Bool) (is : List (Fin d)) :
    (checkWordsPass test is).cost=14*is.length+1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [checkWordsPass,ih,Nat.mul_succ]

/-- Allocate the finite index list once and scan the stored words. -/
def checkWordsPlan {d : ℕ} (test : Fin d → Bool) : Charged Bool :=
  (Method.finRangePlan d).thenDo (checkWordsPass test)

-- Sketch: The enumerated list contains every finite index.
theorem checkWordsPlan_value {d : ℕ} (test : Fin d → Bool) :
    (checkWordsPlan test).value=true ↔ ∀ i, test i=true := by
  simp [checkWordsPlan,checkWordsPass_value]

-- Sketch: Add the index enumeration to its actual complete scan.
theorem checkWordsPlan_cost {d : ℕ} (test : Fin d → Bool) :
    (checkWordsPlan test).cost=17*d+2 := by
  simp only [checkWordsPlan,Charged.thenDo_cost,Method.finRangePlan_cost,
    Method.finRangePlan_value,checkWordsPass_cost,List.length_finRange]
  omega

/-- The three scans jointly check all six arrays. At an edge
index read both primal coordinates and the capacity price;
at a load index read both load words. The magnitude uses
one addition of the two unsigned parts. -/
def pointGuardPlan {n m J : ℕ} (p : PointData n m J) (W : ℕ) : Charged Bool :=
  (powerTwoPlan W).thenDo fun B =>
  (checkWordsPlan (fun i : Fin n => decide (magnitude p.yBal[i.val] ≤ B))).thenDo fun b =>
  (checkWordsPlan (fun i : Fin m => decide (p.flow[i.val] ≤ B ∧
    p.slack[i.val] ≤ B ∧ magnitude p.yCap[i.val] ≤ B))).thenDo fun e =>
  (checkWordsPlan (fun i : Fin J => decide (p.load[i.val] ≤ B ∧
    magnitude p.yLoad[i.val] ≤ B))).thenDo fun j =>
  Charged.pay 3 (b && e && j)

-- Sketch: Unfold the actual three scans and identify each primal
-- and price index with its corresponding array entry.
theorem pointGuardPlan_value {n m J : ℕ} (p : PointData n m J) (W : ℕ) :
    (pointGuardPlan p W).value=true ↔ p.WordFits W := by
  simp only [pointGuardPlan,Charged.thenDo_value,Charged.pay_value,powerTwoPlan_value,
    Bool.and_eq_true,checkWordsPlan_value,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hb,he⟩,hj⟩
    constructor
    · intro i
      rcases i with i | (i | i)
      · exact (he i).1
      · exact (he i).2.1
      · exact (hj i).1
    · intro i
      rcases i with i | (i | i)
      · exact hb i
      · exact (he i).2.2
      · exact (hj i).2
  · intro hp
    exact ⟨⟨fun i => hp.2 (.inl i),fun i => ⟨hp.1 (.inl i),
      hp.1 (.inr (.inl i)),hp.2 (.inr (.inl i))⟩⟩,
      fun i => ⟨hp.1 (.inr (.inr i)),hp.2 (.inr (.inr i))⟩⟩

/-- Count construction of the common power and every actual slot
visit; this bound includes the failing paths. -/
-- Sketch: The three fixed finite scans contribute one linear sum.
theorem pointGuardPlan_cost {n m J : ℕ} (p : PointData n m J) (W : ℕ) :
    (pointGuardPlan p W).cost=2*W+17*(n+m+J)+10 := by
  simp only [pointGuardPlan,Charged.thenDo_cost,powerTwoPlan_cost,checkWordsPlan_cost,
    Charged.pay_cost]
  omega

end BlockFlow.Impl.Finite.Outer
