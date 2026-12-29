import BlockFlow.Applications.Power.ServicesRows
import BlockFlow.Ipm.Nonlinear.CostTable.Service
import BlockFlow.Ipm.Nonlinear.CostTable.Arity

/-! # Native local coordinates for weighted powers

Every stored matrix coefficient outside its block is zero.
Hence the weighted sum on the original coordinate set equals
the sum over the corresponding materialized local slots. The
actual provider reads only those slots and their weights.
-/
namespace BlockFlow.Applications.Power.Services
open Engine BlockFlow.Spec Finset Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Ipm.Nonlinear.CostTable

variable {m n J K r : Nat} {P : Partition m J K} (W : Weights P r)
  {L : Layout J K} (h : Valid L P.block) (rs : Vector Nat J) (hr : RankRep L rs)

/-- Access an original matrix row through the stored local group
indices. Each local coordinate incurs only indexed accesses. -/
def localWeights (L : Layout J K) (B : Fin K) (i : Fin r) (l : Fin (width L B)) : ℝ :=
  W.row B i (slot L B l)

-- Sketch: The local slot map is bijective onto the original
-- block fiber. Outside this fiber the stored weight vanishes,
-- and at each local slot the mathematical extension has value u.
theorem localWeightedSum (B : Fin K) (i : Fin r) (u : Fin (width L B)→ℝ) :
    (∑ l,localWeights W L B i l*u l) =
      ∑ j,W.row B i j*replace h rs hr B (fun _=>1) u j := by
  classical
  calc
    _ = ∑ j∈univ.filter (fun j=>P.block j=B),
        W.row B i j*replace h rs hr B (fun _=>1) u j := by
      apply sum_bij (fun l _=>slot L B l)
      · intro l hl
        exact mem_filter.mpr ⟨mem_univ _,h.belongs B l⟩
      · intro l _ l' _ he
        exact h.injective B he
      · intro j hj
        have hj' := (mem_filter.mp hj).2
        subst B
        obtain ⟨l,hl⟩ := h.covers j
        exact ⟨l,mem_univ _,hl⟩
      · intro l _
        rw [replace_at h rs hr]
        rfl
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro j _ hj
      have hj' : P.block j≠B := fun he=>hj (mem_filter.mpr ⟨mem_univ _,he⟩)
      rw [W.support B i j hj',zero_mul]

/-- The exact local objective equals the corresponding sum of
weighted powers in its true local dimension. -/
theorem localCost_eq (N : Network n m) (p : Nat) (B : Fin K) :
    (fun u=>∑ i,Power.cost (localWeights W L B i) p u)=
      localCost (W.problem N p) h rs hr B := by
  funext u
  change (∑ i,Power.cost (localWeights W L B i) p u)=
    ∑ i,Power.cost (W.row B i) p (replace h rs hr B (fun _=>1) u)
  apply sum_congr rfl
  intro i _
  unfold Power.cost
  exact congrArg (fun z:ℝ=>z^p) (localWeightedSum W h rs hr B i u)

/-- Actual weighted-power callbacks on the represented rows. -/
def calls (W : Weights P r) (L : Layout J K) (p : Nat) : Calls L ℝ :=
  fun B u=>rowsCountedM (localWeights W L B) p u

-- Sketch: The callback's measured vector contains exactly the
-- existing local weighted-power gradient. The equality of the
-- full local cost functions identifies their derivatives.
theorem calls_spec (N : Network n m) (p : Nat) :
    LocalSpec (W.problem N p) h rs hr (calls W L p) := by
  intro B u hu
  have he := rowsCountedM_exact (localWeights W L B) p u
  dsimp only at he
  rw [Arithmetic.rowsValueGradM_exact] at he
  have hf := localCost_eq W h rs hr N p B
  rw [congrFun hf u,hf] at he
  exact ⟨congrArg Prod.fst he,fun l=>congrFun (congrArg Prod.snd he) l⟩

theorem calls_accounts (p : Nat) (B : Fin K) (u : Fin (width L B)→ℝ) (hCost : Nat) :
    (calls W L p B u).Accounts (opFee hCost) (fun z t=>z.cost+t ≤ blockFee r (width L B) p) :=
  rowsCountedM_accounts _ _ _ _

-- Sketch: The per-row price is increasing in the local width,
-- so the original maximum arity funds every local invocation.
theorem blockFee_mono (r p : Nat) {k k' : Nat} (hk : k ≤ k') :
    blockFee r k p ≤ blockFee r k' p := by
  unfold blockFee
  have h := Nat.mul_le_mul_left r
    (show 24*k+10*Arithmetic.bits p+30 ≤ 24*k'+10*Arithmetic.bits p+30 by omega)
  omega

end BlockFlow.Applications.Power.Services
