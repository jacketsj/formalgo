import BlockFlow.Ipm.Nonlinear.Cache.Tick
import BlockFlow.Ipm.Nonlinear.Cap.SelectionBase

/-!
# Accounting by sampled option

A trial may reserve a separate allowance for expensive block
solves. The option is available before its response is evaluated,
so a controller can cap their count before executing the associated
service. The measured tick also records that same selected option.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic

/-- Price and sampler allowances. -/
def priceFee (p q hCost : ℕ) : ℕ := 18+2*hCost+8*(Nat.log 2 (p+q+p)+2)
def selectionFee (p q C : ℕ) : ℕ :=
  10+4*(Nat.log 2 (p+q+p)+2)+4*(Nat.log 2 C+2)

/-- Charge the selected operation before running its local service. -/
def optionFee (S : SaddleSystem) (hCost blockFee : ℕ) (l : Option (Fin (S.p+S.q))) : ℕ :=
  priceFee S.p S.q hCost + if Cap.IsBlock S l then blockFee else 0

-- Sketch: Price-only work is covered by the price bound. A block
-- option has the additional explicit block allowance, which need
-- only be paid when the selected option is from that family.
theorem optionM_within {S : SaddleSystem} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V)
    (R ω : V) (B b L hCost blockFee : ℕ) (Ffee : Fin S.q → ℕ)
    (hrow : ∀ c, (d.rows c).length ≤ L)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Ffee i))
    (hblock : ∀ i, solveBlockFee d (axis i) B b L hCost (Ffee i) ≤ blockFee)
    (l : Option (Fin (S.p+S.q))) :
    (optionM d st axis FCall R ω B b l).Within (opFee hCost) (optionFee S hCost blockFee l) := by
  cases l with
  | none => exact Method.within_pure _ _
  | some k =>
    induction k using Fin.addCases with
    | left j =>
      have hp : ¬ Cap.IsBlock S (some (Fin.castAdd S.q j)) := by
        change ¬ S.p ≤ j.val
        omega
      simp only [optionM, Fin.addCases_left, optionFee, if_neg hp, Nat.add_zero]
      exact (priceStepM_within d st j hCost).map some
    | right i =>
      have hp : Cap.IsBlock S (some (Fin.natAdd S.p i)) := by
        change S.p ≤ S.p+i.val
        omega
      simp only [optionM, Fin.addCases_right, optionFee, if_pos hp]
      exact (solveBlockM_within d st (axis i) (FCall i) R ω B b L hCost (Ffee i)
        hrow (hF i)).mono ((hblock i).trans (Nat.le_add_left _ _))

/-- Execute one tick and retain the selected option for accounting. -/
def tickTaggedM {S : SaddleSystem} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (cols : Fin S.p → ColumnTree V S.q)
    (st : State V S.N S.p S.q) (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V)
    (rate R ω : V) (B b : ℕ) {D : ℕ} (x : Fin D × Fin D) :
    Method (OpRet V) (Option (State V S.N S.p S.q) × Option (Fin (S.p+S.q))) := do
  let l ← selectM d cols st rate x
  let out ← optionM d st axis FCall R ω B b l
  pure (out,l)

-- Sketch: The retained option is exactly the two-level sample,
-- and removing it yields the ordinary tick's output.
theorem tickTaggedM_eval {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {cols : Fin S.p → ColumnTree ℝ S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (hc : ∀ j, (cols j).Rep S j) (h : st.Rep S r v)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i ℝ)
    {rate : ℝ} (hrate : 0 < rate) (R ω : ℝ) (B b : ℕ)
    {D : ℕ} [NeZero D] (x : Fin D × Fin D) :
    evalExact (tickTaggedM d cols st axis FCall rate R ω B b x) =
      (evalExact (tickM d cols st axis FCall rate R ω B b x), S.sel2 rate D r v x) := by
  simp only [tickTaggedM, tickM, evalExact_bind, evalExact_pure, selectM_spec hd hc h hrate]

-- Sketch: Account for the selection first, then the chosen local
-- method. Every reply path is charged according to the actual tag.
theorem tickTaggedM_accounts {S : SaddleSystem} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (cols : Fin S.p → ColumnTree V S.q) (st : State V S.N S.p S.q)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V) (rate R ω : V)
    (B b L hCost C blockFee : ℕ) (Ffee : Fin S.q → ℕ)
    (hrow : ∀ c, (d.rows c).length ≤ L) (hc : ∀ j, (cols j).len ≤ C)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Ffee i))
    (hblock : ∀ i, solveBlockFee d (axis i) B b L hCost (Ffee i) ≤ blockFee)
    {D : ℕ} (x : Fin D × Fin D) :
    (tickTaggedM d cols st axis FCall rate R ω B b x).Accounts (opFee hCost)
      (fun out t => t ≤ selectionFee S.p S.q C + optionFee S hCost blockFee out.2) := by
  unfold tickTaggedM
  rw [Method.accounts_bind]
  refine (selectM_within d cols st rate x hCost C hc).weaken ?_
  intro l u hu
  rw [Method.accounts_bind]
  refine (optionM_within d st axis FCall R ω B b L hCost blockFee Ffee hrow hF hblock l).weaken ?_
  intro out v hv
  change u+v+0 ≤ selectionFee S.p S.q C+optionFee S hCost blockFee l
  have h : u ≤ selectionFee S.p S.q C := hu
  simpa only [Nat.add_zero] using Nat.add_le_add h hv

end BlockFlow.Ipm.Nonlinear.Cache
