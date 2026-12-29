import BlockFlow.Impl.Finite.OuterPrimal
import BlockFlow.Impl.Finite.OuterPrice
import BlockFlow.Impl.Finite.OuterError
import BlockFlow.Impl.Finite.TrimmedKernel

/-! Actual finite IPM point update. The rounded sparse price
pass precedes the independent primal quotient pass, so all price
increments read the old trimmed point. Success of the residual
check transfers to the next active driver invariant. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.GridBracket BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep BlockFlow.Ipm.Saddle
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Spec

variable {I : BlockInstance} {V : Type} {n m J L K : ℕ}

/-- Update physical coordinates using actual numbered solver
coordinates and the exact rational parameters. -/
def updatePlan (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts) :
    Charged (PointData n m J) :=
  (priceMovePlan p x S N (α*h) v).thenDo fun q => q.primalMovePlan N h r

/-- The update pays for one sparse price pass and one primal pass. -/
-- Sketch: The primal pass has the same length independently of
-- the computed prices, so add its uniform fee.
theorem updatePlan_cost (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts) :
    (updatePlan p x S N α h r v).cost  ≤  150*(n+m+J+L+Point.volume x+1) := by
  have hp := priceMovePlan_cost p x S N (α*h) v
  simp only [updatePlan,Charged.thenDo_cost,PointData.primalMovePlan_cost]
  omega

/-- The actual post-trim point lies in the same common coordinate
range required by the cut service. -/
-- Sketch: Invoke the scheduled point theorem using the inflated
-- progress bound of TrimmedInv and the legal stage.
theorem trimmed_range (d : LinearProblem I) {phase : Phase} {t : IpmState I}
    (hp : d.schedule.Valid phase) (hst : t.st = d.schedule.stage phase)
    (ht : TrimmedInv (costGrad I.totalCost) d.ε t) :
    ∀ i, 1/dyadicScale d.R^25  ≤  t.X i ∧ t.X i  ≤  dyadicScale d.R^10 := by
  apply scheduled_point_bounds d.feasible d.curvature d.edges d.data phase hp ht.pos
  intro X hs
  rw [←hst] at hs ⊢
  exact (ht.progress X hs).trans ht.gamma_le

/-- Transfer from any margin-certified conceptual point at the
next scheduled target to a represented point with the two
component error guarantees. -/
-- Sketch: The scheduled point bounds supply positivity and
-- relative rounding accuracy. Uniform price error and the small
-- Γ lower bound fit into the reserved residual margin.
theorem rounded_active (d : LinearProblem I) {phase : Phase} {r : ℕ}
    {s t : IpmState I} (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r+1) s)
    (hst : t.st=s.st) (hΓ : t.Γ=s.Γ/2)
    (ht : RefineMargin (costGrad I.totalCost) d.ε t)
    {S D : ℕ} (hS : sharpGrid d.R ≤ S) (hD : (D:ℝ) ≤ dyadicScale d.R^8)
    (q : PointData I.n I.m I.J)
    (hx : ∀ i, q.primal S i ≤ t.X i ∧ t.X i-q.primal S i<1/(S:ℝ))
    (hy : ∀ i, |t.y i-q.prices S i| ≤ (2*(D:ℝ)+1)/S) :
    ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r (q.model S t.st t.Γ) := by
  have hstage := hst.trans hs.stage_eq
  have htarget : t.Γ=d.schedule.gamma r := by
    rw [hΓ,hs.gamma_eq,d.schedule.gamma_refine r hs.refinements_le]
  have hB := d.data.two_le.trans (le_dyadicScale d.R)
  have hb := d.data.mono (le_dyadicScale d.R)
  have hX : ∀ i, 1/dyadicScale d.R^25 ≤ t.X i ∧ t.X i ≤ dyadicScale d.R^10 := by
    apply scheduled_point_bounds d.feasible d.curvature d.edges d.data phase hs.valid ht.inv.2.1
    intro X hX
    rw [←hstage] at hX ⊢
    exact (ht.inv.2.2.2.2.2.2 X hX).trans ht.inv.2.2.2.1
  obtain ⟨hpos,hrel⟩ := primal_round_error d.data.two_le hS (fun i => (hX i).1) hx
  have hg := chosen_gamma_bounds (I:=I) (f0:=d.f0) (L:=d.L) d.data.two_le d.edges r
  rw [←htarget] at hg
  have hY (i : I.Coord) : |q.primal S i|  ≤  dyadicScale d.R^10 := by
    rw [abs_of_pos (hpos i)]
    exact (hx i).1.trans (hX i).2
  have hprice := weighted_round_error d hS hD (q.primal S) hY t.y (q.prices S) hy
  let η := 1/dyadicScale d.R^202
  have hbudget : η*I.nu ≤ t.Γ/32 := eta_budget hB hb.edges_le hg.1
  have hres : η*I.nu + ∑ i, |q.primal S i*(I.AT t.y i-I.AT (q.prices S) i)|  ≤
      Real.sqrt (I.m*t.Γ) := by
    exact (add_le_add (le_refl (η*I.nu)) hprice).trans
      (round_residual_budget hB d.edges hb.edges_le hg.1 hg.2)
  obtain ⟨hinv,hcost⟩ := rounded_refine_inv d.curvature d.w d.linear ht hpos
    (fun i => (hx i).1) (η := η) (by dsimp [η]; positivity) (eta_small hB) hrel hbudget hres
  exact ⟨hs.valid,(Nat.le_succ r).trans hs.refinements_le,hstage,htarget,hinv,fun _ => hcost,hs.scale⟩

/-- One actual finite readout from a valid solver buffer yields
the next active driver state, retaining its exact scheduled stage
and decrementing the refinement target. -/
-- Sketch: The represented readout obeys the two independent
-- rounding bounds. Decode the actual solver buffer and use the
-- certified conceptual margin and next-stage accuracy relation.
theorem updatePlan_correct (d : LinearProblem I) {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r+1) s)
    (p : PointData I.n I.m I.J) (S : ℕ) (hS : sharpGrid d.R ≤ S) (st : I.Stage) (Γ : ℝ)
    (hst : st=s.st) (hΓ : Γ=5*s.Γ) {hτ : 0 ≤ st.tau}
    (c : TrimmedCallInput (p.model S st Γ) d.w d.L d.ε hτ) (k : ℕ)
    (x : IpmIn V I.n I.m I.J c.cuts.length I.K)
    (hi : ∀ w e, e ∈ x.inc w ↔ x.tail e=w ∨ x.head e=w)
    (ht : x.tail=I.G.tail) (hh : x.head=I.G.head)
    (hc : ∀ j : Fin c.cuts.length, (x.cuts j).toFinset=c.cuts.get j)
    (hD : (c.overlap:ℝ) ≤ dyadicScale d.R^8)
    (α h : Fraction) (hα : α.model=c.params.alpha) (hstep : h.model=c.params.h)
    (z : Storage.Dynamic) (hz : trimmedRefines d c k z) :
    let N := (trimmedProgram d c k).n
    let rv := coordinates c.saddle z
    let q := (updatePlan p x S N α h rv.1 rv.2).value
    ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r (q.model S st (Γ/10)) := by
  intro N rv q
  let t := trimmedPoint d c k z
  have hst' : t.st=s.st := hst
  have hΓ' : t.Γ=s.Γ/2 := by change Γ/10=_; rw [hΓ]; ring
  have hNp : 0 < N := pow_pos (by decide) _
  have hSp : 0 < S := (sharpGrid_pos d.R).trans_le hS
  have hP (i : I.Coord) : q.primal S i ≤ t.X i ∧ t.X i-q.primal S i<1/(S:ℝ) := by
    let p' := (priceMovePlan p x S N (α*h) rv.2).value
    have hp' : p'.primal S = p.primal S := by
      funext i
      exact congrArg (GridBracket.point S) (priceMovePlan_primal p x S N (α*h) rv.2 i)
    have he := p'.primalMovePlan_bounds S N hSp hNp h rv.1 i
    change (p'.primalMovePlan N h rv.1).value.primal S i ≤ _ ∧ _ at he
    rw [hp',hstep] at he
    exact he
  have hY (i : I.Row) : |t.y i-q.prices S i| ≤ (2*(c.overlap:ℝ)+1)/S := by
    have he := priceMovePlan_error p c.cuts x hi ht hh hc c.sparse.overlap S N hSp hNp α h rv.2 i
    have hq : q.prices S i=(priceMovePlan p x S N (α*h) rv.2).value.prices S i :=
      congrArg (value S) (PointData.primalMovePlan_prices _ N h rv.1 i)
    rw [hα,hstep,←hq] at he
    exact he
  exact rounded_active d hs hst' hΓ' hz hS hD q hP hY

end BlockFlow.Impl.Finite.Outer
