import BlockFlow.Rbcd.Ellipsoid.Solver.DenseRun
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedBridge
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedRootRange
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedVolume

/-! Bounded dense solver with finite root precision. Each rejected
center is updated by the actual root bisection and enlarged shape.
The invariant combines retained-ball containment, determinant
progress on exhaustion, and public bounds for every future root. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec
open scoped RealInnerProductSpace

variable {V : Type} {n : Nat}

def roundedRunM [Inhabited V] (probe : DomainCall V n) (M : Nat) :
    Nat → Frame V n → Method (OpRet V) (DenseResult V n)
  | 0,s => pure (none,s)
  | k+1,s => do
    let a ← probe s.1
    match a with
    | none => pure (some s.1,s)
    | some a =>
      let t ← roundedCutM M s a
      roundedRunM probe M k t

theorem roundedRunM_within [Inhabited V] (probe : DomainCall V n) (M P hCost : Nat)
    (hp : ∀ x,(probe x).Within (opFee hCost) P) (k : Nat) (s : Frame V n) :
    (roundedRunM probe M k s).Within (opFee hCost) (k*(P+(7*n^2+7*n+9+(3+4*Root.rounds n M)))) := by
  induction k generalizing s with
  | zero => simpa [roundedRunM] using (Method.within_pure ((none,s) : DenseResult V n) (opFee hCost))
  | succ k ih =>
    let F := 7*n^2+7*n+9+(3+4*Root.rounds n M)
    change (roundedRunM probe M (k+1) s).Within (opFee hCost) ((k+1)*(P+F))
    rw [roundedRunM,Nat.succ_mul k (P+F),show k*(P+F)+(P+F)=P+(F+k*(P+F)) by omega]
    refine (hp s.1).bind ?_
    intro a
    cases a with
    | none => exact Method.within_pure _ _
    | some a => exact (roundedCutM_within M s a hCost).bind ih

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def RoundedPost (u : E) (r : ℝ) (good : E→Prop) (k : Nat) (s : State E) (z : Solver.Result E) : Prop :=
  z.2.Valid u r ∧
    match z.1 with
    | none => |LinearMap.det z.2.factor|≤roundedDecay E k*|LinearMap.det s.factor|
    | some x => good x

-- Sketch: Induct on the actual loop fuel, carrying the iteration
-- index and transpose bound. The geometric state observes the
-- matrix method exactly. The normalized cut preserves the same
-- halfspace, and root_range proves that its actual bisection has
-- sufficient precision. Each cut shrinks the determinant by the
-- enlarged-update factor. Exhaustion counts every used visit.
theorem roundedRunM_correct (b : OrthonormalBasis (Fin n) ℝ E)
    {u : E} {r : ℝ} {good : E→Prop} (hr : 0<r) (hd : 2≤n)
    (probe : DomainCall ℝ n) (probeRef : E→Option E)
    (hp : ∀ x,evalExact (probe (coordinates b x))=(probeRef x).map (coordinates b))
    (hgood : ∀ x,ProbeSpec u r good x (probeRef x))
    (B M : Nat) (hlo : ((2:ℝ)^B)⁻¹≤r) (k i : Nat) (s : State E)
    (hs : s.Valid u r) (hbound : TransposeBound s ((2:ℝ)^(B+4*i)))
    (hM : rootExponent n B (i+k)≤M) :
    ∃ z : Solver.Result E, evalExact (roundedRunM probe M k (frame b s))=observe b z ∧
      RoundedPost u r good k s z := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd' : 2≤Module.finrank ℝ E := hn ▸ hd
  induction k generalizing i s with
  | zero =>
    refine ⟨(none,s),rfl,hs,?_⟩
    simp [roundedDecay]
  | succ k ih =>
    rw [roundedRunM,evalExact_bind]
    have hcenter : (frame b s).1=coordinates b s.center := rfl
    rw [hcenter,hp]
    have hcut := hgood s.center
    cases ha : probeRef s.center with
    | none =>
      rw [ha] at hcut
      exact ⟨(some s.center,s),rfl,hs,hcut⟩
    | some a =>
      rw [ha] at hcut
      let v := normalized b a
      have hv : v≠0 := by
        have hh := (normalized_spec b hcut.1 (0:E)).2.1
        intro he
        change 1≤‖v‖ at hh
        rw [he,norm_zero] at hh
        norm_num at hh
      have hvcut : Metric.closedBall u r ⊆ {x | ⟪v,x-s.center⟫≤0} := by
        intro x hx
        exact (normalized_spec b hcut.1 (x-s.center)).1.mpr (hcut.2 hx)
      have hne := pullback_ne_zero hr hs hv
      have hprec : rootExponent n B i≤M := by unfold rootExponent at *; omega
      let z := evalExact (Root.rootM n M (cutMass s.factor s.transpose v))
      have hz : RootClose (Module.finrank ℝ E) (cutMass s.factor s.transpose v) z := by
        rw [hn]
        exact root_range b hr hs hcut.1 hlo hbound hprec
      let t := roundedAdvance s v z
      have ht : t.Valid u r := rounded_valid hr hd' hs hv hvcut hz
      have htb : TransposeBound t ((2:ℝ)^(B+4*(i+1))) := advance_bound_pow hd' hne hbound
      have hdet := rounded_progress (z:=z) hd' hne
      change ∃ out : Solver.Result E, evalExact (roundedCutM M (frame b s) (coordinates b a) >>= roundedRunM probe M k)=observe b out ∧ RoundedPost u r good (k+1) s out
      rw [evalExact_bind,roundedCutM_rep b M s a hs.1 hne hd]
      obtain ⟨out,he,hpost⟩ := ih (i+1) t ht htb (by unfold rootExponent at *; omega)
      refine ⟨out,he,hpost.1,?_⟩
      rcases ho : out.1 with _|x
      · have hp' := hpost.2
        rw [ho] at hp'
        change |LinearMap.det out.2.factor|≤roundedDecay E k*|LinearMap.det t.factor| at hp'
        have h := hp'.trans (mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le)
        rw [← mul_assoc,roundedDecay_succ] at h
        exact h
      · simpa only [ho] using hpost.2

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
