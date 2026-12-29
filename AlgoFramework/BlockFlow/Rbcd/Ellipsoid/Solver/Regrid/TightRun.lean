import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightSchedule

/-! # Search loop with a uniform logarithmic root schedule

The retained ball and the sharp spectral rate allow one precision
schedule for all visits; the number of root halvings depends only
on the logarithmic radius bounds and logarithmic dimension. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine BlockFlow.Spec

variable {V : Type} {n : Nat}

def tightRunM [Inhabited V] (probe : Dense.DomainCall V n)
    (project : Dense.Frame V n→Method (OpRet V) (Dense.Frame V n)) (M : Nat) :
    Nat → Dense.Frame V n → Method (OpRet V) (Dense.DenseResult V n)
  | 0,s => pure (none,s)
  | k+1,s => do
    let a ← probe s.1
    match a with
    | none => pure (some s.1,s)
    | some a =>
      let t ← tightCutM M s a
      let w ← project t
      tightRunM probe project M k w

-- Sketch: one probe and, on a rejection, one short-root cut
-- and one paid projection before recursing.
theorem tightRunM_within [Inhabited V] (probe : Dense.DomainCall V n)
    (project : Dense.Frame V n→Method (OpRet V) (Dense.Frame V n))
    (M P H hCost : Nat) (hp : ∀ x,(probe x).Within (opFee hCost) P)
    (hj : ∀ x,(project x).Within (opFee hCost) H) (k : Nat) (s : Dense.Frame V n) :
    (tightRunM probe project M k s).Within (opFee hCost)
      (k*(P+(7*n^2+7*n+9+(3+4*Root.rounds (rootBits n) M))+H)) := by
  induction k generalizing s with
  | zero => simpa [tightRunM] using (Method.within_pure ((none,s) : Dense.DenseResult V n) (opFee hCost))
  | succ k ih =>
    let F := 7*n^2+7*n+9+(3+4*Root.rounds (rootBits n) M)
    change (tightRunM probe project M (k+1) s).Within (opFee hCost) ((k+1)*(P+F+H))
    rw [tightRunM,Nat.succ_mul k (P+F+H),show k*(P+F+H)+(P+F+H)=P+(F+(H+k*(P+F+H))) by omega]
    refine (hp s.1).bind ?_
    intro a
    cases a with
    | none => exact Method.within_pure _ _
    | some a => exact (tightCutM_within M s a hCost).bind fun t =>
        (hj t).bind ih

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Sketch: the visit index never exceeds the public fuel.
-- The cumulative spectral bound therefore fits upperBits, and
-- each cut preserves the common root-cap requirement.
theorem tightRunM_correct (basis : OrthonormalBasis (Fin n) ℝ E)
    {u : E} {r : ℝ} {good : E→Prop} (hr : 0<r) (hd : 2 ≤ n)
    (probe : Dense.DomainCall ℝ n) (probeRef : E→Option E)
    (hp : ∀ x,evalExact (probe (Dense.coordinates basis x))=(probeRef x).map (Dense.coordinates basis))
    (hgood : ∀ x,ProbeSpec u r good x (probeRef x))
    (project : Dense.Frame ℝ n→Method (OpRet ℝ) (Dense.Frame ℝ n))
    (B b M : Nat) (hlo : ((2:ℝ)^B)⁻¹ ≤ r)
    (hj : ∀ s,evalExact (project s)=decode (grid n B) (frameWords (grid n B) (gamma n) s))
    (k i : Nat) (s : State E) (hs : s.Valid u r)
    (hbound : TransposeBound s (growth n i ((2:ℝ)^B)))
    (hi : i+k ≤ fuel n b) (hM : tightRootCap n B b ≤ M) :
    ∃ z : Solver.Result E, evalExact (tightRunM probe project M k (Dense.frame basis s))=Dense.observe basis z ∧
      Post u r good n k s z := by
  induction k generalizing i s with
  | zero => refine ⟨(none,s),rfl,hs,?_⟩; simp [decay]
  | succ k ih =>
    rw [tightRunM,evalExact_bind]
    have hcenter : (Dense.frame basis s).1=Dense.coordinates basis s.center := rfl
    rw [hcenter,hp]
    have hcut := hgood s.center
    cases ha : probeRef s.center with
    | none =>
      rw [ha] at hcut
      exact ⟨(some s.center,s),rfl,hs,hcut⟩
    | some a =>
      rw [ha] at hcut
      have hW : 0 ≤ growth n i ((2:ℝ)^B) := by unfold growth; positivity
      obtain ⟨t,ht,hframe,hdet,htb⟩ := tightCut_valid basis hr hd hs hcut.1 hcut.2
        B (upperBits B b) M hlo hW hbound (growth_le n B b i (by omega)) hM
      rw [growth_succ] at htb
      change ∃ z : Solver.Result E, evalExact (tightCutM M (Dense.frame basis s)
        (Dense.coordinates basis a) >>= fun w=>project w >>= tightRunM probe project M k)=Dense.observe basis z ∧
        Post u r good n (k+1) s z
      rw [evalExact_bind,evalExact_bind,hj,←hframe]
      obtain ⟨out,he,hpost⟩ := ih (i+1) t ht htb (by omega)
      refine ⟨out,he,hpost.1,?_⟩
      rcases ho : out.1 with _|x
      · have hp' := hpost.2
        rw [ho] at hp'
        change |LinearMap.det out.2.factor| ≤ decay n k*|LinearMap.det t.factor| at hp'
        have hh := hp'.trans (mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le)
        rw [←mul_assoc,decay_succ] at hh
        exact hh
      · simpa only [ho] using hpost.2

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
