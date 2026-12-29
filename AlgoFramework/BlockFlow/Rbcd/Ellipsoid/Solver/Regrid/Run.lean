import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Cut

/-! # Regridded ellipsoid loop

The update uses the existing finite root method, followed by a
supplied grid conversion. The mathematical observation of that
conversion is specified separately from its arithmetic provider. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine BlockFlow.Spec
open scoped RealInnerProductSpace

variable {V : Type} {n : Nat}

/-- The projection is a separate arithmetic call, so its work
is included in the per-visit fee even on arbitrary replies. -/
def runM [Inhabited V] (probe : Dense.DomainCall V n)
    (project : Dense.Frame V n→Method (OpRet V) (Dense.Frame V n)) (M : Nat) :
    Nat → Dense.Frame V n → Method (OpRet V) (Dense.DenseResult V n)
  | 0,s => pure (none,s)
  | k+1,s => do
    let a ← probe s.1
    match a with
    | none => pure (some s.1,s)
    | some a =>
      let t ← Dense.roundedCutM M s a
      let w ← project t
      runM probe project M k w

-- Sketch: every rejected probe pays for one root/cut and one
-- projection, then one fewer remaining visit.
theorem runM_within [Inhabited V] (probe : Dense.DomainCall V n)
    (project : Dense.Frame V n→Method (OpRet V) (Dense.Frame V n))
    (M P H hCost : Nat) (hp : ∀ x,(probe x).Within (opFee hCost) P)
    (hj : ∀ x,(project x).Within (opFee hCost) H) (k : Nat) (s : Dense.Frame V n) :
    (runM probe project M k s).Within (opFee hCost)
      (k*(P+(7*n^2+7*n+9+(3+4*Root.rounds n M))+H)) := by
  induction k generalizing s with
  | zero => simpa [runM] using (Method.within_pure ((none,s) : Dense.DenseResult V n) (opFee hCost))
  | succ k ih =>
    let F := 7*n^2+7*n+9+(3+4*Root.rounds n M)
    change (runM probe project M (k+1) s).Within (opFee hCost) ((k+1)*(P+F+H))
    rw [runM,Nat.succ_mul k (P+F+H),show k*(P+F+H)+(P+F+H)=P+(F+(H+k*(P+F+H))) by omega]
    refine (hp s.1).bind ?_
    intro a
    cases a with
    | none => exact Method.within_pure _ _
    | some a => exact (Dense.roundedCutM_within M s a hCost).bind fun t =>
        (hj t).bind ih

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def decay (n k : Nat) : ℝ := Real.exp (-(k:ℝ)/(8*((n:ℝ)+1)))

theorem decay_succ (n k : Nat) :
    decay n k*Real.exp (-1/(8*((n:ℝ)+1)))=decay n (k+1) := by
  unfold decay
  rw [←Real.exp_add,Nat.cast_succ]
  congr 1
  ring

def Post (u : E) (r : ℝ) (good : E→Prop) (n k : Nat)
    (s : State E) (z : Solver.Result E) : Prop :=
  z.2.Valid u r ∧
    match z.1 with
    | none => |LinearMap.det z.2.factor|≤decay n k*|LinearMap.det s.factor|
    | some x => good x

-- Sketch: use the observed root/cut/projection state on each
-- rejected center. Its retained ball and directional growth
-- enable exactly the same root range on the next visit.
theorem runM_correct (b : OrthonormalBasis (Fin n) ℝ E)
    {u : E} {r : ℝ} {good : E→Prop} (hr : 0<r) (hd : 2≤n)
    (probe : Dense.DomainCall ℝ n) (probeRef : E→Option E)
    (hp : ∀ x,evalExact (probe (Dense.coordinates b x))=(probeRef x).map (Dense.coordinates b))
    (hgood : ∀ x,ProbeSpec u r good x (probeRef x))
    (project : Dense.Frame ℝ n→Method (OpRet ℝ) (Dense.Frame ℝ n))
    (B M : Nat) (hlo : ((2:ℝ)^B)⁻¹≤r)
    (hj : ∀ s,evalExact (project s)=decode (grid n B) (frameWords (grid n B) (gamma n) s))
    (k i : Nat) (s : State E) (hs : s.Valid u r)
    (hbound : TransposeBound s ((2:ℝ)^(B+4*i)))
    (hM : Dense.rootExponent n B (i+k)≤M) :
    ∃ z : Solver.Result E, evalExact (runM probe project M k (Dense.frame b s))=Dense.observe b z ∧
      Post u r good n k s z := by
  induction k generalizing i s with
  | zero => refine ⟨(none,s),rfl,hs,?_⟩; simp [decay]
  | succ k ih =>
    rw [runM,evalExact_bind]
    have hcenter : (Dense.frame b s).1=Dense.coordinates b s.center := rfl
    rw [hcenter,hp]
    have hcut := hgood s.center
    cases ha : probeRef s.center with
    | none =>
      rw [ha] at hcut
      exact ⟨(some s.center,s),rfl,hs,hcut⟩
    | some a =>
      rw [ha] at hcut
      have hprec : Dense.rootExponent n B i≤M := by unfold Dense.rootExponent at *; omega
      obtain ⟨t,ht,hframe,hdet,htb⟩ := cut_valid b hr hd hs hcut.1 hcut.2 B M i hlo hbound hprec
      change ∃ z : Solver.Result E, evalExact (Dense.roundedCutM M (Dense.frame b s)
        (Dense.coordinates b a) >>= fun w=>project w >>= runM probe project M k)=Dense.observe b z ∧
        Post u r good n (k+1) s z
      rw [evalExact_bind,evalExact_bind,hj,←hframe]
      obtain ⟨out,he,hpost⟩ := ih (i+1) t ht htb (by unfold Dense.rootExponent at *; omega)
      refine ⟨out,he,hpost.1,?_⟩
      rcases ho : out.1 with _|x
      · have hp' := hpost.2
        rw [ho] at hp'
        change |LinearMap.det out.2.factor|≤decay n k*|LinearMap.det t.factor| at hp'
        have hh := hp'.trans (mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le)
        rw [←mul_assoc,decay_succ] at hh
        exact hh
      · simpa only [ho] using hpost.2

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
