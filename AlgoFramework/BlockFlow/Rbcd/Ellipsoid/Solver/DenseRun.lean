import BlockFlow.Rbcd.Ellipsoid.Solver.DenseProbeExact
import BlockFlow.Rbcd.Ellipsoid.Solver.Exact

/-! # Priced dense central-cut iteration

The actual bounded scalar method shares the old matrix and the
normal returned by the probe, and submits one central-cut update
per rejected center. The factor in the geometric proof is only
used to certify the represented execution. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec

abbrev DenseResult (V : Type) (n : Nat) := Option (Vec V n) × Frame V n

variable {V : Type} {n : Nat}

def runM [Inhabited V] (probe : DomainCall V n) (root : V → Method (OpRet V) V) :
    Nat → Frame V n → Method (OpRet V) (DenseResult V n)
  | 0,s => pure (none,s)
  | k+1,s => do
    let a ← probe s.1
    match a with
    | none => pure (some s.1,s)
    | some a =>
      let t ← cutM root s a
      runM probe root k t

-- Sketch: Each round is a probe followed by at most one dense
-- cut update. The induction prices all reply paths, including
-- exhaustion and early successful return.
theorem runM_within [Inhabited V] (probe : DomainCall V n) (root : V → Method (OpRet V) V)
    (hCost P B : Nat) (hp : ∀ x,(probe x).Within (opFee hCost) P)
    (hr : ∀ z,(root z).Within (opFee hCost) B) (k : Nat) (s : Frame V n) :
    (runM probe root k s).Within (opFee hCost) (k*(P+(6*n^2+4*n+7+B))) := by
  induction k generalizing s with
  | zero => simp only [runM,Nat.zero_mul]; exact Method.within_pure _ _
  | succ k ih =>
    rw [runM]
    refine ((hp s.1).bind (m := (6*n^2+4*n+7+B)+k*(P+(6*n^2+4*n+7+B))) ?_).mono ?_
    · intro a
      cases a with
      | none => exact (Method.within_pure _ _).mono (Nat.zero_le _)
      | some a => exact (cutM_within root s a hCost B hr).bind (ih)
    · rw [Nat.succ_mul k (P+(6*n^2+4*n+7+B))]
      omega

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def observe (b : OrthonormalBasis (Fin n) ℝ E) (r : Solver.Result E) : DenseResult ℝ n :=
  (r.1.map (coordinates b),frame b r.2)

-- Sketch: The exact probe gives the same branch in both
-- procedures. At a cut the preserved ball establishes a
-- nonzero pullback, allowing the coordinate update theorem.
-- Induct at the represented next state with its retained ball.
theorem runM_rep (b : OrthonormalBasis (Fin n) ℝ E) {p : ProbeData E} (h : Analytic p)
    (probe : DomainCall ℝ n) (root : ℝ → Method (OpRet ℝ) ℝ)
    (hp : ∀ x,evalExact (probe (coordinates b x))=(p.probe x).map (coordinates b))
    (hr : ∀ z,evalExact (root z)=Real.sqrt z) (hd : 2≤n)
    (k : Nat) (s : State E) (hs : s.Valid h.u h.r) :
    evalExact (runM probe root k (frame b s))=observe b (runExact p k s) := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd' : 2≤Module.finrank ℝ E := hn ▸ hd
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [runM,runExact,evalExact_bind]
    have hcenter : (frame b s).1=coordinates b s.center := rfl
    rw [hcenter,hp]
    cases he : p.probe s.center with
    | none => rfl
    | some a =>
      have hcut := probe_valid h s.center
      rw [he] at hcut
      obtain ⟨hv,_⟩ := advance_valid h.r_pos hd' hs hcut.1 hcut.2
      change evalExact (cutM root (frame b s) (coordinates b a) >>= runM probe root k)=
        observe b (runExact p k (advance s a))
      rw [evalExact_bind,cutM_rep root b s a hs.1 (pullback_ne_zero h.r_pos hs hcut.1) hd hr]
      exact ih (advance s a) hv

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
