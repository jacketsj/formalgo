import BlockFlow.Ipm.Nonlinear.Cache.TickWork
import BlockFlow.Ipm.Nonlinear.OracleWork.Congruence

/-!
# Identification with the public rounded block law

At a represented state, the cached context supplies the exact
right-hand side used by the reference rounded solver. A successful
local result agrees with its mathematical response regardless of
the particular exact F provider. The retained-ball certificate
ensures that this result exists at live states.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic Ellipsoid.Solver.Dense

-- Sketch: Apply coordinate preservation to the inverse orthonormal
-- basis, then use responseVector_eq.
theorem responseVector_basis {S : SaddleSystem} {i : Fin S.q}
    (r : Fin S.N → ℝ) (z : Fin (dim S i) → ℝ) :
    responseVector (axisIndex S i) r z =
      put S i r ((basis S i).repr.symm (WithLp.toLp 2 z)) := by
  let x := (basis S i).repr.symm (WithLp.toLp 2 z)
  have h : coordinates (basis S i) x = z := by
    unfold coordinates x
    rw [LinearIsometryEquiv.apply_symm_apply]
  calc
    _ = responseVector (axisIndex S i) r (coordinates (basis S i) x) :=
      congrArg (responseVector (axisIndex S i) r) h.symm
    _ = put S i r x := responseVector_eq r x

-- Sketch: A successful result of the cached method has the same
-- response as the reference service with its own selected precision.
theorem responseM_reference {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v w}
    (hd : d.Rep S) (h : st.Rep S r v) (FCall : BlockCall S i ℝ)
    (hF : FSpec S i FCall) (R ω ρ Lip : ℝ)
    (he : evalExact (responseM d st (axisIndex S i) FCall R ω
      (bits S i R ω ρ Lip) (bits S i R ω ρ Lip+bits S i R ω ρ Lip)) = some (st,w)) :
    w = (implementation S i r v FCall hF).response R ω ρ Lip := by
  rw [responseM_eval hd h, serviceM_eval S i r v FCall hF] at he
  unfold Implementation.response
  dsimp only
  generalize hz : (evalExact (roundedSolveM (implementation S i r v FCall hF).test
    (implementation S i r v FCall hF).grad
    (coordinates (implementation S i r v FCall hF).basis (0 : Space S i)) R ω
    (bits S i R ω ρ Lip) (bits S i R ω ρ Lip+bits S i R ω ρ Lip))).1 = out at he ⊢
  cases out with
  | none => simp at he
  | some z =>
    have hresp : responseVector (axisIndex S i) r z = w := by
      have he' : some (st,responseVector (axisIndex S i) r z) = some (st,w) := he
      exact congrArg Prod.snd (Option.some.inj he')
    rw [← hresp,responseVector_basis]
    rfl

-- Sketch: Use the actual service certificate with the reference
-- radius exponents, then identify its output by the previous lemma.
theorem responseM_reference_correct {S : SaddleSystem} {i : Fin S.q}
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q} {r v w}
    (hd : d.Rep S) (h : st.Rep S r v) (FCall : BlockCall S i ℝ)
    (hF : FSpec S i FCall) {R ω ρ Lip : ℝ}
    (hr : S.Dom r) (hw : S.IsBlockResponse r v i w) (hreg : Regular S i w ρ Lip)
    (hR : 0 < R) (hω : 0 < ω) (hsize : 5*S.bCoef r i+1 ≤ R) (hrb : ∀ c, |r c| ≤ R) :
    let B := bits S i R ω ρ Lip
    let resp := (implementation S i r v FCall hF).response R ω ρ Lip
    evalExact (responseM d st (axisIndex S i) FCall R ω B (B+B)) = some (st,resp) ∧
      S.IsApproxBlockResponse r v i ω resp ∧ ∀ c, |resp c| ≤ R := by
  let cert := certificate S i hr hw hreg hR hω hsize
  let B := bits S i R ω ρ Lip
  obtain ⟨hl,hu,hb⟩ := bounds S i hR (ω := ω) (ρ := ρ) (L := Lip) cert.r_pos
  obtain ⟨w',he,ha,hbnd⟩ := responseM_correct hd h FCall hF hr hw hreg hR hω hsize hrb B (B+B) hl hu hb
  have hh := responseM_reference hd h FCall hF R ω ρ Lip he
  rw [← hh]
  exact ⟨he,ha,hbnd⟩

end BlockFlow.Ipm.Nonlinear.Cache
