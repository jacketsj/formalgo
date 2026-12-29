import BlockFlow.Algo.Solve
import BlockFlow.Impl.NewPoint
import BlockFlow.Impl.BuildDataRep

/-!
# A2: one refinement step (task A2)

`refineStepM`: build the solver data and `F` coefficients (L3a), solve with retries (A2c), and
on success compute the new point (L3d). Generic over the opaque scalar type (D12). The solver's
request types are indexed by a saddle system `S`; generic code takes `S` as a parameter with
dimension equalities (at the real instance they are `rfl`) and casts the built data along them.

`refineStepM_spec`: at `ℝ`, for the real system `S = reindexE (system X y st (fun _ => w) 𝒞 …)`,
the output is `none` or the new point of `solveVal`'s iterate (which passes the residual test).
`refine_pass` (math): a passing iterate of the reindexed system gives the conclusion of the
refinement lemma P8 for the new point (via the `reindexE` transfer lemmas).

Frozen (manager-written).
-/

namespace BlockFlow.Algo

open Engine Engine.Independent Engine.Stochastic BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Impl
  BlockFlow.Ipm.Saddle

/-- One refinement step. -/
def refineStepM {V : Type} [Inhabited V] {n m J L K : ℕ} (S : SaddleSystem)
    (hN : m + (m + J) = S.N) (hp : L + J = S.p) (hq : m + (m + K) = S.q)
    (x : IpmIn V n m J L K) (η B' Bcut : V) (D nUp nDown nBis Kt : ℕ)
    (gs : List (Fin Kt → Fin D × Fin D)) : Method (OpRet V) (Option (IpmPoint V n m J)) := do
  let out ← buildDataM x
  let d : SysData V S.N S.p S.q := hN ▸ hp ▸ hq ▸ out.1
  let cf : FCoefs V S.N := hN ▸ out.2
  let o ← solveM S d cf x.h η B' Bcut D nUp nDown nBis Kt gs
  match o with
  | none => pure none
  | some (r, v) => do
      let pt ← newPointM x (hN.symm ▸ r) (hp.symm ▸ v)
      pure (some pt)

private lemma a2_coord_eq {S : SaddleSystem} {d1 d2 : SysData ℝ S.N S.p S.q}
    (h1 : d1.Rep S) (h2 : d2.Rep S) : d1.coord = d2.coord := by
  funext i
  have h1l : S.blk (d1.coord i) = i := h1.1 i
  have h2r : d2.coord (S.blk (d1.coord i)) = d1.coord i := h2.2.1 (d1.coord i)
  calc d1.coord i = d2.coord (S.blk (d1.coord i)) := h2r.symm
    _ = d2.coord i := by rw [h1l]

private lemma a2_runOf_congr (S : SaddleSystem) (d1 d2 : SysData ℝ S.N S.p S.q)
    (B' Bcut : ℝ) (D nUp nDown nBis K : ℕ) (g : Fin K → Fin D × Fin D)
    (hcoord : d1.coord = d2.coord) :
    runOf S d1 B' Bcut D nUp nDown nBis K g = runOf S d2 B' Bcut D nUp nDown nBis K g := by
  have hresp : respFun S d1 nUp nDown nBis = respFun S d2 nUp nDown nBis := by
    funext r v i
    simp [respFun, hcoord]
  unfold runOf
  rw [hresp]

private lemma a2_attemptVal_congr (S : SaddleSystem) (d1 d2 : SysData ℝ S.N S.p S.q)
    (η B' Bcut : ℝ) (D nUp nDown nBis K : ℕ) (g : Fin K → Fin D × Fin D)
    (hcoord : d1.coord = d2.coord) :
    attemptVal S d1 η B' Bcut D nUp nDown nBis K g =
      attemptVal S d2 η B' Bcut D nUp nDown nBis K g := by
  unfold attemptVal
  rw [a2_runOf_congr S d1 d2 B' Bcut D nUp nDown nBis K g hcoord]

private lemma a2_solveVal_congr (S : SaddleSystem) (d1 d2 : SysData ℝ S.N S.p S.q)
    (η B' Bcut : ℝ) (D nUp nDown nBis K : ℕ) (gs : List (Fin K → Fin D × Fin D))
    (hcoord : d1.coord = d2.coord) :
    solveVal S d1 η B' Bcut D nUp nDown nBis K gs =
      solveVal S d2 η B' Bcut D nUp nDown nBis K gs := by
  have hfun : attemptVal S d1 η B' Bcut D nUp nDown nBis K =
      attemptVal S d2 η B' Bcut D nUp nDown nBis K := by
    funext g
    exact a2_attemptVal_congr S d1 d2 η B' Bcut D nUp nDown nBis K g hcoord
  unfold solveVal
  rw [hfun]

-- Sketch: `Method.link_bind`/`ensures_bind`; `buildDataM_rep` (L3a) gives `d.Rep S` and the
-- coefficient formulas, which with `Ipm.Saddle.F_closed` (P11a) and `reindexE` (its `F` field)
-- give the `hF` hypothesis of `solveM_spec` (A2c); then `newPointM_spec` (L3d). The casts are
-- along `rfl` (`hN hp hq` are `rfl` for this `S`).
set_option maxHeartbeats 1000000 in
/-- **Correctness at `ℝ`.** -/
theorem refineStepM_spec (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (η : ℝ) {B' : ℝ} (hB' : 0 < B') (Bcut : ℝ) (D : ℕ) [NeZero D] (nUp nDown nBis Kt : ℕ)
    (gs : List (Fin Kt → Fin D × Fin D)) :
    let S := (system X y st (fun _ => w) 𝒞 hyp hτ).reindexE
      ((Fintype.equivFin I.Coord).symm.trans (numC I))
      ((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans (numP I 𝒞.length))
      ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))
    ∀ d : SysData ℝ S.N S.p S.q, d.Rep S →
    ((refineStepM S rfl rfl rfl x η B' Bcut D nUp nDown nBis Kt gs).link exact).Ensures
      (fun o => o = (solveVal S d η B' Bcut D nUp nDown nBis Kt gs).map (fun s =>
        let X' := moved I X h (fun c => s.1 (numC I c))
        let y' := movedPrices I X 𝒞 y α h (fun k => s.2 (numP I 𝒞.length k))
        (I.flowOf X', I.slackOf X', I.loadOf X', fun u => y' (.inl u),
          fun e => y' (.inr (.inl e)), fun j => y' (.inr (.inr j))))) := by
  intro S d hd
  have hxh : x.h = h := by
    rcases hx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hxh, _, _, _⟩
    exact hxh
  unfold refineStepM
  rw [Method.link_bind, Method.ensures_bind]
  refine (buildDataM_rep I X y st w 𝒞 hyp hτ x hx).weaken ?_
  intro out hout
  rcases hout with ⟨hrep, hcoefs⟩
  have hF : ∀ c t,
      out.2.1 c * (out.2.2.1 c -
          out.2.2.2 c / (if 0 < 1 + x.h * t then 1 + x.h * t else 1)) =
        S.F (fun _ => t) c := by
    intro c t
    rw [hcoefs c |>.1, hcoefs c |>.2.1, hcoefs c |>.2.2]
    let eN : Fin (Fintype.card I.Coord) ≃ Fin (I.m + (I.m + I.J)) :=
      (Fintype.equivFin I.Coord).symm.trans (numC I)
    have hcancel : (Fintype.equivFin I.Coord).symm (eN.symm c) = (numC I).symm c := by
      simp [eN]
    have hfc := F_closed X y st w 𝒞 hyp hτ (eN.symm c) t
    have hSval : S.F (fun _ => t) c =
        (system X y st (fun _ => w) 𝒞 hyp hτ).F (fun _ => t) (eN.symm c) := by
      rfl
    rw [hSval, hfc, hcancel]
    rw [hxh]
    unfold fac
    rfl
  rw [Method.link_bind, Method.ensures_bind]
  refine (solveM_spec S out.1 hrep out.2 x.h hF η hB' Bcut D nUp nDown nBis Kt gs).weaken ?_
  intro o ho
  rw [ho]
  have hval := a2_solveVal_congr S out.1 d η B' Bcut D nUp nDown nBis Kt gs
    (a2_coord_eq hrep hd)
  dsimp only
  rw [hval]
  cases hsv : solveVal S d η B' Bcut D nUp nDown nBis Kt gs with
  | none => rfl
  | some s =>
      rcases s with ⟨r, v⟩
      simp only [Option.map_some]
      rw [Method.link_bind, Method.ensures_bind]
      refine (newPointM_spec I X y st w 𝒞 hyp.pos x hx r v).weaken ?_
      intro pt hpt
      rw [hpt]
      rfl

end BlockFlow.Algo
