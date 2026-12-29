import BlockFlow.Impl.Finite.OuterPhysicalSeed
import BlockFlow.Impl.Finite.OuterWidthProvider
import BlockFlow.Impl.Finite.OuterTrimWidth
import Engine.Library.MergeSort.Work

/-! Independent physical cursor invariant for every possible
reply to the point-width-guarded refinement service. The point
reserve is reset after each accepted refinement, and only
objective-stage doubling can grow it between refinements. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer

variable (P : Input)

/-- Point width plus the exact number of possible boundary doublings. -/
def pointPhaseBits (a ell g : ℕ) : Phase → ℕ
  | .penalty _ => pointBits a ell g
  | .objective k => pointBits a ell g+k

/-- Each physically reachable cursor has bounded stage and point
words, even when its previous numerical callback was inaccurate. -/
def PhysicalCursor (a ell g : ℕ) (c : P.FiniteCursor) : Prop :=
  P.PhysicalStage ell c ∧ c.point.WordFits (pointPhaseBits a ell g c.phase)

/-- Physical point width at any reached stage, including all legal
boundary doublings. -/
-- Sketch: Use the retained phase cap to bound the word exponent.
theorem physicalCursor_width (a ell g : ℕ) (c : P.FiniteCursor)
    (h : P.PhysicalCursor a ell g c) : c.point.WordFits (pointBits a ell g+12*ell) := by
  apply h.2.mono
  have hp := h.1.2.2
  cases hphase : c.phase <;> simp only [hphase,pointPhaseBits] at hp ⊢ <;> omega

/-- The actual boundary preserves the point component of the
physical invariant. Only objective doubling needs one new bit. -/
-- Sketch: Inspect the deterministic phase branches, retaining
-- the old words on penalty boundaries.
theorem physicalPoint_boundary (orig : Euler.Input P.n P.m) (b : P.Setup) (S a g : ℕ)
    (c : P.FiniteCursor) (hp : c.point.WordFits (pointPhaseBits a b.ell g c.phase)) :
    continues (fun z : P.FiniteCursor => z.point.WordFits (pointPhaseBits a b.ell g z.phase))
      (P.finiteBoundaryPlan orig b S c).value := by
  rcases c with ⟨phase,left,p,st⟩
  cases phase with
  | penalty k =>
    simp only [finiteBoundaryPlan,finitePenaltyPlan]
    by_cases hk : k < 8*b.ell
    · rw [if_pos hk]; exact hp
    · rw [if_neg hk]; exact hp
  | objective k =>
    simp only [finiteBoundaryPlan,finiteObjectivePlan,Charged.thenDo_value]
    cases (P.finiteExitPlan orig b.data b.ell S p st.tau).value with
    | no => trivial
    | yes f => trivial
    | retry =>
      by_cases hk : k < 12*b.ell
      · rw [if_pos hk]
        exact hp.double.mono (by change pointBits a b.ell g+k+1 ≤ pointBits a b.ell g+(k+1); omega)
      · rw [if_neg hk]; trivial

variable {Q : Type} {R : Q → Type}

/-- All continuing replies of an actual width-guarded controller
preserve the independent point component. -/
-- Sketch: At a refinement the output guard yields the base
-- width. At a completed stage use physicalPoint_boundary.
theorem physicalPoint_step (orig : Euler.Input P.n P.m) (b : P.Setup) (S a g F : ℕ)
    (call : P.FiniteProvider R) (c : P.FiniteCursor)
    (hp : c.point.WordFits (pointPhaseBits a b.ell g c.phase)) :
    (P.finiteStep orig b S (P.widthProvider a g call F b S) c).Ensures
      (fun z => continues (fun t : P.FiniteCursor =>
        t.point.WordFits (pointPhaseBits a b.ell g t.phase)) z.value) := by
  cases hl : c.left with
  | zero =>
    simp only [finiteStep,hl,Method.ensures_pure]
    exact P.physicalPoint_boundary orig b S a g c hp
  | succ r =>
    simp only [finiteStep,hl]
    cases (singletonTrimPlan c.point S (75*b.ell+3)).value with
    | none => exact trivial
    | some q =>
      rw [Method.ensures_bind]
      refine (P.widthProvider_fits a g call F b S c q).weaken ?_
      intro out hout
      apply (Method.ensures_pure _ _).mpr
      cases hv : out.value with
      | none => simp [FiniteMeter.prepend,FiniteMeter.map,hv,continues]
      | some p =>
        simp only [FiniteMeter.prepend,FiniteMeter.map,hv,continues,FiniteCursor.advance]
        apply (hout p hv).mono
        cases c.phase <;> simp [pointPhaseBits]

/-- The complete actual step preserves both physical width
components on all continuing replies. -/
-- Sketch: Combine the independent stage and point postconditions.
theorem physicalCursor_step (orig : Euler.Input P.n P.m) (b : P.Setup) (S a g F : ℕ)
    (call : P.FiniteProvider R) (c : P.FiniteCursor) (hc : P.PhysicalCursor a b.ell g c) :
    (P.finiteStep orig b S (P.widthProvider a g call F b S) c).Ensures
      (fun z => continues (P.PhysicalCursor a b.ell g) z.value) := by
  refine (Method.ensures_both (P.physicalStage_step orig b S _ c hc.1)
    (P.physicalPoint_step orig b S a g F call c hc.2)).weaken ?_
  intro z hz
  cases hv : z.value with
  | inl t => rw [hv] at hz; exact hz
  | inr z => trivial

/-- Every actually returned trim on a physically reachable
cursor still fits its point-phase envelope. -/
-- Sketch: Conservative trim cannot increase any stored word.
theorem physicalCursor_trim (a ell g S : ℕ) (c : P.FiniteCursor)
    (hc : P.PhysicalCursor a ell g c) (q : PointData P.n P.redEdges P.redEdges)
    (hq : (singletonTrimPlan c.point S (75*ell+3)).value=some q) :
    q.WordFits (pointBits a ell g+12*ell) :=
  singletonTrim_fits c.point S _ (P.physicalCursor_width a ell g c hc) hq

/-- The actual physical seed begins with zero price words and
bounded primal words in a legal phase. -/
-- Sketch: At initialization the exact mathematical seed
-- invariant supplies the base point width; exact unreduced
-- stage initialization supplies its independent width.
theorem finiteFirst_physicalCursor (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap)
    (H : ℕ) (hH : 0<H) (b : P.Setup) (hb : Setup.Rep P F b) (a g : ℕ)
    (hW : 2*H ≤ 2^(g*b.ell)) :
    P.PhysicalCursor a b.ell g (P.finiteFirstPlan orig cap F H b).value := by
  let c := (P.finiteFirstPlan orig cap F H b).value
  have hl := P.finiteFirst_live F hF hcap a g orig cap ho hc H hH b hb
  exact ⟨P.finiteFirst_physicalStage F hF hcap orig cap ho hc H b hb,
    P.live_pointFits F hF hcap a g (2*H) b hb c hl (by omega) hW⟩

end BlockFlow.MaxFlow.Input
