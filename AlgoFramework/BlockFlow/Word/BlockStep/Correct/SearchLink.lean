import BlockFlow.Word.BlockStep.Search
import BlockFlow.Word.BlockStep.Correct.Link
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Projection

/-! The rational search is the real search when the probes agree at the
rational grid centers. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.RationalWords BlockFlow.Spec
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

set_option maxRecDepth 4096

variable {n : ℕ}

/-- All entries lie on the grid `1/G`. -/
def OnGrid (G : ℕ) (y : Fin n → ℚ) : Prop := ∀ a, ∃ t : ℤ, y a = (t:ℚ) / G

theorem projectRat_grid (G : ℕ) (s : Dense.Frame ℚ n) : OnGrid G (projectRat G s).1 := by
  intro a
  refine ⟨((projectWords G (packRat s)).1 a).1 - ((projectWords G (packRat s)).1 a).2, ?_⟩
  change RationalWords.decode (_, G) = _
  rw [RationalWords.decode_eq]
  rfl

/-- The real clamp of a frame. -/
noncomputable def clampR (K : ℕ) (s : Dense.Frame ℝ n) : Dense.Frame ℝ n :=
  (fun i => max (-(K:ℝ)) (min (K:ℝ) (s.1 i)), fun i j => max (-(K:ℝ)) (min (K:ℝ) (s.2 i j)))

/-- The real image of `projectL`. -/
noncomputable def projectR (G K : ℕ) (s : Dense.Frame ℝ n) : Method (OpRet ℝ) (Dense.Frame ℝ n) :=
  pure (Regrid.decode G (frameWords G (gamma n) (clampR K s)))

theorem projectR_bounded (G K : ℕ) (s : Dense.Frame ℝ n) (h1 : ∀ j, |s.1 j| ≤ K)
    (h2 : ∀ j k, |s.2 j k| ≤ K) :
    evalExact (projectR G K s) = Regrid.decode G (frameWords G (gamma n) s) := by
  have hc : ∀ a : ℝ, |a| ≤ K → max (-(K:ℝ)) (min (K:ℝ) a) = a := fun a h => by
    obtain ⟨h3, h4⟩ := abs_le.1 h
    rw [min_eq_right h4, max_eq_right h3]
  have : clampR K s = s := by
    refine Prod.ext (funext fun j => hc _ (h1 j)) (funext fun j => funext fun k => hc _ (h2 j k))
  unfold projectR
  rw [evalExact_pure, this]

theorem castF_project (G K : ℕ) (s : Dense.Frame ℚ n) :
    castF (projectRat G (clampFrame K s)) =
      Regrid.decode G (frameWords G (gamma n) (clampR K (castF s))) := by
  have hc : realFrame (clampFrame K s) = clampR K (castF s) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => funext fun k => ?_)
    · simp only [realFrame, clampFrame, clampQ, clampR, castF, castV, Rat.cast_max,
        Rat.cast_min, Rat.cast_neg, Rat.cast_natCast]
    · simp only [realFrame, clampFrame, clampQ, clampR, castF, castM, Rat.cast_max,
        Rat.cast_min, Rat.cast_neg, Rat.cast_natCast]
  change realFrame (decodeRat G (projectWords G (packRat (clampFrame K s)))) = _
  rw [decodeRat_real, projectWords_eq, ratioFrame_packRat, hc]

section
variable (G K M : ℕ) (probe : Dense.DomainCall ℚ n) (probe' : Dense.DomainCall ℝ n)
  (hp : ∀ y, OnGrid G y → Lifts (Option.map castV) (probe y) (probe' (castV y)))

include hp

theorem lifts_tightRun (m : ℕ) (s : Dense.Frame ℚ n) (hs : OnGrid G s.1) :
    Lifts (fun o => (o.1.map castV, castF o.2)) (tightRunM probe (projectL G K) M m s)
      (tightRunM probe' (projectR G K) M m (castF s)) := by
  induction m generalizing s with
  | zero => exact Lifts.pure rfl
  | succ m ih =>
    unfold tightRunM
    refine (hp s.1 hs).bind fun a _ => ?_
    cases a with
    | none => exact Lifts.pure rfl
    | some a =>
      refine (lifts_tightCut M s a).bind fun t _ => ?_
      have hj : Lifts castF (projectL G K t) (projectR G K (castF t)) := by
        unfold projectL projectR
        exact Lifts.pure (castF_project G K t).symm
      refine hj.bind fun w hw => ?_
      have : w = projectRat G (clampFrame K t) := (Option.some.inj hw).symm
      exact ih w (this ▸ projectRat_grid G _)

theorem lifts_search (R tol : ℚ) (b : ℕ) :
    Lifts (fun o => (o.1.map castV, castF o.2))
      (searchM probe (projectL G K) (fun _ => 0) R tol M b)
      (searchM probe' (projectR G K) (castV fun _ => 0) (R:ℝ) (tol:ℝ) M b) := by
  unfold searchM
  have hi : Lifts (fun a : Dense.Initial ℚ n => (⟨(a.zero:ℝ), (a.radiusSq:ℝ), (a.tolSq:ℝ),
      castF a.state⟩ : Dense.Initial ℝ n)) (Dense.initialM (fun _ => 0) R tol)
      (Dense.initialM (castV fun _ => 0) (R:ℝ) (tol:ℝ)) := by
    unfold Dense.initialM
    refine (Lifts.const 0).bind fun z _ => ?_
    refine (Lifts.mul _ _).bind fun r _ => ?_
    refine (Lifts.mul _ _).bind fun t _ => ?_
    have hP : Lifts castM
        (Method.gather fun i : Fin n => Method.gather fun j : Fin n =>
          (pure (if i = j then r else z) : Method (OpRet ℚ) ℚ))
        (Method.gather fun i : Fin n => Method.gather fun j : Fin n =>
          (pure (if i = j then (r:ℝ) else (z:ℝ)) : Method (OpRet ℝ) ℝ)) :=
      Lifts.gather (φ := castV) fun i => Lifts.gather (φ := fun a : ℚ => (a:ℝ)) fun j =>
        Lifts.pure (by split <;> rfl)
    exact hP.bind fun P _ => Lifts.pure rfl
  refine hi.bind fun init h => ?_
  refine lifts_tightRun G K M probe probe' hp _ init.state ?_
  intro a
  have : init.state.1 = fun _ => 0 := by
    unfold Dense.initialM at h
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some] at h
    obtain ⟨P, _, hP⟩ := Option.bind_eq_some_iff.1 h
    rw [evalRat_pure] at hP
    rw [← Option.some.inj hP]
  exact ⟨0, by rw [this]; simp⟩

end

end BlockFlow.Word.BlockStep
