import Engine.Duration
import BlockFlow.Ipm.Driver.Facts

/-!
# L6: IPM driver as a framework Dynamics

Paper §6, proof of Theorem 1.1. Each active state has the concrete
IpmState, the scheduled phase and the remaining number of refinements.
The step relation uses the successful L5 refinement contract, the
three stage changes, and the certificate test to decide whether to
return or double τ. The stage-facts contract supports the same driver
for different mathematical cost providers.

The invariant carries the numerical phase and Γ schedule alongside
IpmInv and the upper bound on τ·OPT. Correctness follows from
Dynamics.byInvariant; every finite prefix, including unsuccessful
prefixes, has a length bounded by the remaining action count.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop Engine

variable {I : BlockInstance}

/-- A running driver or its final flow and prices. -/
inductive State (I : BlockInstance)
  | active (phase : Phase) (refinementsLeft : ℕ) (s : IpmState I)
  | finished (out : ExitResult I)

/-- The driver starts at the first stage with its full refinement budget. -/
noncomputable def initialState (a : Schedule I) (X0 : I.Coord → ℝ) : State I :=
  .active (.penalty 0) a.refinements (startPoint a X0)

/-- Each active state inherits the schedule rank; a returned state has rank zero. -/
def rank (a : Schedule I) : State I → ℕ
  | .active p r _ => a.rank p r
  | .finished _ => 0

/-- One action of the driver. A successful refinement is specified by
RefineOK, while the stage changes act directly on the point and prices.
After the last refinement of an objective stage the exit service is
queried for a certified flow: a failed test permits doubling and a
passing test returns it. -/
inductive Move (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ) :
    State I → State I → Prop
  | refine (p : Phase) (r : ℕ) (s t : IpmState I) (h : RefineOK gC ε s t) :
      Move a gC ε δ (.active p (r + 1) s) (.active p r t)
  | halve (k : ℕ) (hk : k < a.halvings) (s : IpmState I) :
      Move a gC ε δ (.active (.penalty k) 0 s)
        (.active (.penalty (k + 1)) a.refinements
          (enterStage a (.penalty (k + 1)) s.X s.y))
  | drop (s : IpmState I) :
      Move a gC ε δ (.active (.penalty a.halvings) 0 s)
        (.active (.objective 0) a.refinements (enterStage a (.objective 0) s.X s.y))
  | double (k : ℕ) (hk : k < a.doublings) (s : IpmState I) (out : ExitResult I)
      (h : ExitOK gC δ s.st.tau out) (hfail : ¬ Passes gC ε δ out) :
      Move a gC ε δ (.active (.objective k) 0 s)
        (.active (.objective (k + 1)) a.refinements
          (enterStage a (.objective (k + 1)) s.X (fun r => 2 * s.y r)))
  | finish (k : ℕ) (s : IpmState I) (out : ExitResult I)
      (h : ExitOK gC δ s.st.tau out) (hpass : Passes gC ε δ out) :
      Move a gC ε δ (.active (.objective k) 0 s) (.finished out)

/-- Mathematical model of L6. -/
def dynamics (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ) :
    Dynamics (State I) (ExitResult I) where
  step := Move a gC ε δ
  returns s out := s = .finished out

/-- The target solution guarantee of paper Theorem 1.1. -/
def Solved (ε δ : ℝ) (out : ExitResult I) : Prop :=
  I.Feasible out.flow ∧ I.objective out.flow ≤ (1 + ε) * I.OPT + δ

/-- The active-state invariant. The objective-phase bound controls the
cost at the center for every future refinement. The stronger cost
bound at the stage end follows from the last successful refinement. -/
structure ActiveInv (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ)
    (p : Phase) (r : ℕ) (s : IpmState I) : Prop where
  valid : a.Valid p
  refinements_le : r ≤ a.refinements
  stage_eq : s.st = a.stage p
  gamma_eq : s.Γ = a.gamma r
  ipm : IpmInv I gC ε s
  final_cost : r = 0 → I.Gval s.st s.X ≤ 40 * I.m / ε
  scale : ScaleBound a ε p

/-- The state invariant includes the solution guarantee upon finishing. -/
def Inv (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ) :
    State I → Prop
  | .active p r s => ActiveInv a gC ε p r s
  | .finished out => Solved ε δ out

-- Sketch: Entering a stage resets the error and the nonzero refinement budget.
private theorem enter_inv {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε : ℝ}
    {p : Phase} {X : I.Coord → ℝ} {y : I.Row → ℝ}
    (hN : 0 < a.refinements) (hvalid : a.Valid p) (hscale : ScaleBound a ε p)
    (hipm : IpmInv I gC ε (enterStage a p X y)) :
    ActiveInv a gC ε p a.refinements (enterStage a p X y) := by
  exact ⟨hvalid, le_rfl, rfl, (a.gamma_initial).symm, hipm,
    fun hz => by omega, hscale⟩

/-- The start invariant follows from the stage-facts provider. -/
-- Sketch: The start stage is phase penalty 0, with the full refinement budget.
theorem initial_inv {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ : ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ) :
    Inv a gC ε δ (initialState a X0) := by
  exact enter_inv bounds.refinements_pos (Nat.zero_le _) trivial facts.start

/-- Accuracy at the stage end is sufficient for the stage transitions. -/
-- Sketch: The stage accuracy budget is γ(0) at its last refinement.
theorem final_accuracy {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {p : Phase} {s : IpmState I}
    (bounds : ScheduleBounds a ε δ ξ) (hs : ActiveInv a gC ε p 0 s) :
    s.Γ ≤ ξ ^ 2 := by
  rw [hs.gamma_eq]
  exact bounds.accuracy

/-- The error budget is at most the stage-entry value, as needed for A3b. -/
-- Sketch: The accuracy parameter is the initial 9m divided by a power of two.
theorem active_gamma_le {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε : ℝ} {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv a gC ε p r s) : s.Γ ≤ 9 * I.m := by
  rw [hs.gamma_eq]
  unfold Schedule.gamma
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

/-- The center facts needed by the L5 refinement hold in every active state. -/
-- Sketch: Use Lemma 2.1 for existence/KKT prices and the stage cost contract,
-- whose objective-phase premise is part of ActiveInv.
theorem active_center_facts {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ : ℝ} {p : Phase} {r : ℕ} {s : IpmState I}
    (facts : StageFacts a gC X0 ε δ ξ) (hs : ActiveInv a gC ε p r s) :
    (∃ Xs, Center.IsCenter I s.st Xs) ∧
    (∀ Xs, Center.IsCenter I s.st Xs →
      (∃ ys : I.Row → ℝ, ∀ i, I.residual gC s.st Xs ys i = 0) ∧
      I.Gval s.st Xs ≤ 20 * I.m / ε) := by
  obtain ⟨hex, hprice⟩ := center_facts hs.ipm
  refine ⟨hex, fun Xs hXs => ⟨hprice Xs hXs, ?_⟩⟩
  rw [hs.stage_eq] at hXs ⊢
  exact facts.center_cost p hs.valid hs.scale Xs hXs

/-- Every step preserves the full driver invariant. -/
-- Sketch: Use each L5/stage-fact transfer and the schedule identities.
-- The failed certificate test in the double case bounds the new scale
-- times OPT, by scale_of_failure. The final case uses exit_correct.
theorem inv_step {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ : ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    {s t : State I} (hs : Inv a gC ε δ s) (hm : Move a gC ε δ s t) :
    Inv a gC ε δ t := by
  cases hm with
  | refine p r s t h =>
    change ActiveInv a gC ε p (r + 1) s at hs
    change ActiveInv a gC ε p r t
    obtain ⟨hstage, hgamma, hit, hcost⟩ := h
    refine ⟨hs.valid, (Nat.le_succ r).trans hs.refinements_le, hstage.trans hs.stage_eq,
      ?_, hit, fun _ => hcost, hs.scale⟩
    rw [hgamma, hs.gamma_eq, a.gamma_refine r hs.refinements_le]
  | halve k hk s =>
    change ActiveInv a gC ε (.penalty k) 0 s at hs
    exact enter_inv bounds.refinements_pos (a.next_valid (.halve k hk)) trivial
      (facts.halve k s hk hs.stage_eq hs.ipm (final_accuracy bounds hs))
  | drop s =>
    change ActiveInv a gC ε (.penalty a.halvings) 0 s at hs
    exact enter_inv bounds.refinements_pos (a.next_valid .drop) bounds.base_scale
      (facts.drop s hs.stage_eq hs.ipm (final_accuracy bounds hs))
  | double k hk s out h hfail =>
    change ActiveInv a gC ε (.objective k) 0 s at hs
    have hbound := scale_of_failure bounds.eps_pos bounds.eps_le_one bounds.delta_pos
      hs.ipm.1.tau_pos h hfail
    have hscale : ScaleBound a ε (.objective (k + 1)) := by
      change (a.stage (.objective (k + 1))).tau * I.OPT ≤ 16 * I.m / ε
      rw [a.stage_double k, ← hs.stage_eq]
      change 2 * s.st.tau * I.OPT ≤ 16 * I.m / ε
      calc 2 * s.st.tau * I.OPT ≤ 2 * (8 * I.m / ε) := by nlinarith only [hbound]
        _ = 16 * I.m / ε := by ring
    exact enter_inv bounds.refinements_pos (a.next_valid (.double k hk)) hscale
      (facts.double k s hk hs.stage_eq hs.ipm (final_accuracy bounds hs) (hs.final_cost rfl))
  | finish k s out h hpass =>
    exact exit_correct bounds.eps_pos.le h hpass

/-- A stage end always has an action available. The last objective stage
must return, since the exit gap at the capped scale guarantees a passing test. -/
-- Sketch: Distinguish penalty and objective phases. At a penalty stage
-- use its index; at an objective stage obtain the exit candidate, test it,
-- and exclude a failed test at the cap.
theorem final_progress {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ : ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    {p : Phase} {s : IpmState I} (hs : ActiveInv a gC ε p 0 s) :
    ∃ t, Move a gC ε δ (.active p 0 s) t := by
  cases p with
  | penalty k =>
    have hk : k ≤ a.halvings := hs.valid
    by_cases hlt : k < a.halvings
    · exact ⟨_, .halve _ hlt _⟩
    · have heq : k = a.halvings := by omega
      subst k
      exact ⟨_, .drop _⟩
  | objective k =>
    have hk : k ≤ a.doublings := hs.valid
    obtain ⟨out, hout⟩ := facts.exit k s hk hs.stage_eq hs.ipm (final_accuracy bounds hs)
    by_cases hpass : Passes gC ε δ out
    · exact ⟨_, .finish _ _ _ hout hpass⟩
    · have hlt : k < a.doublings := by
        by_contra hnot
        have heq : k = a.doublings := by omega
        have hcap : 8 * I.m ≤ s.st.tau * δ := by
          rw [hs.stage_eq, heq]
          exact bounds.cap_scale
        exact hpass (passes_at_cap bounds.eps_pos.le bounds.eps_le_one bounds.delta_pos
          hs.ipm.1.tau_pos hout hcap)
      exact ⟨_, .double _ hlt _ _ hout hpass⟩

/-- The model satisfies framework partial correctness from every state
satisfying the IPM driver invariant. -/
-- Sketch: byInvariant carries the initial-state invariant along the path.
theorem correct {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ : ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ) :
    (dynamics a gC ε δ).Correct (fun i out => Inv a gC ε δ i → Solved ε δ out) := by
  refine Dynamics.byInvariant (dynamics a gC ε δ)
    (fun i out => Inv a gC ε δ i → Solved ε δ out)
    (fun i s => Inv a gC ε δ i → Inv a gC ε δ s) ?_ ?_ ?_
  · exact fun _ h => h
  · exact fun _ _ _ h hm hi => inv_step bounds facts (h hi) hm
  · intro i s out h ho hi
    change s = .finished out at ho
    subst s
    exact h hi

/-- Partial correctness specializes to the specified starting point. -/
-- Sketch: Use the start invariant and the framework correctness statement.
theorem correct_from_start {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ ξ : ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    {s : State I} {out : ExitResult I}
    (path : (dynamics a gC ε δ).Reach (initialState a X0) s)
    (returned : (dynamics a gC ε δ).returns s out) : Solved ε δ out := by
  exact correct bounds facts path returned (initial_inv bounds facts)

/-- Every action consumes at least one unit of the schedule rank. -/
-- Sketch: Use the rank identities for a refinement and each scheduled
-- stage transition; the terminal action decreases a positive rank to zero.
theorem rank_step {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ : ℝ} {s t : State I} (hm : Move a gC ε δ s t) : rank a t < rank a s := by
  cases hm with
  | refine p r s t h =>
    exact Nat.lt_of_succ_le (le_of_eq (a.rank_refine p r))
  | halve k hk s =>
    exact Nat.lt_of_succ_le (le_of_eq (a.rank_change (.halve k hk)))
  | drop s =>
    exact Nat.lt_of_succ_le (le_of_eq (a.rank_change .drop))
  | double k hk s out h hfail =>
    exact Nat.lt_of_succ_le (le_of_eq (a.rank_change (.double k hk)))
  | finish k s out h hpass =>
    exact a.rank_pos (.objective k) 0

/-- The duration bound holds for all finite prefixes. -/
-- Sketch: Apply the framework rank theorem to rank_step.
theorem duration (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ) :
    (dynamics a gC ε δ).Duration (rank a) :=
  Dynamics.byRank _ _ (fun _ _ hm => rank_step hm)

/-- Maximum number of actions from the specified initial state,
including stage-end tests. This also bounds the number of L5 calls. -/
-- Sketch: Evaluate the duration bound at the initial state.
theorem duration_from_start {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {X0 : I.Coord → ℝ} {ε δ : ℝ} {s : State I} {n : ℕ}
    (path : (dynamics a gC ε δ).Steps (initialState a X0) s n) :
    n ≤ (a.halvings + a.doublings + 2) * (a.refinements + 1) := by
  have hb := duration a gC ε δ path
  change n ≤ a.rank (.penalty 0) a.refinements at hb
  rwa [a.rank_initial] at hb

end BlockFlow.Ipm.Driver
