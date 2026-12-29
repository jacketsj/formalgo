import BlockFlow.Word.Controller
import BlockFlow.Word.Trial
import BlockFlow.Word.Refine.Helpers
import BlockFlow.Ipm.Nonlinear.CallLive
import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare.Invoke

/-!
# WP4b: the refinement callback (interface)

One refinement of the block controller, on one binary cursor:

1. guard the trimmed words (`InRange`), else reject without drawing;
2. the quantized hierarchy call (`approximationDraw`, compiled by `Prepare.call`);
3. a numerical kernel on a reserved block of bits (the frozen compiled trial);
4. the rounded readout (`updatePlan`).

The kernel and the gathering of its input words are the parameter `RefineSupply`.
`compiledSupply` builds it from `Trial.trialRegion`: at a live cursor the call is
`Call.ofLive` at the word trimmed point, and a `Gather` supplies its `Mount`.
`compiledSupply_certified` and `compiledSupply_bounded` give the two supply contracts.

All scales (`S`, `B ^ 25`, `B ^ 10`, the hierarchy controls) are input words.
-/

set_option autoImplicit false

open private trial_output from BlockFlow.Word.Trial

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Impl.Sampling BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Nonlinear BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Spec
open BlockFlow.Algo BlockFlow.Rbcd
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Formalgo.Algorithms.BlockConvexFlow
open scoped ENNReal

variable {I : BlockInstance}

/-! ## Binary draws -/

/-- Read `w` bits in order. -/
def drawBits : (w : ℕ) → Method StoredTape.Ret (Fin w → Fin 2)
  | 0 => pure Fin.elim0
  | w + 1 => do
    let x ← Method.ask (R := StoredTape.Ret) ()
    let xs ← drawBits w
    pure (Fin.cons x xs)

theorem drawBits_within (w : ℕ) : (drawBits w).Within (fun _ => 1) w := by
  induction w with
  | zero => exact Method.within_pure _ _
  | succ w ih =>
    refine ((Method.within_ask _ _).bind fun _ =>
      ih.bind (m := 0) fun _ => Method.within_pure _ _).mono ?_
    omega

theorem drawBits_law (w : ℕ) :
    (drawBits w).interpret StoredTape.provide = PMF.uniformOfFintype (Fin w → Fin 2) := by
  induction w with
  | zero =>
    apply PMF.ext
    intro f
    change (PMF.pure Fin.elim0 : PMF (Fin 0 → Fin 2)) f = _
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _), PMF.uniformOfFintype_apply]
    simp
  | succ w ih =>
    change ((StoredTape.provide ()).bind fun x =>
      (drawBits w >>= fun xs => pure (Fin.cons (α := fun _ => Fin 2) x xs)).interpret
        StoredTape.provide) = _
    have e (x : Fin 2) : (drawBits w >>= fun xs => (pure (Fin.cons (α := fun _ => Fin 2) x xs) :
          Method StoredTape.Ret (Fin (w + 1) → Fin 2))).interpret StoredTape.provide =
        (PMF.uniformOfFintype (Fin w → Fin 2)).map (Fin.cons (α := fun _ => Fin 2) x) := by
      rw [Method.interpret_bind, ih]
      rfl
    simp only [e]
    apply PMF.ext
    intro f
    have hx (x : Fin 2) : ((PMF.uniformOfFintype (Fin w → Fin 2)).map
        (Fin.cons (α := fun _ => Fin 2) x)) f =
        if x = f 0 then (Fintype.card (Fin w → Fin 2) : ℝ≥0∞)⁻¹ else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      split
      next h =>
        rw [Finset.sum_eq_single (Fin.tail f)]
        · rw [if_pos (by rw [h, Fin.cons_self_tail]), PMF.uniformOfFintype_apply]
        · intro b _ hb
          rw [if_neg]
          intro he
          exact hb (by rw [he, Fin.tail_cons])
        · simp
      next h =>
        refine Finset.sum_eq_zero fun b _ => if_neg fun he => h ?_
        rw [he, Fin.cons_zero]
    rw [PMF.bind_apply, tsum_fintype]
    simp only [hx, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (PMF.uniformOfFintype (Fin 2)) (f 0) * _ = _
    rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      ← Nat.cast_mul]
    congr 2
    simp [pow_succ']

theorem drawBits_run (w : ℕ) (xs : List ℕ) (i : ℕ) :
    BinaryReplay.run xs (drawBits w) i = (fun t => BinaryReplay.read xs (i + t.val), i + w) := by
  induction w generalizing i with
  | zero =>
    exact Prod.ext (funext fun t => t.elim0) rfl
  | succ w ih =>
    change BinaryReplay.run xs
      (drawBits w >>= fun r => pure (Fin.cons (α := fun _ => Fin 2) (BinaryReplay.read xs i) r))
      (i + 1) = _
    rw [BinaryReplay.run_bind, ih]
    refine Prod.ext (funext fun t => ?_) (show i + 1 + w = i + (w + 1) by omega)
    refine Fin.cases ?_ (fun j => ?_) t
    · rfl
    · change BinaryReplay.read xs (i + 1 + j.val) = BinaryReplay.read xs (i + (j.val + 1))
      rw [Nat.add_assoc, Nat.add_comm 1]

/-- A draw followed by a pure continuation is the image of the uniform word. -/
private theorem draw_almost {B : Type} (w : ℕ) (g : (Fin w → Fin 2) → Method StoredTape.Ret B)
    (v : (Fin w → Fin 2) → B) (hg : ∀ bits, g bits = pure (v bits)) (Q : B → Prop)
    (δ : ℝ≥0∞)
    (h : Almost (PMF.uniformOfFintype (Fin w → Fin 2)) (fun bits => Q (v bits)) δ) :
    Almost ((drawBits w >>= g).interpret StoredTape.provide) Q δ := by
  have e : (fun bits => (g bits).interpret StoredTape.provide) = PMF.pure ∘ v := by
    funext bits
    rw [hg]
    rfl
  rw [Method.interpret_bind, drawBits_law, e]
  change Almost ((PMF.uniformOfFintype (Fin w → Fin 2)).bind (PMF.pure ∘ v)) Q δ
  rw [PMF.bind_pure_comp]
  exact Almost.map _ h

/-! ## The word readout -/

/-- Iterate words in the finite solver's numbering (`numC`: flows, slacks, loads). -/
def primalWords (I : BlockInstance) (y : Mutable) :
    Fin (I.m + (I.m + I.J)) → Parts :=
  fun a => Storage.read y.1.1 a.val

/-- Price words in the finite numbering (`numP`: cuts, loads), in canonical form. -/
def priceWords (I : BlockInstance) (L : ℕ) (y : Mutable) :
    Fin (L + I.J) → Parts :=
  fun a => FixedGrid.normalize (Storage.read y.1.2.1 a.val).1

/-! ## The supplied call -/

/-- The words gathered for one call, after its cuts are known. -/
structure RefineCall (I : BlockInstance) (L : ℕ) where
  /-- Denominator of the accepted iterate. -/
  grid : ℕ
  h : Fraction
  alpha : Fraction
  /-- Sparse cut layout read by the price pass. -/
  layout : IpmIn ℕ I.n I.m I.J L I.K
  /-- Bits reserved by the numerical kernel. -/
  width : ℕ
  /-- Bound on the numerators of the canonical price words of an accepted iterate. -/
  priceCap : ℕ
  run : (Fin width → Fin 2) → Option Mutable
  /-- Measured work of the kernel. -/
  cost : (Fin width → Fin 2) → ℕ

/-- Gather: cursor, trimmed point and cuts in; an optional kernel call out.
This is a hypothesis of WP4b. -/
abbrev RefineSupply (I : BlockInstance) :=
  BlockCursor I → PointData I.n I.m I.J → (cuts : List (Finset (Fin (I.n + I.m)))) →
    Option (RefineCall I cuts.length)

/-- The rounded next point, with its charged work. -/
noncomputable def readoutPlan {L : ℕ} (S : ℕ) (k : RefineCall I L)
    (p : PointData I.n I.m I.J) (y : Mutable) : Charged (PointData I.n I.m I.J) :=
  updatePlan p k.layout S k.grid k.alpha k.h (primalWords I y) (priceWords I L y)

variable (d : Problem I) (τ : ℝ) (a : ℕ)

/-- Uniform all-path work of the compiled hierarchy call, from `Prepare.call.price`. -/
noncomputable def graphBill : ℕ :=
  let h := Native.Hierarchy.Prepare.call.price a
  (I.m + 1) * (h.choose * (scaleBits d.R + 1) ^ h.choose_spec.choose)

/-- The compiled hierarchy call stays within `graphBill`. -/
theorem graph_cost_le (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    let ell := scaleBits d.R
    let N := Tape.Installed.installedHierarchyBudget d a
    let controls : Native.Hierarchy.Prepare.Controls :=
      ((cutSize d.R, gameExponent (a + 1), ell, inputDenom ell, 2 ^ width ell (a + 1)), N)
    let x : Native.Hierarchy.Prepare.Input :=
      (controls, Engine.Library.NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
        List.ofFn (numerators d X), xs, i)
    Native.Hierarchy.Prepare.call.region.plan.cost x ≤ graphBill d a :=
  (Native.Hierarchy.Prepare.call.price a).choose_spec.choose_spec d X hX xs i

/-- The concrete callback. -/
noncomputable def refineCall (sup : RefineSupply I) (S : ℕ) : BlockRefine I StoredTape.Ret :=
  fun c p => by
    classical
    exact
      if hX : InRange I d.R (p.primal S) then do
        let cuts ← approximationDraw d a (p.primal S)
        match sup c p cuts with
        | none => pure ⟨none, ⟨2, 0, graphBill d a⟩⟩
        | some k => do
          let bits ← drawBits k.width
          match k.run bits with
          | none => pure ⟨none, ⟨3, 0, graphBill d a + k.cost bits⟩⟩
          | some y =>
            let z := readoutPlan S k p y
            pure ⟨some z.value, ⟨3, 0, graphBill d a + k.cost bits + z.cost⟩⟩
      else pure ⟨none, ⟨1, 0, 0⟩⟩

/-! ## The contract on the supply -/

/-- The parameters of a call at Newton budget `Γ`. -/
noncomputable def refineParams (Γ : ℝ) (L : ℕ) : RefineParameters :=
  Parameters.roundedRefineParameters I.m Γ d.L d.ε (cutQuality d.R a) (refineDimension I L)

/-- The words of the layout and step sizes represent the call at the trimmed point. -/
structure CallReads (C S : ℕ) (Γ : ℝ) (cuts : List (Finset (Fin (I.n + I.m))))
    (k : RefineCall I cuts.length) : Prop where
  tail : k.layout.tail = I.G.tail
  head : k.layout.head = I.G.head
  inc : ∀ v e, e ∈ k.layout.inc v ↔ k.layout.tail e = v ∨ k.layout.head e = v
  cuts_eq : ∀ j : Fin cuts.length, (k.layout.cuts j).toFinset = cuts.get j
  grid_pos : 0 < k.grid
  h_eq : k.h.model = (refineParams d a Γ cuts.length).h
  alpha_eq : k.alpha.model = (refineParams d a Γ cuts.length).alpha
  /-- The price reserve covers one price pass. -/
  reserve : (2 * cutOverlap d.R + 1) * ((k.alpha * k.h).num * S * S * k.priceCap) ≤ C

/-- What an accepted kernel output certifies: the residual test of the saddle system
at the word trimmed state `t`, and the price word bound. -/
structure CallAccepts (cuts : List (Finset (Fin (I.n + I.m))))
    (k : RefineCall I cuts.length) (t : IpmState I) (y : Mutable) : Prop where
  passes : ∀ (hyp : Hyp I t.X cuts (costGrad I.totalCost) (refineParams d a t.Γ cuts.length).h
      (refineParams d a t.Γ cuts.length).alpha (refineParams d a t.Γ cuts.length).mu)
      (hτ : 0 ≤ t.st.tau),
    BlockFlow.Algo.Passes (systemWith t.X t.y t.st (costGrad I.totalCost) cuts
        (Ipm.Saddle.coordNum I) (Ipm.Saddle.cutNum I cuts.length) (Ipm.Saddle.blockNum I) hyp hτ)
      (refineParams d a t.Γ cuts.length).eta
      (observe (systemWith t.X t.y t.st (costGrad I.totalCost) cuts
        (Ipm.Saddle.coordNum I) (Ipm.Saddle.cutNum I cuts.length) (Ipm.Saddle.blockNum I) hyp hτ)
        k.grid y)
  prices : ∀ j, magnitude (priceWords I cuts.length y j) ≤ k.priceCap

/-- On every live trimmed call and every good cut reply that the hierarchy can
actually return, the supply gives a represented kernel call which accepts except
with probability `risk`. -/
def RefineCertified (C S : ℕ) (sup : RefineSupply I) (risk : ℝ≥0∞) : Prop :=
  ∀ c p r, c.left = r + 1 → Live d τ C S c → TrimReady d τ C S c p →
    ∀ cuts ∈ ((approximationDraw d a (p.primal S)).interpret BinaryReplay.fair).support,
      Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (p.primal S)) cuts
        (cutQuality d.R a) (cutOverlap d.R) →
      ∃ k, sup c p cuts = some k ∧
        CallReads d a C S (5 * (scheduleAt d τ).gamma c.left) cuts k ∧
        Almost (PMF.uniformOfFintype (Fin k.width → Fin 2))
          (fun bits => ∃ y, k.run bits = some y ∧
            CallAccepts d a cuts k
              (p.model S ((scheduleAt d τ).stage c.phase) (5 * (scheduleAt d τ).gamma c.left))
              y) risk

/-- All-input bounds: kernel width and kernel-plus-readout work, on every supplied call. -/
def SupplyBounded (S : ℕ) (sup : RefineSupply I) (T W : ℕ) : Prop :=
  ∀ c p r, c.left = r + 1 → Shape d τ c → InRange I d.R (p.primal S) →
    ∀ cuts ∈ ((approximationDraw d a (p.primal S)).interpret BinaryReplay.fair).support,
    ∀ k, sup c p cuts = some k →
      k.width ≤ W ∧ ∀ bits y, k.cost bits + (readoutPlan S k p y).cost ≤ T

/-! ## The word guard and graph words (rule 6) -/

/-- A trimmed point at a live cursor passes the guard. -/
theorem trimReady_inRange {C S : ℕ} (hτ : StartTau I d.f0 d.L d.R τ)
    {c : BlockCursor I} {r : ℕ} (hr : c.left = r + 1) (hc : Live d τ C S c)
    {p : PointData I.n I.m I.J} (hp : TrimReady d τ C S c p) :
    InRange I d.R (p.primal S) :=
  scheduled_point_bounds_at d.feasible d.curvature d.edges d.data hτ c.phase
    hc.active.valid hp.trimmed.pos fun Xs hXs =>
      (hp.trimmed.progress Xs hXs).trans hp.trimmed.gamma_le

/-- The guard is an integer test with `B25 = B ^ 25` and `B10 = B ^ 10`. -/
theorem inRange_words {S B25 B10 : ℕ} (hS : 0 < S)
    (h25 : (B25 : ℝ) = dyadicScale d.R ^ 25) (h10 : (B10 : ℝ) = dyadicScale d.R ^ 10)
    (p : PointData I.n I.m I.J) :
    InRange I d.R (p.primal S) ↔ ∀ i, S ≤ B25 * p.primalNum i ∧ p.primalNum i ≤ B10 * S := by
  have hr : (0 : ℝ) < dyadicScale d.R := by unfold dyadicScale; positivity
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h0 : (0 : ℝ) < B25 := by rw [h25]; positivity
  refine forall_congr' fun i => and_congr ?_ ?_
  · change 1 / dyadicScale d.R ^ 25 ≤ (p.primalNum i : ℝ) / S ↔ _
    rw [← h25, div_le_div_iff₀ h0 hs, one_mul, mul_comm (p.primalNum i : ℝ)]
    exact_mod_cast Iff.rfl
  · change (p.primalNum i : ℝ) / S ≤ dyadicScale d.R ^ 10 ↔ _
    rw [← h10, div_le_iff₀ hs]
    exact_mod_cast Iff.rfl

/-- The graph numerators are one integer division per split edge. -/
theorem numerators_words {S B25 : ℕ} (h25 : (B25 : ℝ) = dyadicScale d.R ^ 25)
    (p : PointData I.n I.m I.J) (e : Fin I.m) :
    numerators d (p.primal S) (Fin.castAdd I.m e) = B25 * p.flow[e.val] / S ∧
      numerators d (p.primal S) (Fin.natAdd I.m e) = B25 * p.slack[e.val] / S := by
  have h (x : ℕ) : ⌊dyadicScale d.R ^ 25 * ((x : ℝ) / S)⌋₊ = B25 * x / S := by
    rw [← h25, ← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]
  constructor
  · unfold numerators splitWeights
    rw [Fin.addCases_left]
    exact h _
  · unfold numerators splitWeights
    rw [Fin.addCases_right]
    exact h _

/-! ## The callback contracts -/

private theorem overlap_le_scale : (cutOverlap d.R : ℝ) ≤ dyadicScale d.R ^ 8 := by
  have h := cutOverlap_le d.data.two_le
  have hs := scaleBits_pos d.data.two_le
  have hp : ∀ n, 1 ≤ n → 112 * n ≤ 256 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  have := h.trans (hp _ hs)
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, mul_comm 8, pow_mul] at this
  unfold dyadicScale
  exact_mod_cast this

/-- An accepted kernel output is read back to the next live cursor. -/
private theorem readout_live {C S : ℕ} (hτ : StartTau I d.f0 d.L d.R τ)
    (hS : dyadicScale d.R ^ 260 ≤ (S : ℝ)) {c : BlockCursor I}
    {p : PointData I.n I.m I.J} {r : ℕ} (hr : c.left = r + 1) (hc : Live d τ C S c)
    (hp : TrimReady d τ C S c p) (cuts : List (Finset (Fin (I.n + I.m))))
    (good : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (p.primal S)) cuts
      (cutQuality d.R a) (cutOverlap d.R))
    (k : RefineCall I cuts.length)
    (hk : CallReads d a C S (5 * (scheduleAt d τ).gamma c.left) cuts k) (y : Mutable)
    (hy : CallAccepts d a cuts k
      (p.model S ((scheduleAt d τ).stage c.phase) (5 * (scheduleAt d τ).gamma c.left)) y) :
    Live d τ C S (c.advance r (readoutPlan S k p y).value) := by
  have hB : (0 : ℝ) < dyadicScale d.R := by unfold dyadicScale; positivity
  have hS0 : 0 < S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (pow_pos hB 260) hS
    exact_mod_cast this
  let call := Call.ofLive hτ hc hp (show 0 ≤ cutQuality d.R a by unfold cutQuality; positivity)
    ⟨cuts, good⟩
  have hτ0 : 0 ≤ call.t.st.tau := call.active.ipm.1.tau_pos.le
  have hpass := hy.passes call.hyp hτ0
  change BlockFlow.Algo.Passes call.saddle call.params.eta (observe call.saddle k.grid y) at hpass
  have hmargin := refine_accepted_margin34_with d.curvature d.connected d.edges d.eps_pos d.eps_le
    call.trimmedInv call.centerCost call.cuts call.quality call.reply.property.cover
    call.reply.property.quality call.params call.valid call.hyp
    (observe call.saddle k.grid y).1 (observe call.saddle k.grid y).2 hpass
  set z := observe call.saddle k.grid y with hz
  set t := refineResultNum call.t call.cuts call.params z.1 z.2 with ht
  set moved0 := (priceMovePlan p k.layout S k.grid (k.alpha * k.h)
    (priceWords I cuts.length y)).value
    with hmoved
  have hq : (readoutPlan S k p y).value =
      (moved0.primalMovePlan k.grid k.h (primalWords I y)).value := rfl
  have hprimal : moved0.primal S = p.primal S := by
    funext i
    unfold PointData.primal
    rw [hmoved, priceMovePlan_primal]
  have hx : ∀ i, (readoutPlan S k p y).value.primal S i ≤ t.X i ∧
      t.X i - (readoutPlan S k p y).value.primal S i < 1 / (S : ℝ) := by
    intro i
    have h := PointData.primalMovePlan_bounds moved0 S k.grid hS0 hk.grid_pos k.h
      (primalWords I y) i
    have e : BlockFlow.Ipm.Saddle.moved I (moved0.primal S) k.h.model
        (fun i => FixedGrid.value k.grid (primalWords I y (numC I i))) = t.X := by
      rw [hprimal, hk.h_eq]
      have ev : (fun i => FixedGrid.value k.grid (primalWords I y (numC I i))) =
          fun i => z.1 (Ipm.Saddle.coordNum I i) := by
        funext i
        rfl
      rw [ev]
      rfl
    dsimp only at h
    rw [e] at h
    rw [hq]
    exact h
  have hprices : ∀ i, |t.y i - (readoutPlan S k p y).value.prices S i| ≤
      (2 * (cutOverlap d.R : ℝ) + 1) / S := by
    intro i
    have h := priceMovePlan_error p cuts k.layout hk.inc hk.tail hk.head hk.cuts_eq
      (D := cutOverlap d.R) good.overlap S k.grid hS0 hk.grid_pos k.alpha k.h
      (priceWords I cuts.length y) i
    have ev : (fun j => FixedGrid.value k.grid (priceWords I cuts.length y (numP I cuts.length j)))
        = fun j => z.2 (Ipm.Saddle.cutNum I cuts.length j) := by
      funext j
      unfold priceWords FixedGrid.value
      rw [raw_normalize]
      rfl
    rw [ev, hk.alpha_eq, hk.h_eq] at h
    have e : (readoutPlan S k p y).value.prices S i = (priceMovePlan p k.layout S k.grid
        (k.alpha * k.h) (priceWords I cuts.length y)).value.prices S i := by
      rw [hq]
      unfold PointData.prices
      rw [PointData.primalMovePlan_prices, hmoved]
    rw [e]
    exact h
  have hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε c.phase (r + 1)
      (cursorModel d τ S c) := by
    rw [← hr]
    exact hc.active
  have hΓ : t.Γ = (cursorModel d τ S c).Γ / 2 := by
    change 5 * (scheduleAt d τ).gamma c.left / 10 = (scheduleAt d τ).gamma c.left / 2
    ring
  have hnext := rounded_refine_inv d hτ hs (show t.st = (cursorModel d τ S c).st from rfl) hΓ
    hmargin.1 hmargin.2 hS (overlap_le_scale d) (readoutPlan S k p y).value hx hprices
  have hg : t.Γ = (scheduleAt d τ).gamma r := hnext.gamma_eq
  refine ⟨?_, hc.stage, ?_⟩
  · change ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε c.phase r
      ((readoutPlan S k p y).value.model S ((scheduleAt d τ).stage c.phase)
        ((scheduleAt d τ).gamma r))
    rw [← hg]
    exact hnext
  · change (readoutPlan S k p y).value.PriceBound
      (priceAllowance (scheduleAt d τ) C c.phase r)
    have hbound := priceMovePlan_magnitude p cuts k.layout hk.cuts_eq (D := cutOverlap d.R)
      good.overlap hp.price S k.grid (k.alpha * k.h) (priceWords I cuts.length y) hy.prices
    have hle : r + 1 ≤ (scheduleAt d τ).refinements := by
      rw [← hr]
      exact hc.active.refinements_le
    intro i
    rw [hq, PointData.primalMovePlan_prices]
    refine (hbound i).trans ?_
    rw [hr]
    exact (Nat.add_le_add_left hk.reserve _).trans (priceAllowance_refine _ C c.phase r hle)

/-- `BlockRefine.Correct`: the risk is the hierarchy risk plus the kernel risk. -/
theorem refineCall_correct {C S : ℕ} {sup : RefineSupply I} {risk : ℝ≥0∞}
    (hτ : StartTau I d.f0 d.L d.R τ) (hS : dyadicScale d.R ^ 260 ≤ (S : ℝ))
    (hsup : RefineCertified d τ a C S sup risk) :
    (refineCall d a sup S).Correct d τ C S StoredTape.provide (cutRisk d.R a + risk) := by
  intro c p r hr hc hp
  classical
  have hX := trimReady_inRange d τ hτ hr hc hp
  unfold refineCall
  rw [dif_pos hX, Method.interpret_bind]
  refine Almost.bind (approximationDraw_reliable d a _ hX) ?_
  intro cuts hs good
  obtain ⟨k, hk, hreads, hal⟩ := hsup c p r hr hc hp cuts hs good
  rw [hk]
  refine draw_almost k.width _ (fun bits =>
    match k.run bits with
    | none => ⟨none, ⟨3, 0, graphBill d a + k.cost bits⟩⟩
    | some y => ⟨some (readoutPlan S k p y).value,
        ⟨3, 0, graphBill d a + k.cost bits + (readoutPlan S k p y).cost⟩⟩)
    (fun bits => by cases k.run bits <;> rfl) _ _ (hal.monoOn ?_)
  rintro bits _ ⟨y, hy, hacc⟩
  refine ⟨(readoutPlan S k p y).value, by simp only [hy], ?_⟩
  exact readout_live d τ a hτ hS hr hc hp cuts good k hreads y hacc

/-- `BlockRefine.Bounded`, on arbitrary point words. -/
theorem refineCall_bounded {S T W : ℕ} {sup : RefineSupply I}
    (hsup : SupplyBounded d τ a S sup T W) :
    (refineCall d a sup S).Bounded d τ ⟨3, 0, graphBill d a + T⟩
      (Tape.Installed.installedHierarchyBudget d a + W) := by
  classical
  have top : ∀ {A : Type} (m : Method StoredTape.Ret A) (P : A → Prop), (∀ x, P x) →
      m.Ensures P := by
    intro A m P h
    induction m with
    | done x => exact h x
    | call q f ih => exact fun x => ih x
  refine ⟨fun c p r hr hs => ?_, fun c p r hr hs => ?_⟩
  · unfold refineCall
    by_cases hX : InRange I d.R (p.primal S)
    · rw [dif_pos hX, Method.ensures_bind]
      refine (ensures_support _).weaken fun cuts hcuts => ?_
      cases hk : sup c p cuts with
      | none => exact ⟨show 2 ≤ 3 by omega, le_rfl, Nat.le_add_right _ _⟩
      | some k =>
        have h := (hsup c p r hr hs hX cuts hcuts k hk).2
        dsimp only
        rw [Method.ensures_bind]
        refine top _ _ fun bits => ?_
        cases k.run bits with
        | none =>
          have := h bits default
          exact ⟨le_rfl, le_rfl, show graphBill d a + k.cost bits ≤ graphBill d a + T by omega⟩
        | some y =>
          have := h bits y
          exact ⟨le_rfl, le_rfl, show graphBill d a + k.cost bits + (readoutPlan S k p y).cost ≤
            graphBill d a + T by omega⟩
    · rw [dif_neg hX]
      exact ⟨show 1 ≤ 3 by omega, le_rfl, Nat.zero_le _⟩
  · unfold refineCall
    by_cases hX : InRange I d.R (p.primal S)
    · rw [dif_pos hX]
      refine (Method.accounts_bind _ _ _ _).mpr ((accounts_and _
        (approximationDraw_within d a _ hX) (ensures_support _)).weaken ?_)
      rintro cuts u ⟨hu, hcuts⟩
      have key : (match sup c p cuts with
          | none => pure ⟨none, ⟨2, 0, graphBill d a⟩⟩
          | some k => do
            let bits ← drawBits k.width
            match k.run bits with
            | none => pure ⟨none, ⟨3, 0, graphBill d a + k.cost bits⟩⟩
            | some y =>
              let z := readoutPlan S k p y
              pure ⟨some z.value, ⟨3, 0, graphBill d a + k.cost bits + z.cost⟩⟩ :
          Method StoredTape.Ret (FiniteMeter (Option (PointData I.n I.m I.J)))).Within
            (fun _ => 1) W := by
        cases hk : sup c p cuts with
        | none => exact Method.within_pure _ _
        | some k =>
          have hw := (hsup c p r hr hs hX cuts hcuts k hk).1
          refine (((drawBits_within k.width).mono hw).bind (m := 0) fun bits => ?_)
          cases k.run bits <;> exact Method.within_pure _ _
      exact Method.Accounts.weaken key fun _ v hv => Nat.add_le_add hu hv
    · rw [dif_neg hX]
      exact Method.within_pure _ _

/-! ## One cursor -/

/-- The part of the callback after the hierarchy, replayed from absolute offset `i`:
the kernel reads exactly its reservation. -/
noncomputable def kernelReplay (S : ℕ) {L : ℕ} (k : RefineCall I L)
    (p : PointData I.n I.m I.J) (xs : List ℕ) (i : ℕ) :
    FiniteMeter (Option (PointData I.n I.m I.J)) :=
  let bits : Fin k.width → Fin 2 := fun t => BinaryReplay.read xs (i + t.val)
  match k.run bits with
  | none => ⟨none, ⟨3, 0, graphBill d a + k.cost bits⟩⟩
  | some y =>
    let z := readoutPlan S k p y
    ⟨some z.value, ⟨3, 0, graphBill d a + k.cost bits + z.cost⟩⟩

/-- The compiled hierarchy call returns the count `j`, and the kernel starts at `i + j`. -/
theorem refineCall_replay (sup : RefineSupply I) (S : ℕ) (c : BlockCursor I)
    (p : PointData I.n I.m I.J) (hX : InRange I d.R (p.primal S)) (xs : List ℕ) (i : ℕ) :
    let ell := scaleBits d.R
    let N := Tape.Installed.installedHierarchyBudget d a
    let controls : Native.Hierarchy.Prepare.Controls :=
      ((cutSize d.R, gameExponent (a + 1), ell, inputDenom ell, 2 ^ width ell (a + 1)), N)
    let x : Native.Hierarchy.Prepare.Input :=
      (controls, Engine.Library.NaturalIncidence.Endpoint.finiteInput
        I.G.tail I.G.head, List.ofFn (numerators d (p.primal S)), xs, i)
    ∃ (f : Sampling.Family (I.n + I.m)) (j : ℕ), j ≤ N ∧
      Native.Hierarchy.Prepare.invoke x = ((1, DriverWords.familyWords f, j), x) ∧
      BinaryReplay.run xs (refineCall d a sup S c p) i =
        (match sup c p (Tape.Installed.familyCuts (some f)) with
        | none => (⟨none, ⟨2, 0, graphBill d a⟩⟩, i + j)
        | some k => (kernelReplay d a S k p xs (i + j), i + j + k.width)) := by
  intro ell N controls x
  obtain ⟨f, j, hj, he, hrun⟩ :=
    Native.Hierarchy.Prepare.invoke_correct d a (p.primal S) hX xs i
  refine ⟨f, j, hj, he, ?_⟩
  classical
  unfold refineCall
  rw [dif_pos hX, BinaryReplay.run_bind]
  rw [show BinaryReplay.run xs (approximationDraw d a (p.primal S)) i =
    (Tape.Installed.familyCuts (some f), i + j) from hrun]
  dsimp only
  cases sup c p (Tape.Installed.familyCuts (some f)) with
  | none => rfl
  | some k =>
    dsimp only
    rw [BinaryReplay.run_bind, drawBits_run]
    unfold kernelReplay
    dsimp only
    cases k.run fun t => BinaryReplay.read xs (i + j + t.val) <;> rfl

/-! ## The compiled kernel -/

section Compiled
open MachineKit.Control MachineKit.Portable Formalgo Formalgo.Lib.IR
open BlockFlow.Word.Trial BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords

set_option synthInstance.maxSize 16384

variable {Ctx : Type} [MachineKit.Control.Layout Ctx] [Formalgo.Code Ctx ℕ]
  [Loader Ctx] [MachineKit.Control.Layout.MetricBound Ctx]
  {f : TickWords.Context.Provider Ctx} {F : Ctx × Mutable → List Parts}
  (copyCtx : VerifiedRegion (fun x : Ctx => (x, x)))
  (answer : VerifiedRegion (fun x : Ctx × Selected => (x, f x)))
  (evaluate : VerifiedRegion (fun x : Ctx × Mutable => (x, F x)))

/-- The frozen compiled trial as a kernel call, with `attempts` retries of
`head.width` bits each. The head is the gathered data. -/
noncomputable def compiledCall {L : ℕ} (head : Head Ctx) (attempts grid priceCap : ℕ)
    (h alpha : Fraction) (layout : IpmIn ℕ I.n I.m I.J L I.K) : RefineCall I L where
  grid := grid
  h := h
  alpha := alpha
  layout := layout
  width := attempts * head.width
  priceCap := priceCap
  run bits := Engine.FlagRetry.observeFlag
    (Engine.FlagRetry.reservedOutput (attempt f F)
      ((head, attempts, head.width), (0, Engine.BitWords.encode bits))).1
  cost bits := (trialRegion copyCtx answer evaluate).plan.cost
    ((head, attempts, head.width), (0, Engine.BitWords.encode bits))

/-- What the frozen `trial_law` and `trial_sound`, with the price word bound, give
for a mounted `Call`: the accepted words pass the test of `c.saddle`. -/
theorem compiledCall_of_call {quality : ℝ} {overlap k : ℕ}
    {c : Call d quality overlap} {hk : Refine.BlockWidth I k} (ctx : Ctx) {n : ℕ}
    {enough : 2 ^ CallSetup.bits c hk ≤ n}
    {response : Refine.Response c.saddle}
    {approximate : Refine.CallApprox c k (Cache.Live.storedResponse c n response)}
    {words : Cap.Stored.SampleWords
      (Cap.Stored.ofCall c k hk (Cache.Live.storedResponse c n response) approximate) n}
    {slot : LocalBlock.Slots c.saddle} {g : LocalBlock.Oracle}
    (hr : (CallSetup.mountApprox c hk n enough response approximate words slot g
      (fun z => F (ctx, z))).Ready)
    (hreads : Reads f (headOf ctx (CallSetup.mountApprox c hk n enough response approximate
      words slot g (fun z => F (ctx, z))) slot) g)
    (hb : AnswersBounded (CallSetup.mountApprox c hk n enough response approximate words
      slot g (fun z => F (ctx, z))) g)
    (r L : ℕ) (h alpha : Fraction) (layout : IpmIn ℕ I.n I.m I.J L I.K) :
    let head := headOf ctx (CallSetup.mountApprox c hk n enough response approximate words
      slot g (fun z => F (ctx, z))) slot
    let K : RefineCall I L := compiledCall copyCtx answer evaluate head (2 * r) n
      ⌊(n : ℝ) * Budget.cutoff (Refine.initialBound c)⌋₊ h alpha layout
    Almost (PMF.uniformOfFintype (Fin K.width → Fin 2))
      (fun bits => ∃ y, K.run bits = some y ∧
        BlockFlow.Algo.Passes c.saddle c.params.eta (observe c.saddle n y) ∧
        ∀ j : Fin c.saddle.p,
          magnitude (FixedGrid.normalize (Storage.read y.1.2.1 j.val).1) ≤ K.priceCap)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ r)) := by
  intro head K
  have hlaw := trial_law (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) r [] []
  unfold Almost at hlaw ⊢
  rw [PMF.toOuterMeasure_map_apply] at hlaw
  refine le_trans (MeasureTheory.measure_mono ?_) hlaw
  intro bits hbits hne
  refine hbits ?_
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  have hrun : K.run bits = some y := by
    simp only [List.length_nil, List.nil_append, List.append_nil] at hy
    exact hy
  have hexec := (trial_output (ctx := ctx) (hr := hr) (hreads := hreads) (hb := hb) r [] []
    bits).symm.trans hy
  have h := mounted_accepts _ hr _ hexec
  exact ⟨y, hrun, h.1, h.2⟩

/-! ### The compiled supply -/

/-- The words gathered for one `Call`: the mount of `CallSetup.mountApprox` with its
slot order and local oracle (WP3), and the readout words. -/
structure Mount (Ctx : Type) {quality : ℝ} {overlap k : ℕ} (call : Call d quality overlap)
    (hk : Refine.BlockWidth I k) where
  ctx : Ctx
  n : ℕ
  enough : 2 ^ CallSetup.bits call hk ≤ n
  response : Refine.Response call.saddle
  approximate : Refine.CallApprox call k (Cache.Live.storedResponse call n response)
  words : Cap.Stored.SampleWords
    (Cap.Stored.ofCall call k hk (Cache.Live.storedResponse call n response) approximate) n
  slot : LocalBlock.Slots call.saddle
  oracle : LocalBlock.Oracle
  h : Fraction
  alpha : Fraction
  layout : IpmIn ℕ I.n I.m I.J call.cuts.length I.K

namespace Mount

variable {d} {Ctx : Type} {quality : ℝ} {overlap k : ℕ} {call : Call d quality overlap}
  {hk : Refine.BlockWidth I k} (m : Mount d Ctx call hk)

/-- The mounted program, with the residual estimates read from `F`. -/
noncomputable def mounted (F : Ctx × Mutable → List Parts) : CallSetup.ApproxLocal call hk :=
  CallSetup.mountApprox call hk m.n m.enough m.response m.approximate m.words m.slot m.oracle
    (fun z => F (m.ctx, z))

/-- The premises of `mountApprox_ready` and `AnswersBounded`. -/
structure Valid (F : Ctx × Mutable → List Parts) : Prop where
  correction : 2 ^ Correction.bits (m.mounted F).trial ≤ m.n
  accurate : LocalBlock.Accurate (m.mounted F).precision m.n (m.mounted F).layout
    m.slot m.oracle
  outward : FinalCheck.PrimalOutward (m.mounted F).precision m.n (m.mounted F).layout
    (FinalCheck.fromF (PrimalTable.canonical call.saddle m.n) m.n
      (truncateReal m.n call.saddle.mu) (fun z => F (m.ctx, z)))
  complete : FinalCheck.PrimalComplete (m.mounted F).precision m.n (m.mounted F).layout
    (FinalCheck.fromF (PrimalTable.canonical call.saddle m.n) m.n
      (truncateReal m.n call.saddle.mu) (fun z => F (m.ctx, z)))
  bounded : AnswersBounded (m.mounted F) m.oracle

theorem Valid.ready {F : Ctx × Mutable → List Parts} (h : m.Valid F) : (m.mounted F).Ready :=
  CallSetup.mountApprox_ready call hk h.correction h.accurate h.outward h.complete

end Mount

/-- Gather (a hypothesis of WP4b, supplied at composition): every call has a mount. -/
abbrev Gather (Ctx : Type) (k : ℕ) (hk : Refine.BlockWidth I k) :=
  ∀ call : Call d (cutQuality d.R a) (cutOverlap d.R), Mount d Ctx call hk

variable {k : ℕ} {hk : Refine.BlockWidth I k} (gather : Gather d a Ctx k hk)
  {τ : ℝ} (hτ : StartTau I d.f0 d.L d.R τ) (C S reps : ℕ)

/-- The call at a live cursor, its ready trimmed point and a good cut reply. -/
noncomputable def liveCall {c : BlockCursor I} {p : PointData I.n I.m I.J}
    (live : Live d τ C S c) (ready : TrimReady d τ C S c p)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (good : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (p.primal S)) cuts
      (cutQuality d.R a) (cutOverlap d.R)) :
    Call d (cutQuality d.R a) (cutOverlap d.R) :=
  Call.ofLive hτ live ready (by unfold cutQuality; positivity) ⟨cuts, good⟩

/-- The kernel of one mount: `2 * reps` retries of the compiled trial. -/
noncomputable def Mount.kernel {quality : ℝ} {overlap : ℕ} {call : Call d quality overlap}
    (m : Mount d Ctx call hk) (reps : ℕ) : RefineCall I call.cuts.length :=
  compiledCall copyCtx answer evaluate (headOf m.ctx (m.mounted F) m.slot) (2 * reps) m.n
    ⌊(m.n : ℝ) * Budget.cutoff (Refine.initialBound call)⌋₊ m.h m.alpha m.layout

/-- The compiled supply. It reserves bits only at live, ready and good inputs. -/
noncomputable def compiledSupply : RefineSupply I := fun c p cuts => by
  classical
  exact
    if h : Live d τ C S c ∧ TrimReady d τ C S c p ∧
        Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (p.primal S)) cuts
          (cutQuality d.R a) (cutOverlap d.R) then
      some (Mount.kernel d copyCtx answer evaluate
        (gather (liveCall d a hτ C S h.1 h.2.1 cuts h.2.2)) reps)
    else none

/-- The compiled supply meets `RefineCertified`, with the trial risk `4⁻ʳ`. The mount
premises are asked only for cuts the hierarchy can return. -/
theorem compiledSupply_certified
    (hm : ∀ c p r, c.left = r + 1 → ∀ (live : Live d τ C S c) (ready : TrimReady d τ C S c p),
      ∀ cuts ∈ ((approximationDraw d a (p.primal S)).interpret BinaryReplay.fair).support,
      ∀ good,
        let m := gather (liveCall d a hτ C S live ready cuts good)
        m.Valid F ∧ Reads f (headOf m.ctx (m.mounted F) m.slot) m.oracle ∧
          CallReads d a C S (5 * (scheduleAt d τ).gamma c.left) cuts
            (Mount.kernel d copyCtx answer evaluate m reps)) :
    RefineCertified d τ a C S
      (compiledSupply d a copyCtx answer evaluate gather hτ C S reps)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ reps)) := by
  intro c p r hr live ready cuts hs good
  obtain ⟨hv, hreads, hc⟩ := hm c p r hr live ready cuts hs good
  refine ⟨_, ?_, hc, ?_⟩
  · unfold compiledSupply
    exact dif_pos ⟨live, ready, good⟩
  · have h := compiledCall_of_call d copyCtx answer evaluate
      (gather (liveCall d a hτ C S live ready cuts good)).ctx
      (Mount.Valid.ready _ hv) hreads hv.bounded reps
      (liveCall d a hτ C S live ready cuts good).cuts.length
      (gather (liveCall d a hτ C S live ready cuts good)).h
      (gather (liveCall d a hτ C S live ready cuts good)).alpha
      (gather (liveCall d a hτ C S live ready cuts good)).layout
    refine h.monoOn ?_
    rintro bits _ ⟨y, hy, hp, hprice⟩
    refine ⟨y, hy, fun _ _ => hp, fun j => ?_⟩
    exact hprice (finCongr (Ipm.Saddle.card_cut I cuts.length) j)

/-- The compiled supply meets `SupplyBounded`, from width and work bounds on the mounts
of supported calls. -/
theorem compiledSupply_bounded {T W : ℕ}
    (hb : ∀ c p r, c.left = r + 1 → ∀ (live : Live d τ C S c) (ready : TrimReady d τ C S c p),
      ∀ cuts ∈ ((approximationDraw d a (p.primal S)).interpret BinaryReplay.fair).support,
      ∀ good,
        let K := Mount.kernel d copyCtx answer evaluate
          (gather (liveCall d a hτ C S live ready cuts good)) reps
        K.width ≤ W ∧ ∀ bits, K.cost bits +
          150 * (I.n + I.m + I.J + cuts.length + Point.volume K.layout + 1) ≤ T) :
    SupplyBounded d τ a S (compiledSupply d a copyCtx answer evaluate gather hτ C S reps)
      T W := by
  intro c p r hr _ _ cuts hs K hK
  unfold compiledSupply at hK
  split at hK
  next h =>
    obtain rfl := Option.some.inj hK
    obtain ⟨hw, hc⟩ := hb c p r hr h.1 h.2.1 cuts hs h.2.2
    refine ⟨hw, fun bits y => le_trans (Nat.add_le_add_left ?_ _) (hc bits)⟩
    exact updatePlan_cost _ _ _ _ _ _ _ _
  next => cases hK

end Compiled

/-- The layout words of a graph and a cut list; the price pass reads only these rows. -/
private noncomputable def idealLayout (I : BlockInstance) (hm : 0 < I.m)
    (cuts : List (Finset (Fin (I.n + I.m)))) : IpmIn ℕ I.n I.m I.J cuts.length I.K where
  tail := I.G.tail
  head := I.G.head
  group := I.group
  groupSize _ := 0
  blockOf := I.block
  blockInv _ := I.group ⟨0, hm⟩
  inc v := (Finset.univ.filter fun e => I.G.tail e = v ∨ I.G.head e = v).toList
  members _ := []
  cuts j := (cuts.get j).toList
  coeff _ := 0
  flow _ := 0
  slack _ := 0
  load _ := 0
  yBal _ := 0
  yCap _ := 0
  yLoad _ := 0
  cFlow _ := 0
  cSlack _ := 0
  cLoad _ := 0
  tau := 0
  w _ := 0
  alpha := 0
  h := 0
  mu := 0
  sDemand _ := 0
  cap _ := 0

/-! ## Satisfiability

A free ideal kernel (no bits, noncomputable) meets both supply contracts, so
`RefineCertified` and `SupplyBounded` are not contradictory. It needs a rational
curvature constant, because `alpha` is stored as an exact fraction. -/

/-- The mathematical premises of a mount are satisfiable for every call: exact stored
responses, their answer words and the exact residual estimates. The compiled answer and
evaluator regions, and `Reads`, are the obligation of WP3 and WP-E. -/
theorem exists_mount {quality : ℝ} {overlap k : ℕ} (call : Call d quality overlap)
    (hk : Refine.BlockWidth I k) (hL : ∃ q : ℚ, d.L = q)
    (hq : ∃ q : ℚ, quality = q) :
    ∃ (F : Unit × Mutable → List Parts) (m : Mount d Unit call hk), m.Valid F ∧
      m.h.model = call.params.h ∧ m.alpha.model = call.params.alpha ∧
      m.layout.tail = I.G.tail ∧ m.layout.head = I.G.head ∧
      (∀ v e, e ∈ m.layout.inc v ↔ m.layout.tail e = v ∨ m.layout.head e = v) ∧
      ∀ j : Fin call.cuts.length, (m.layout.cuts j).toFinset = call.cuts.get j := by
  classical
  have hm : 0 < I.m := by exact_mod_cast lt_of_lt_of_le zero_lt_one d.edges
  let n := 2 * CallSetup.denominator call hk
  have hden : 2 ^ Cache.Live.storedBits call k ≤ n :=
    ((Nat.pow_le_pow_right (by decide) (le_max_left _ _)).trans
      (CallSetup.enough call hk)).trans (by omega)
  have happ : Refine.CallApprox call k
      (Cache.Live.storedResponse call n (Refine.callResponse call)) := by
    refine Cache.Live.stored_callApprox call k hk n hden _ fun r v hr hlive i => ?_
    have he := Refine.callResponse_spec call r v hr i
    refine ⟨⟨he.1, he.2.1, fun j hj => ?_⟩, fun j => ?_⟩
    · rw [he.2.2 j hj, sub_self, abs_zero]
      exact (Cache.Live.storedTolerance_pos call k hk).le
    · exact (Refine.exact_callApprox call k r v hr hlive i).2 j
  obtain ⟨henough, hsample, hcorr, _, _⟩ := CallSetup.double_denominator call hk _ happ
  have hs : 2 ^ (Cap.Stored.ofCall call k hk
      (Cache.Live.storedResponse call n (Refine.callResponse call)) happ).sampleBits ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans hsample
  have hres : 2 ^ (Cap.Stored.ofCall call k hk
      (Cache.Live.storedResponse call n (Refine.callResponse call)) happ).primalResidualBits ≤ n :=
    (CallSetup.residual call hk).trans (show CallSetup.denominator call hk ≤ n by omega)
  have hsqrt := sqrtUpper_rat
  have hpos : ∀ x : ℝ, 0 < x → 0 ≤ Parameters.sqrtUpper x := fun x hx =>
    (Real.sqrt_nonneg x).trans (Parameters.sqrtUpper_bounds hx).1
  obtain ⟨fh, hfh⟩ := exists_fraction call.params.h (hsqrt _) (call.hyp.h_pos).le
  obtain ⟨fa, hfa⟩ := exists_fraction call.params.alpha (by
    obtain ⟨qL, hqL⟩ := hL
    obtain ⟨qq, hqq⟩ := hq
    obtain ⟨qe, hqe⟩ := hsqrt d.ε⁻¹
    refine ⟨(4 + 4 * qq) * qL * qe, ?_⟩
    change (4 + 4 * quality) * d.L * Parameters.sqrtUpper d.ε⁻¹ = _
    rw [hqL, hqq, hqe]
    push_cast
    ring) call.hyp.α_pos.le
  let response := Refine.callResponse call
  let words := Cap.Stored.SampleWords.ofGrid _ n hs
  let m : Mount d Unit call hk :=
    { ctx := ()
      n := n
      enough := henough
      response := response
      approximate := happ
      words := words
      slot := CallSetup.slots call.saddle
      oracle := CallSetup.answer call.saddle n response
      h := fh
      alpha := fa
      layout := idealLayout I hm call.cuts }
  let F : Unit × Mutable → List Parts := fun x => Exact.evaluate call.saddle n x.2
  refine ⟨F, m, ?_, hfh, hfa, rfl, rfl, fun v e => ?_, fun j => ?_⟩
  rotate_left
  · simp [m, idealLayout]
  · simp [m, idealLayout]
  have ha : Config (m.mounted F).precision (m.mounted F).n (m.mounted F).layout :=
    BlockFlow.Ipm.Nonlinear.Words.Runtime.Setup.config_with (m.mounted F).sample (m.mounted F).words
  have hcontracts := CallSetup.exact_primal_contracts (m.mounted F).trial (m.mounted F).sample
    (show 2 ^ (m.mounted F).trial.primalResidualBits ≤ n from hres) (m.mounted F).words
    (m.mounted F).layout ha
  refine ⟨hcorr, ?_, hcontracts.1, hcontracts.2, ?_⟩
  · intro z _ _ i u hu
    exact CallSetup.answer_read call n response z i u hu
  · intro z hz hstop i
    have hlive : (∑ c, |(observe call.saddle n z).1 c|) +
        ∑ j, |(observe call.saddle n z).2 j| < Budget.cutoff (Refine.initialBound call) :=
      lt_of_not_ge fun hge => (not_le.mpr hstop) ((ha.stopped hz.1.1).mpr hge)
    have hbox := (Refine.exact_callApprox call k _ _ hz.2 hlive i).2
    have hU : 0 ≤ Refine.initialBound call := by linarith [Refine.initialBound_one call]
    have hcap : Refine.responseBound (Refine.initialBound call) ≤
        Refine.priceBound (Refine.initialBound call) := by
      unfold Refine.priceBound
      linarith [Refine.responseBound_nonneg hU]
    change (CallSetup.answer call.saddle n response z i.val).length ≤ k ∧
      ∀ v ∈ CallSetup.answer call.saddle n response z i.val, FixedGrid.canonical v ∧
        |FixedGrid.value n v| ≤ Refine.priceBound (Refine.initialBound call)
    unfold CallSetup.answer
    rw [dif_pos i.isLt]
    refine ⟨?_, ?_⟩
    · rw [List.length_ofFn, Fin.eta, Fintype.card_subtype]
      exact Refine.system_blockDim_with (eC := Ipm.Saddle.coordNum I)
        (eP := Ipm.Saddle.cutNum I call.cuts.length) (eB := Ipm.Saddle.blockNum I)
        call.s.y call.s.st call.hyp
        call.active.ipm.1.tau_pos.le hk i
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      refine ⟨truncateReal_canonical _ _, ?_⟩
      exact (truncateReal_bound ha.positive _).1.trans ((hbox _).trans hcap)

theorem exists_refineSupply {S : ℕ} (hτ : StartTau I d.f0 d.L d.R τ)
    (hS : dyadicScale d.R ^ 260 ≤ (S : ℝ)) (hL : ∃ q : ℚ, d.L = q) :
    ∃ (C T : ℕ) (sup : RefineSupply I),
      RefineCertified d τ a C S sup 0 ∧ SupplyBounded d τ a S sup T 0 := by
  classical
  obtain ⟨qL, hqL⟩ := hL
  have hm : 0 < I.m := by exact_mod_cast lt_of_lt_of_le zero_lt_one d.edges
  have hB : (0 : ℝ) < dyadicScale d.R := by unfold dyadicScale; positivity
  have hS0 : 0 < S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (pow_pos hB 260) hS
    exact_mod_cast this
  have h25 : ((2 ^ (25 * scaleBits d.R) : ℕ) : ℝ) = dyadicScale d.R ^ 25 := by
    unfold dyadicScale
    rw [← pow_mul, mul_comm (scaleBits d.R)]
    push_cast
    rfl
  have h10 : ((2 ^ (10 * scaleBits d.R) : ℕ) : ℝ) = dyadicScale d.R ^ 10 := by
    unfold dyadicScale
    rw [← pow_mul, mul_comm (scaleBits d.R)]
    push_cast
    rfl
  -- The hierarchy returns finitely many cut lists on the guarded points.
  let points : (I.Coord → Fin (2 ^ (10 * scaleBits d.R) * S + 1)) → I.Coord → ℝ :=
    fun num i => GridBracket.point S (num i).val
  have hfin : (⋃ num, ((approximationDraw d a (points num)).interpret
      BinaryReplay.fair).support).Finite := Set.finite_iUnion fun _ => support_finite _
  let fam := hfin.toFinset
  have hfam : ∀ p : PointData I.n I.m I.J, InRange I d.R (p.primal S) →
      ∀ cuts ∈ ((approximationDraw d a (p.primal S)).interpret BinaryReplay.fair).support,
        cuts ∈ fam := by
    intro p hX cuts hcuts
    have hnum := (inRange_words d hS0 h25 h10 p).mp hX
    refine hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr
      ⟨fun i => ⟨p.primalNum i, Nat.lt_succ_of_le (hnum i).2⟩, hcuts⟩)
  -- Grid and step words depend only on the budget and the number of cuts.
  have hfrac : ∀ (Γ : ℝ) (L : ℕ), ∃ fh fa : Fraction,
      fh.model = (refineParams d a Γ L).h ∧ fa.model = (refineParams d a Γ L).alpha := by
    intro Γ L
    have hε : 0 < d.ε⁻¹ := inv_pos.mpr d.eps_pos
    have hsq : ∀ x : ℝ, 0 ≤ Parameters.sqrtUpper x := by
      intro x
      unfold Parameters.sqrtUpper Parameters.sqrtLarge
      split <;> positivity
    have hL0 : 0 ≤ d.L := zero_le_one.trans d.curvature.1
    obtain ⟨fh, hfh⟩ := exists_fraction (refineParams d a Γ L).h (sqrtUpper_rat _) (hsq _)
    obtain ⟨fa, hfa⟩ := exists_fraction (refineParams d a Γ L).alpha (by
      obtain ⟨qe, hqe⟩ := sqrtUpper_rat d.ε⁻¹
      refine ⟨(4 + 4 * (qualityBound (cutSize d.R) (gameExponent (a + 1)) : ℚ)) * qL * qe, ?_⟩
      change (4 + 4 * cutQuality d.R a) * d.L * Parameters.sqrtUpper d.ε⁻¹ = _
      rw [hqL, hqe]
      unfold cutQuality
      push_cast
      ring) (by
      change 0 ≤ (4 + 4 * cutQuality d.R a) * d.L * Parameters.sqrtUpper d.ε⁻¹
      have : 0 ≤ cutQuality d.R a := by unfold cutQuality; positivity
      exact mul_nonneg (mul_nonneg (by positivity) hL0) (hsq _))
    exact ⟨fh, fa, hfh, hfa⟩
  choose fh fa hfh hfa using hfrac
  let Γ : ℕ → ℝ := fun l => 5 * (scheduleAt d τ).gamma l
  let grid : ℕ → ℕ → ℕ := fun l L =>
    ⌈needGrid d (cutQuality d.R a) (cutOverlap d.R) (Γ l) L⌉₊ + 1
  let cap : ℕ → ℕ → ℕ := fun l L =>
    ⌊(grid l L : ℝ) * refinementU I L (refineParams d a (Γ l) L) (2 * cutOverlap d.R + 1)⌋₊
  let reserve : ℕ → ℕ → ℕ := fun l L =>
    (2 * cutOverlap d.R + 1) * ((fa (Γ l) L * fh (Γ l) L).num * S * S * cap l L)
  let C := (Finset.range ((scheduleAt d τ).refinements + 1) ×ˢ
    Finset.range (fam.sup List.length + 1)).sup fun x => reserve x.1 x.2
  let T := fam.sup fun cuts =>
    150 * (I.n + I.m + I.J + cuts.length + Point.volume (idealLayout I hm cuts) + 1)
  have hy : ∀ (c : BlockCursor I) (p : PointData I.n I.m I.J)
      (cuts : List (Finset (Fin (I.n + I.m))))
      (h : Live d τ C S c ∧ TrimReady d τ C S c p ∧
        Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (p.primal S)) cuts
          (cutQuality d.R a) (cutOverlap d.R)),
      ∃ y : Mutable, CallAccepts d a cuts
        { grid := grid c.left cuts.length, h := fh (Γ c.left) cuts.length,
          alpha := fa (Γ c.left) cuts.length, layout := idealLayout I hm cuts, width := 0,
          priceCap := cap c.left cuts.length, run := fun _ => none, cost := fun _ => 0 }
        (p.model S ((scheduleAt d τ).stage c.phase) (Γ c.left)) y := by
    intro c p cuts h
    let call := Call.ofLive hτ h.1 h.2.1 (show 0 ≤ cutQuality d.R a by
      unfold cutQuality; positivity) ⟨cuts, h.2.2⟩
    have hle : needGrid d (cutQuality d.R a) (cutOverlap d.R) call.t.Γ call.cuts.length ≤
        (grid c.left cuts.length : ℝ) := by
      refine (Nat.le_ceil (needGrid d (cutQuality d.R a) (cutOverlap d.R) (Γ c.left)
        cuts.length)).trans ?_
      exact_mod_cast Nat.le_succ _
    obtain ⟨y, hpass, hprice⟩ := rounded_passes call _ (Nat.succ_pos _) hle
    exact ⟨y, ⟨fun _ _ => hpass, fun j => hprice (finCongr (Ipm.Saddle.card_cut I cuts.length) j)⟩⟩
  let sup : RefineSupply I := fun c p cuts =>
    if h : Live d τ C S c ∧ TrimReady d τ C S c p ∧
        Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (p.primal S)) cuts
          (cutQuality d.R a) (cutOverlap d.R) then
      some
        { grid := grid c.left cuts.length, h := fh (Γ c.left) cuts.length,
          alpha := fa (Γ c.left) cuts.length, layout := idealLayout I hm cuts, width := 0,
          priceCap := cap c.left cuts.length
          run := fun _ => some (Classical.choose (hy c p cuts h)), cost := fun _ => 0 }
    else none
  refine ⟨C, T, sup, ?_, ?_⟩
  · intro c p r hr live ready cuts hcuts good
    have h := And.intro live (And.intro ready good)
    have hmem := hfam p (trimReady_inRange d τ hτ hr live ready) cuts hcuts
    have hreserve : reserve c.left cuts.length ≤ C := by
      refine Finset.le_sup (f := fun x : ℕ × ℕ => reserve x.1 x.2)
        (b := (c.left, cuts.length)) (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le live.active.refinements_le)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hmem))
    refine ⟨_, dif_pos h, ?_, ?_⟩
    · exact
        { tail := rfl
          head := rfl
          inc := fun v e => by simp [idealLayout]
          cuts_eq := fun j => by simp [idealLayout]
          grid_pos := Nat.succ_pos _
          h_eq := hfh _ _
          alpha_eq := hfa _ _
          reserve := hreserve }
    · have hc := Classical.choose_spec (hy c p cuts h)
      unfold Almost
      refine le_of_eq_of_le (MeasureTheory.measure_mono_null (t := ∅) (fun bits hbits => ?_)
        MeasureTheory.measure_empty) le_rfl
      exact (hbits ⟨_, rfl, ⟨hc.passes, hc.prices⟩⟩).elim
  · intro c p r _ _ hX cuts hcuts K hK
    simp only [sup] at hK
    split at hK
    next h =>
      obtain rfl := Option.some.inj hK
      refine ⟨le_rfl, fun bits y => ?_⟩
      rw [Nat.zero_add]
      refine (updatePlan_cost _ _ _ _ _ _ _ _).trans ?_
      exact Finset.le_sup (f := fun cuts =>
        150 * (I.n + I.m + I.J + cuts.length + Point.volume (idealLayout I hm cuts) + 1))
        (hfam p hX cuts hcuts)
    next => cases hK

end BlockFlow.Word
