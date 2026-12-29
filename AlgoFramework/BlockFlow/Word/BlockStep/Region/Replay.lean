import BlockFlow.Word.BlockStep.Region.Kernels

/-! # The local solve without the method monad

`answer` is defined through `evalRat` of the search method. Here every piece is
an ordinary function on `ℚ`, on every input, and `answer_eq` identifies the two.
The word program replays these functions. -/

namespace BlockFlow.Word.BlockStep.Region

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Nonlinear
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval Finset

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {n l : ℕ}

theorem evalRat_gather {A : Type} [Inhabited A] (f : Fin n → Method (OpRet ℚ) A)
    (g : Fin n → A) (h : ∀ i, evalRat (f i) = some (g i)) :
    evalRat (Method.gather f) = some g := by
  have go : ∀ (xs : List (Fin n)) (a : Fin n → A),
      ∃ b : Fin n → A, evalRat (xs.foldlM (fun t i => do
          let x ← f i
          pure (Function.update t i x)) a) = some b ∧
        ∀ j, b j = if j ∈ xs then g j else a j := by
    intro xs
    induction xs with
    | nil => exact fun a => ⟨a, rfl, by simp⟩
    | cons i xs ih =>
      intro a
      obtain ⟨b, hb, hj⟩ := ih (Function.update a i (g i))
      refine ⟨b, ?_, fun j => ?_⟩
      · rw [List.foldlM_cons, evalRat_bind, evalRat_bind, h, Option.bind_some, evalRat_pure,
          Option.bind_some, hb]
      · rw [hj]
        by_cases hjx : j ∈ xs
        · simp [hjx]
        · by_cases hji : j = i
          · subst hji
            simp [hjx]
          · simp [hjx, hji]
  obtain ⟨b, hb, hj⟩ := go (List.finRange n) (fun _ => default)
  rw [Method.gather_eq, hb]
  exact congrArg some (funext fun j => by rw [hj, if_pos (List.mem_finRange j)])

/-! ## Scalar pieces -/

/-- The residual of one axis before rounding. -/
def movedCell (h base r : ℚ) : ℚ := if 1 + h * r ≤ 0 then base else base * (1 + h * r)

theorem evalRat_movedCell (h base r : ℚ) :
    evalRat (Oracle.movedCellM 0 1 h base r) = some (movedCell h base r) := by
  unfold Oracle.movedCellM movedCell
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some]
  by_cases hb : 1 + h * r ≤ 0
  · simp only [hb, decide_true, if_true, evalRat_pure]
  · simp only [hb, decide_false, Bool.false_eq_true, if_false]
    rfl

/-- One entry of `Oracle.residualM`. -/
def residualCell (τ linear mult z price base den g : ℚ) : ℚ :=
  base / den * (τ * g + linear - mult / z - price)

theorem evalRat_residualCell (d : Oracle.Data ℚ l) (den : ℚ) (z g : Fin l → ℚ) (j : Fin l) :
    evalRat (Oracle.residualCellM d den z g j) =
      some (residualCell d.tau (d.linear j) (d.mult j) (z j) (d.price j) (d.base j) den
        (g j)) := by
  unfold Oracle.residualCellM residualCell
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some]
  rfl

/-- One axis of `gradientL`: the padding axes `0, 1` carry `H` alone. -/
def axisValue (f : ℕ) (σ rate : ℚ) (g rhs : Fin l → ℚ) (y : Fin (l + 2) → ℚ)
    (a : Fin (l + 2)) : ℚ :=
  if ha : 2 ≤ a.val then
    let j : Fin l := ⟨a.val - 2, by have := a.isLt; omega⟩
    σ * hClosed f (y a) + (g j / rate - rhs j)
  else σ * hClosed f (y a)

/-- The cost part of `Oracle.blockM` at the moved point. -/
def blockPart (d : Oracle.Data ℚ l) (cost : Fin l → ℚ) (y : Fin (l + 2) → ℚ) : Fin l → ℚ :=
  fun j =>
    let z := movedCell d.h (d.base j) (y ⟨j.val + 2, by omega⟩)
    residualCell d.tau (d.linear j) (d.mult j) z (d.price j) (d.base j) (d.alpha * d.h)
      (if d.loads then cost j else 0)

theorem evalRat_blockM (d : Oracle.Data ℚ l) (cost : Fin l → ℚ) (r : Fin l → ℚ) :
    evalRat (Oracle.blockM d (fun _ => pure cost) r) =
      some (fun j => residualCell d.tau (d.linear j) (d.mult j)
        (movedCell d.h (d.base j) (r j)) (d.price j) (d.base j) (d.alpha * d.h)
        (if d.loads then cost j else 0)) := by
  have hm : evalRat (Oracle.movedM 0 1 d r) =
      some (fun j => movedCell d.h (d.base j) (r j)) :=
    evalRat_gather _ _ fun j => evalRat_movedCell _ _ _
  have hc : evalRat (if d.loads then
        (pure cost : Method (OpRet ℚ) (Fin l → ℚ)) else pure fun _ => 0) =
      some (fun j => if d.loads then cost j else 0) := by
    cases d.loads <;> rfl
  unfold Oracle.blockM
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, hm]
  rw [hc, Option.bind_some]
  exact evalRat_gather _ _ fun j => evalRat_residualCell _ _ _ _ _

theorem evalRat_gradientL (f : ℕ) (σ rate : ℚ) (d : Oracle.Data ℚ l) (cost rhs : Fin l → ℚ)
    (y : Fin (l + 2) → ℚ) :
    evalRat (gradientL f σ d (fun _ => pure cost) rate rhs y) =
      some (axisValue f σ rate (blockPart d cost y) rhs y) := by
  unfold gradientL
  rw [evalRat_bind, evalRat_blockM, Option.bind_some]
  refine evalRat_gather _ _ fun a => ?_
  unfold axisValue blockPart
  rw [evalRat_bind, evalRat_hM, Option.bind_some]
  by_cases ha : 2 ≤ a.val
  · simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, ha, dif_pos]
    rfl
  · simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, ha, dif_neg,
      not_false_eq_true, evalRat_pure]

/-! ## The probe -/

/-- The rounded residual and the acceptance test. -/
def residualValue {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (y : Fin (x.size + 2) → ℚ) : Option (Fin (x.size + 2) → ℚ) :=
  let reply := scaledReply E s x
    (fun j => movedCell x.h (x.base j) (y ⟨j.val + 2, by omega⟩))
  let σ := blockScale x.M reply.1
  let d := scaleData σ x.oracleData
  let g : Fin (x.size + 2) → ℚ := fun a => gridQ x.P
    (axisValue x.fuelH σ x.rate (blockPart d reply.2 y) (fun j => σ * x.rhs j) y a)
  if σ ≠ 0 ∧ ∑ a, g a * g a ≤ (σ * (x.omega / 2)) ^ 2 then none else some g

theorem evalRat_residualProbe {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (s : S) (x : Packet) (y : Fin (x.size + 2) → ℚ) :
    evalRat (residualProbe E s x y) = some (residualValue E s x y) := by
  have hm : evalRat (Oracle.movedM 0 1 x.oracleData (fun j => y ⟨j.val + 2, by omega⟩)) =
      some (fun j => movedCell x.h (x.base j) (y ⟨j.val + 2, by omega⟩)) :=
    evalRat_gather _ _ fun j => evalRat_movedCell _ _ _
  unfold residualProbe residualValue
  rw [evalRat_bind, hm, Option.bind_some]
  simp only [evalRat_bind, evalRat_gradientL, Option.bind_some, dot_value, evalRat_ask,
    replyRat, evalRat_pure, decide_eq_true_eq]

/-- The first member axis not above `lo`. -/
def guardScan (lo : ℚ) (y : Fin (l + 2) → ℚ) (js : List (Fin l)) : Option (Fin l) :=
  js.find? fun j => decide (y ⟨j.val + 2, by omega⟩ ≤ lo)

theorem evalRat_guardScan (lo : ℚ) (y : Fin (l + 2) → ℚ) (js : List (Fin l)) :
    evalRat (guardScanM lo y js) = some (guardScan lo y js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold guardScanM guardScan
    rw [evalRat_bind, evalRat_ask]
    change (some (decide (y ⟨j.val + 2, _⟩ ≤ lo))).bind _ = _
    rw [Option.bind_some, List.find?_cons]
    by_cases h : y ⟨j.val + 2, by omega⟩ ≤ lo
    · simp only [h, decide_true, if_true, evalRat_pure]
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      exact ih

/-- The cut `-e_j`. -/
def guardNormal (j : Fin l) : Fin (l + 2) → ℚ := fun a => if a.val = j.val + 2 then -1 else 0

/-- One visit of the search. -/
def probeValue {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (y : Fin (x.size + 2) → ℚ) : Option (Fin (x.size + 2) → ℚ) :=
  if ∑ a, y a * y a ≤ x.R ^ 2 then
    match guardScan (-1 / x.h + x.rho) y (List.finRange x.size) with
    | some j => some (guardNormal j)
    | none => residualValue E s x y
  else some y

theorem evalRat_probeQ {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (y : Fin (x.size + 2) → ℚ) :
    evalRat (probeQ E s x y) = some (probeValue E s x y) := by
  unfold probeQ probeValue
  rw [evalRat_bind, dot_value, Option.bind_some, evalRat_bind, evalRat_ask]
  change (some (decide (_ ≤ x.R ^ 2))).bind _ = _
  rw [Option.bind_some]
  by_cases h : ∑ a, y a * y a ≤ x.R ^ 2
  · simp only [h, decide_true, if_true]
    unfold domainL
    rw [evalRat_bind, evalRat_bind, evalRat_guardScan, Option.bind_some]
    cases guardScan (-1 / x.h + x.rho) y (List.finRange x.size) with
    | none =>
      rw [evalRat_pure, Option.bind_some]
      exact evalRat_residualProbe E s x y
    | some j => rfl
  · simp only [h, decide_false, Bool.false_eq_true, if_false, evalRat_pure]

/-! ## The central cut -/

/-- The largest magnitude of an entry, `0` for the empty vector. -/
def maxAbs (a : Fin n → ℚ) : ℚ :=
  (List.finRange n).foldl (fun v i => if v ≤ |a i| then |a i| else v) 0

theorem evalRat_maxAbs (a : Fin n → ℚ) :
    evalRat (Dense.maxAbsM 0 a) = some (maxAbs a) := by
  have go : ∀ (xs : List (Fin n)) (v : ℚ), evalRat (xs.foldlM (Dense.maxStep a) v) =
      some (xs.foldl (fun v i => if v ≤ |a i| then |a i| else v) v) := by
    intro xs
    induction xs with
    | nil => intro v; rfl
    | cons i xs ih =>
      intro v
      have h : evalRat (Dense.maxStep a v i) = some (if v ≤ |a i| then |a i| else v) := by
        unfold Dense.maxStep
        simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, evalRat_pure,
          decide_eq_true_eq]
      rw [List.foldlM_cons, evalRat_bind, h, Option.bind_some, ih, List.foldl_cons]
  exact go _ _

/-- The bisection of `Root.rootM`. -/
def bisect (t : ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, s => s
  | k + 1, s =>
    let mid := (s.1 + s.2) / 2
    bisect t k (if mid * mid ≤ t then (mid, s.2) else (s.1, mid))

theorem evalRat_bisect (t : ℚ) (k : ℕ) (s : ℚ × ℚ) :
    evalRat (Root.bisectM t 2 k s) = some (bisect t k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h : evalRat (Root.stepM t 2 s) = some
        (if (s.1 + s.2) / 2 * ((s.1 + s.2) / 2) ≤ t then ((s.1 + s.2) / 2, s.2)
          else (s.1, (s.1 + s.2) / 2)) := by
      unfold Root.stepM
      simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, evalRat_pure,
        decide_eq_true_eq]
    unfold Root.bisectM
    rw [evalRat_bind, h, Option.bind_some, ih]
    rfl

/-- The upper endpoint of the bisection from `[0, 2^M]`. -/
def rootValue (bits M : ℕ) (t : ℚ) : ℚ := (bisect t (Root.rounds bits M) (0, 2 ^ M)).2

theorem evalRat_root (bits M : ℕ) (t : ℚ) :
    evalRat (Root.rootM bits M t) = some (rootValue bits M t) := by
  unfold Root.rootM rootValue
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, evalRat_bisect,
    evalRat_pure]

/-- One regridded central cut before the projection. -/
def cutValue (M : ℕ) (s : Dense.Frame ℚ n) (a : Fin n → ℚ) : Dense.Frame ℚ n :=
  let m := maxAbs a
  let a' : Fin n → ℚ := fun i => a i / m
  let u : Fin n → ℚ := fun i => ∑ j, s.2 i j * a' j
  let t := ∑ i, a' i * u i
  let rt := rootValue (rootBits n) M t
  let cDen := ((n : ℚ) + 1) * rt
  let rank := 2 / (((n : ℚ) + 1) * t)
  let σ := (n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)
  let scale := (Dense.inflationRat n) ^ 2
  (fun i => s.1 i - u i / cDen,
    fun i j => scale * (σ * (s.2 i j - rank * (u i * u j))))

theorem evalRat_tightCut (M : ℕ) (s : Dense.Frame ℚ n) (a : Fin n → ℚ) :
    evalRat (tightCutM M s a) = some (cutValue M s a) := by
  have hn : evalRat (Dense.normalizeM a) = some (fun i => a i / maxAbs a) := by
    unfold Dense.normalizeM
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, evalRat_maxAbs]
    exact evalRat_gather _ _ fun i => rfl
  unfold tightCutM
  rw [evalRat_bind, hn, Option.bind_some, evalRat_bind]
  have hcut : ∀ a' : Fin n → ℚ, evalRat (Dense.cutM (shortRootM n M) s a') = some
      (let u : Fin n → ℚ := fun i => ∑ j, s.2 i j * a' j
       let t := ∑ i, a' i * u i
       let rt := rootValue (rootBits n) M t
       (fun i => s.1 i - u i / (((n : ℚ) + 1) * rt),
        fun i j => (n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1) *
          (s.2 i j - 2 / (((n : ℚ) + 1) * t) * (u i * u j)))) := by
    intro a'
    have hu : evalRat (Dense.matVecM 0 s.2 a') = some (fun i => ∑ j, s.2 i j * a' j) :=
      evalRat_gather _ _ fun i => dot_value _ _
    have hc : ∀ t, evalRat (Dense.coeffM (shortRootM n M) n t) = some
        ⟨((n : ℚ) + 1) * rootValue (rootBits n) M t, 2 / (((n : ℚ) + 1) * t),
          (n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)⟩ := by
      intro t
      have hr : evalRat (shortRootM (V := ℚ) n M t) = some (rootValue (rootBits n) M t) :=
        evalRat_root _ _ _
      unfold Dense.coeffM
      simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, hr, evalRat_pure]
    have hcen : ∀ (u : Fin n → ℚ) (den : ℚ),
        evalRat (Dense.centerM s.1 u den) = some (fun i => s.1 i - u i / den) :=
      fun u den => evalRat_gather _ _ fun i => by
        simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some]
        rfl
    have hsh : ∀ (u : Fin n → ℚ) (rank σ : ℚ),
        evalRat (Dense.shapeM s.2 u rank σ) =
          some (fun i j => σ * (s.2 i j - rank * (u i * u j))) :=
      fun u rank σ => evalRat_gather _ _ fun i => evalRat_gather _ _ fun j => by
        simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some]
        rfl
    unfold Dense.cutM
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, hu, dot_value, hc, hcen,
      hsh, evalRat_pure]
  rw [hcut, Option.bind_some]
  have hinf : ∀ f : Dense.Frame ℚ n, evalRat (Dense.inflateM f) =
      some (f.1, fun i j => (Dense.inflationRat n) ^ 2 * f.2 i j) := by
    intro f
    have h : evalRat (Method.gather (fun i : Fin n => Method.gather (fun j : Fin n =>
        Method.ask (R := OpRet ℚ) (.mul ((Dense.inflationRat n) ^ 2) (f.2 i j))))) =
        some (fun i j => (Dense.inflationRat n) ^ 2 * f.2 i j) :=
      evalRat_gather _ _ fun i => evalRat_gather _ _ fun j => rfl
    unfold Dense.inflateM
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, h, evalRat_pure]
  rw [hinf]
  rfl

/-! ## The loop -/

/-- One cut and projection. -/
def nextFrame (G K M : ℕ) (s : Dense.Frame ℚ n) (a : Fin n → ℚ) : Dense.Frame ℚ n :=
  projectRat G (clampFrame K (cutValue M s a))

/-- The search with a fixed number of visits. -/
def runValue (probe : (Fin n → ℚ) → Option (Fin n → ℚ)) (G K M : ℕ) :
    ℕ → Dense.Frame ℚ n → Option (Fin n → ℚ)
  | 0, _ => none
  | k + 1, s =>
    match probe s.1 with
    | none => some s.1
    | some a => runValue probe G K M k (nextFrame G K M s a)

theorem evalRat_run (probe : Dense.DomainCall ℚ n)
    (value : (Fin n → ℚ) → Option (Fin n → ℚ)) (hp : ∀ y, evalRat (probe y) = some (value y))
    (G K M : ℕ) (k : ℕ) (s : Dense.Frame ℚ n) :
    ∃ t, evalRat (tightRunM probe (projectL G K) M k s) =
      some (runValue value G K M k s, t) := by
  induction k generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ k ih =>
    rw [tightRunM, runValue, evalRat_bind, hp, Option.bind_some]
    cases h : value s.1 with
    | none => exact ⟨s, rfl⟩
    | some a =>
      obtain ⟨t, ht⟩ := ih (nextFrame G K M s a)
      refine ⟨t, ?_⟩
      dsimp only
      rw [evalRat_bind, evalRat_tightCut, Option.bind_some, evalRat_bind]
      unfold projectL
      rw [evalRat_pure, Option.bind_some]
      exact ht

/-- The initial ball of radius `R` about the origin. -/
def startFrame (R : ℚ) : Dense.Frame ℚ n :=
  (fun _ => 0, fun i j => if i = j then R * R else 0)

/-- The accepted center of the local solve. -/
def solveValue {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : Option (Fin (x.size + 2) → ℚ) :=
  runValue (probeValue E s x) x.G x.K x.rootExp
    (Regrid.fuel (x.size + 2) (x.B + x.B)) (startFrame x.R)

theorem evalRat_solveQ {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : ∃ t, evalRat (solveQ E s x) = some (solveValue E s x, t) := by
  have hi : evalRat (Dense.initialM (n := x.size + 2) (fun _ => (0 : ℚ)) x.R (x.omega / 2)) =
      some ⟨0, x.R * x.R, x.omega / 2 * (x.omega / 2), startFrame x.R⟩ := by
    have h : evalRat (Method.gather (fun i : Fin (x.size + 2) =>
        Method.gather (fun j : Fin (x.size + 2) =>
          (pure (if i = j then x.R * x.R else 0 : ℚ) : Method (OpRet ℚ) ℚ)))) =
        some (fun i j => if i = j then x.R * x.R else 0) :=
      evalRat_gather _ _ fun i => evalRat_gather _ _ fun j => rfl
    unfold Dense.initialM
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, h, evalRat_pure,
      startFrame]
  obtain ⟨t, ht⟩ := evalRat_run (probeQ E s x) (probeValue E s x) (evalRat_probeQ E s x)
    x.G x.K x.rootExp (Regrid.fuel (x.size + 2) (x.B + x.B)) (startFrame x.R)
  refine ⟨t, ?_⟩
  unfold solveQ searchM
  rw [evalRat_bind, hi, Option.bind_some]
  exact ht

/-- The answer as an ordinary function of the packet. -/
def answerValue {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : List Engine.FixedGrid.Parts :=
  match solveValue E s x with
  | some z =>
    List.ofFn fun j : Fin x.size => SignedRatio.convert x.N (encode (z ⟨j.val + 2, by omega⟩))
  | none => []

theorem answer_eq {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : answer E s x = answerValue E s x := by
  obtain ⟨t, ht⟩ := evalRat_solveQ E s x
  unfold answer answerValue
  rw [ht]
  cases solveValue E s x <;> rfl

/-! ## Exponents from the evaluator

A returned exponent is a stored number, so `2 ^ d` cannot be formed for the
exponent gap `d`. These forms form it only when `d ≤ log2 (m * P)`. -/

/-- `scaledEntry` for an entry whose stored exponent is at most `E`. -/
theorem scaledEntry_closed (S P E : ℕ) (w : SignedWords) (d : ℕ)
    (hd : integer w.2.1 = (E : ℤ) - d) :
    scaledEntry S P E w =
      if w.2.2 = 0 ∨ S = 0 ∨ P = 0 then 0
      else if Nat.log2 (w.2.2 * P) < d then (if w.1 = 0 then 0 else -1 / (P : ℚ))
      else gridQ P (clampQ 2 ((if w.1 = 0 then 1 else -1) * (w.2.2 : ℚ) / ((S : ℚ) * 2 ^ d))) := by
  have hv : replyValue S w / 2 ^ E =
      (if w.1 = 0 then 1 else -1) * (w.2.2 : ℚ) / ((S : ℚ) * 2 ^ d) := by
    unfold replyValue
    rw [hd, zpow_sub₀ (two_ne_zero), zpow_natCast, zpow_natCast]
    have h : (2 : ℚ) ^ E ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  unfold scaledEntry
  rw [hv]
  have zero : gridQ P (clampQ 2 0) = 0 := by
    have : clampQ 2 0 = 0 := by norm_num [clampQ]
    simp [this, gridQ]
  by_cases h0 : w.2.2 = 0 ∨ S = 0 ∨ P = 0
  · rw [if_pos h0]
    rcases h0 with h | h | h
    · simpa [h] using zero
    · simpa [h] using zero
    · simp [gridQ, h]
  rw [if_neg h0]
  obtain ⟨hm, hS, hP⟩ : w.2.2 ≠ 0 ∧ S ≠ 0 ∧ P ≠ 0 := by
    simpa only [not_or] using h0
  by_cases hbig : Nat.log2 (w.2.2 * P) < d
  swap
  · rw [if_neg hbig]
  rw [if_pos hbig]
  have hlt : w.2.2 * P < 2 ^ d := (Nat.log2_lt (Nat.mul_ne_zero hm hP)).1 hbig
  have hPq : (0 : ℚ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP
  have hSq : (1 : ℚ) ≤ S := by exact_mod_cast Nat.pos_of_ne_zero hS
  have hmq : (0 : ℚ) < w.2.2 := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hden : (0 : ℚ) < (S : ℚ) * 2 ^ d := mul_pos (lt_of_lt_of_le one_pos hSq) (by positivity)
  set u : ℚ := (w.2.2 : ℚ) / ((S : ℚ) * 2 ^ d) with hu
  have hu0 : 0 < u := div_pos hmq hden
  have hPu : (P : ℚ) * u < 1 := by
    rw [hu, ← mul_div_assoc, div_lt_one hden]
    have h1 : (P : ℚ) * w.2.2 < 2 ^ d := by
      rw [mul_comm]
      exact_mod_cast hlt
    exact h1.trans_le (le_mul_of_one_le_left (by positivity) hSq)
  have hu1 : u ≤ 1 := by
    have hP1 : (1 : ℚ) ≤ P := by exact_mod_cast Nat.pos_of_ne_zero hP
    exact (le_mul_of_one_le_left hu0.le hP1).trans hPu.le
  have clamp : ∀ a : ℚ, -1 ≤ a → a ≤ 1 → clampQ 2 a = a := by
    intro a h1 h2
    unfold clampQ
    rw [min_eq_right (by push_cast; linarith), max_eq_right (by push_cast; linarith)]
  by_cases hs : w.1 = 0
  · rw [if_pos hs, if_pos hs, one_mul, ← hu, clamp u (by linarith) hu1]
    unfold gridQ
    have : ⌊(P : ℚ) * u⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by push_cast; exact (mul_pos hPq hu0).le, by push_cast; linarith⟩
    rw [this]
    simp
  · rw [if_neg hs, if_neg hs, neg_one_mul, neg_div, ← hu, clamp (-u) (by linarith) (by linarith)]
    unfold gridQ
    have : ⌊(P : ℚ) * -u⌋ = -1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [mul_neg (P : ℚ) u],
        by push_cast; linarith [mul_neg (P : ℚ) u, mul_pos hPq hu0]⟩
    rw [this]
    simp

/-- The test of `blockScale`, without forming `2 ^ E`. -/
theorem blockScale_closed (M E : ℕ) :
    blockScale M E = if M ≠ 0 ∧ E ≤ Nat.log2 M then (2 ^ E)⁻¹ else 0 := by
  unfold blockScale
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    have hM : M ≠ 0 := by
      have := Nat.two_pow_pos E
      omega
    exact ⟨hM, (Nat.le_log2 hM).2 h⟩
  · exact fun h => (Nat.le_log2 h.1).1 h.2

/-- Every stored exponent is within the block exponent, so
`scaledEntry_closed` applies to every member. -/
theorem replyExp_le_blockExp (y : List SignedWords) (j : Fin l) :
    replyExp (y.getD j.val default) ≤ (blockExp l y : ℤ) := by
  refine (Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_)
  exact Finset.le_sup (f := fun j : Fin l => (replyExp (y.getD j.val default)).toNat)
    (mem_univ j)

end BlockFlow.Word.BlockStep.Region
