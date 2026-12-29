import BlockFlow.Ipm.Nonlinear.Cache.Arithmetic

/-!
# Accumulating all changed primal-row contributions

Each incidence of the selected block is processed exactly once.
Repeated price keys from different primal rows accumulate in the
same persistent scratch entry, before the unique price-neighbor
loop performs any price correction.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd Finset

/-- Scatter one weighted coordinate change into one price accumulator. -/
def scatterEntryM {V : Type} {p : ℕ} (dc : V) (acc : Fin p → V) (e : Fin p × V) :
    Method (OpRet V) (Fin p → V) := do
  let x ← Method.ask (R := OpRet V) (.mul e.2 dc)
  let y ← Method.ask (R := OpRet V) (.add (acc e.1) x)
  pure (Function.update acc e.1 y)

/-- Process every occurrence in one sparse primal row. -/
def scatterRowM {V : Type} {p : ℕ} (es : Entries V (Fin p)) (dc : V) (acc : Fin p → V) :
    Method (OpRet V) (Fin p → V) :=
  es.foldlM (scatterEntryM dc) acc

-- Sketch: Each matching key adds its contribution. Repeated keys are
-- accumulated, so this identity does not require a distinctness premise.
theorem scatterRowM_eval {p : ℕ} (es : Entries ℝ (Fin p)) (dc : ℝ) (acc : Fin p → ℝ)
    (j : Fin p) :
    evalExact (scatterRowM es dc acc) j =
      acc j + (es.map fun e => if e.1 = j then e.2*dc else 0).sum := by
  induction es generalizing acc with
  | nil => simp [scatterRowM, List.foldlM]
  | cons e es ih =>
    unfold scatterRowM at *
    rw [List.foldlM_cons, evalExact_bind, ih]
    simp only [scatterEntryM, evalExact_bind, evalExact_ask, evalExact_pure, evalOp,
      List.map_cons, List.sum_cons]
    by_cases h : e.1 = j
    · rw [if_pos h, ← h, Function.update_self]
      ring
    · have hn : j ≠ e.1 := Ne.symm h
      rw [if_neg h, Function.update_of_ne hn]
      ring

-- Sketch: A represented row's matching-key sum is exactly M_cj Δ_c.
theorem scatterRowM_spec {p : ℕ} {es : Entries ℝ (Fin p)} {f : Fin p → ℝ}
    (h : EntriesRep es f) (dc : ℝ) (acc : Fin p → ℝ) (j : Fin p) :
    evalExact (scatterRowM es dc acc) j = acc j + f j*dc := by
  have hs := h.sum_mul (fun k => if k=j then dc else 0)
  have he : (es.map fun e => if e.1=j then e.2*dc else 0) =
      es.map (fun e => e.2 * (if e.1=j then dc else 0)) := by
    apply List.map_congr_left
    intro e _
    split_ifs <;> simp
  rw [scatterRowM_eval, he, hs]
  congr 1
  rw [sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

-- Sketch: Every stored incidence costs one multiply and one add.
theorem scatterRowM_within {V : Type} {p : ℕ} (es : Entries V (Fin p)) (dc : V)
    (acc : Fin p → V) (hCost : ℕ) :
    (scatterRowM es dc acc).Within (opFee hCost) (2*es.length) := by
  unfold scatterRowM
  refine (Method.Within.foldlM (fun (_ : Fin p × V) => 2) ?_ acc es).mono ?_
  · intro a e
    unfold scatterEntryM
    exact (Method.within_ask (R := OpRet V) (.mul e.2 dc) (opFee hCost)).bind fun x =>
      (Method.within_ask (R := OpRet V) (.add (a e.1) x) (opFee hCost)).bind (m := 0)
        fun _ => Method.within_pure _ _
  · simp [Nat.mul_comm]

/-- Partial block update: the primal entries already written, the
scratch accumulation, and the accumulated block norm difference. -/
structure Prepare (V : Type) (N p : ℕ) where
  r : Fin N → V
  scratch : Fin p → V
  diff : V

/-- Process a primal coordinate using only its sparse stored row. -/
def prepareEntryM {V : Type} {N p q : ℕ} (d : Data V N p q)
    (r0 w : Fin N → V) (a : Prepare V N p) (c : Fin N) :
    Method (OpRet V) (Prepare V N p) := do
  let dc ← Method.ask (R := OpRet V) (.sub (w c) (r0 c))
  let an ← Method.ask (R := OpRet V) (.abs (w c))
  let ao ← Method.ask (R := OpRet V) (.abs (r0 c))
  let db ← Method.ask (R := OpRet V) (.sub an ao)
  let diff ← Method.ask (R := OpRet V) (.add a.diff db)
  let scratch ← scatterRowM (d.rows c) dc a.scratch
  pure ⟨Function.update a.r c (w c), scratch, diff⟩

/-- Read the response only at members of the selected block. -/
def prepareM {V : Type} {N p q : ℕ} (d : Data V N p q)
    (r0 w : Fin N → V) (xs : List (Fin N)) (init : Prepare V N p) :
    Method (OpRet V) (Prepare V N p) :=
  xs.foldlM (prepareEntryM d r0 w) init

-- Sketch: One iteration reads and writes a single primal entry,
-- accumulates its absolute norm change, and scatters its sparse row.
theorem prepareEntryM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) (r0 w : Fin S.N → ℝ) (a : Prepare ℝ S.N S.p) (c : Fin S.N) :
    let out := evalExact (prepareEntryM d r0 w a c)
    out.r = Function.update a.r c (w c) ∧
    out.diff = a.diff+(|w c|-|r0 c|) ∧
    ∀ j, out.scratch j = a.scratch j+S.M c j*(w c-r0 c) := by
  simp only [prepareEntryM, evalExact_bind, evalExact_ask, evalOp, evalExact_pure]
  exact ⟨trivial, trivial, scatterRowM_spec (hd.rows c) _ _⟩

-- Sketch: Fold the three pointwise identities over the visited
-- coordinates. The scratch value is a sum of all row contributions;
-- the primal vector changes only at the visited coordinates.
theorem prepareM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) (r0 w : Fin S.N → ℝ) (xs : List (Fin S.N)) (init : Prepare ℝ S.N S.p) :
    let out := evalExact (prepareM d r0 w xs init)
    (∀ c, out.r c = if c ∈ xs then w c else init.r c) ∧
    out.diff = init.diff+(xs.map fun c => |w c|-|r0 c|).sum ∧
    ∀ j, out.scratch j = init.scratch j+(xs.map fun c => S.M c j*(w c-r0 c)).sum := by
  induction xs generalizing init with
  | nil => simp [prepareM, List.foldlM]
  | cons c xs ih =>
    let a := evalExact (prepareEntryM d r0 w init c)
    have he := prepareEntryM_spec hd r0 w init c
    have h := ih a
    unfold prepareM at h ⊢
    rw [List.foldlM_cons, evalExact_bind]
    have h' := h
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hx := h'.1 x
      change (evalExact (xs.foldlM (prepareEntryM d r0 w) a)).r x = _
      rw [hx, he.1]
      by_cases hmem : x ∈ xs
      · simp [hmem]
      · by_cases hx' : x=c
        · subst x; simp [hmem]
        · simp [hmem,hx',Function.update_of_ne]
    · change (evalExact (xs.foldlM (prepareEntryM d r0 w) a)).diff = _
      rw [h'.2.1, he.2.1, List.map_cons, List.sum_cons]
      ring
    · intro j
      change (evalExact (xs.foldlM (prepareEntryM d r0 w) a)).scratch j = _
      rw [h'.2.2 j, he.2.2 j, List.map_cons, List.sum_cons]
      ring

-- Sketch: The member list covers the selected block. Its norm
-- difference and scratch sum are exactly the two compressed deltas.
theorem prepare_block_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {r w : Fin S.N → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) :
    let out := evalExact (prepareM d r w (d.members i) ⟨r, 0, 0⟩)
    out.r = w ∧ out.diff = deltaB S r w i ∧ out.scratch = delta S r w i := by
  have h := prepareM_spec hd r w (d.members i) ⟨r, 0, 0⟩
  refine ⟨?_, ?_, ?_⟩
  · funext c
    rw [h.1 c]
    simp only [hd.members_keys]
    split_ifs with hc
    · rfl
    · exact (hoff c hc).symm
  · change _ = _
    rw [h.2.1, zero_add, hd.member_sum]
    rfl
  · funext j
    rw [h.2.2 j]
    change 0 + _ = _
    rw [zero_add, hd.member_sum]
    rfl

-- Sketch: The five coordinate operations and the two operations per
-- incidence account for preparing the entire block.
theorem prepareM_within {V : Type} {N p q : ℕ} (d : Data V N p q)
    (r0 w : Fin N → V) (xs : List (Fin N)) (init : Prepare V N p) (hCost : ℕ) :
    (prepareM d r0 w xs init).Within (opFee hCost)
      ((xs.map fun c => 5+2*(d.rows c).length).sum) := by
  unfold prepareM
  apply Method.Within.foldlM
  intro a c
  unfold prepareEntryM
  let n := 2*(d.rows c).length
  refine ask_then_within (n := 4+n) (by unfold n; simp [opFee] <;> omega) ?_
  intro dc
  refine ask_then_within (n := 3+n) (by simp [opFee] <;> omega) ?_
  intro an
  refine ask_then_within (n := 2+n) (by simp [opFee] <;> omega) ?_
  intro ao
  refine ask_then_within (n := 1+n) (by simp [opFee] <;> omega) ?_
  intro db
  refine ask_then_within (n := n) (by simp [opFee] <;> omega) ?_
  intro diff
  exact (scatterRowM_within (d.rows c) dc a.scratch hCost).bind (m := 0) fun scratch =>
    Method.within_pure (Prepare.mk (Function.update a.r c (w c)) scratch diff) (opFee hCost)

end BlockFlow.Ipm.Nonlinear.Cache
