import BlockFlow.Impl.SolverData

/-!
# A2(b): exact residual check (task L3b)

`residualCheckM` (yours) decides whether `(r, v)` passes the test the refinement step needs
(P8 `refine_explicit`): both residual vectors of Equation (5) are at most `η` in every entry,
and `r` is in the domain (`lo c < r c`). Compute `Mᵀr` by accumulating
`rowVal c k · r c` into an array indexed by `rowCol c k` over all rows, `(M v)_c` from row `c`,
`F r c` with the oracle question `(c, r c)` (one-coordinate blocks), and `H` with `.H`.
Generic over the opaque scalar type (D12).

Frozen statements; `residualCheckM` is yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd

/-- Accumulate `Mᵀ r` over the entries `k, k+1, ...` of row `c`. -/
def rowMTrLoop {V : Type} {N p q : ℕ} (d : SysData V N p q) (r : Fin N → V)
    (c : Fin N) : (fuel k : ℕ) → (acc : Fin p → V) → Method (LRet V N) (Fin p → V)
  | 0, _, acc => pure acc
  | fuel + 1, k, acc =>
      if h : k < d.rowLen c then do
        let idx : Fin (d.rowLen c) := ⟨k, h⟩
        let j := d.rowCol c idx
        let term ← Method.ask (R := LRet V N) (.inl (.mul (d.rowVal c idx) (r c)))
        let s ← Method.ask (R := LRet V N) (.inl (.add (acc j) term))
        rowMTrLoop d r c fuel (k + 1) (Function.update acc j s)
      else pure acc

/-- Accumulate `Mᵀ r` over all rows. -/
def mtrRowsLoop {V : Type} {N p q : ℕ} (d : SysData V N p q) (r : Fin N → V) :
    (fuel k : ℕ) → (acc : Fin p → V) → Method (LRet V N) (Fin p → V)
  | 0, _, acc => pure acc
  | fuel + 1, k, acc =>
      if h : k < N then do
        let c : Fin N := ⟨k, h⟩
        let acc' ← rowMTrLoop d r c (d.rowLen c) 0 acc
        mtrRowsLoop d r fuel (k + 1) acc'
      else pure acc

/-- Check one price residual entry. -/
def priceCheckItem {V : Type} {N p q : ℕ} (d : SysData V N p q) (η : V)
    (v : Fin p → V) (mtr : Fin p → V) (j : Fin p) : Method (LRet V N) Bool := do
  let eg ← Method.ask (R := LRet V N) (.inl (.add (d.g j) (mtr j)))
  let hv ← Method.ask (R := LRet V N) (.inl (.H (v j)))
  let mh ← Method.ask (R := LRet V N) (.inl (.mul d.mu hv))
  let res ← Method.ask (R := LRet V N) (.inl (.add eg mh))
  let ar ← Method.ask (R := LRet V N) (.inl (.abs res))
  Method.ask (R := LRet V N) (.inl (.le ar η))

/-- Check all price residual entries. -/
def priceCheckLoop {V : Type} {N p q : ℕ} (d : SysData V N p q) (η : V)
    (v : Fin p → V) (mtr : Fin p → V) : (fuel k : ℕ) → Method (LRet V N) Bool
  | 0, _ => pure true
  | fuel + 1, k =>
      if h : k < p then do
        let b : Bool ← priceCheckItem d η v mtr ⟨k, h⟩
        if b then priceCheckLoop d η v mtr fuel (k + 1) else pure false
      else pure true

/-- Check `r` lies in the domain. -/
def domainCheckLoop {V : Type} {N p q : ℕ} (d : SysData V N p q) (r : Fin N → V) :
    (fuel k : ℕ) → Method (LRet V N) Bool
  | 0, _ => pure true
  | fuel + 1, k =>
      if h : k < N then do
        let c : Fin N := ⟨k, h⟩
        let b : Bool ← Method.ask (R := LRet V N) (.inl (.le (r c) (d.lo c)))
        if b then pure false else domainCheckLoop d r fuel (k + 1)
      else pure true

/-- Compute `(M v)_c` from row `c`. -/
def rowMvLoop {V : Type} {N p q : ℕ} (d : SysData V N p q) (v : Fin p → V)
    (c : Fin N) : (fuel k : ℕ) → (acc : V) → Method (LRet V N) V
  | 0, _, acc => pure acc
  | fuel + 1, k, acc =>
      if h : k < d.rowLen c then do
        let idx : Fin (d.rowLen c) := ⟨k, h⟩
        let term ← Method.ask (R := LRet V N)
          (.inl (.mul (d.rowVal c idx) (v (d.rowCol c idx))))
        let acc' ← Method.ask (R := LRet V N) (.inl (.add acc term))
        rowMvLoop d v c fuel (k + 1) acc'
      else pure acc

/-- Check one primal residual entry. -/
def primalCheckItem {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) (η : V)
    (r : Fin N → V) (v : Fin p → V) (c : Fin N) : Method (LRet V N) Bool := do
  let mv ← rowMvLoop d v c (d.rowLen c) 0 default
  let fc ← Method.ask (R := LRet V N) (.inr (c, r c))
  let hr ← Method.ask (R := LRet V N) (.inl (.H (r c)))
  let muh ← Method.ask (R := LRet V N) (.inl (.mul d.mu hr))
  let diff ← Method.ask (R := LRet V N) (.inl (.sub fc mv))
  let res ← Method.ask (R := LRet V N) (.inl (.add diff muh))
  let ar ← Method.ask (R := LRet V N) (.inl (.abs res))
  Method.ask (R := LRet V N) (.inl (.le ar η))

/-- Check all primal residual entries. -/
def primalCheckLoop {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (η : V) (r : Fin N → V) (v : Fin p → V) : (fuel k : ℕ) → Method (LRet V N) Bool
  | 0, _ => pure true
  | fuel + 1, k =>
      if h : k < N then do
        let b : Bool ← primalCheckItem d η r v ⟨k, h⟩
        if b then primalCheckLoop d η r v fuel (k + 1) else pure false
      else pure true

/-- The residual check (yours). -/
def residualCheckM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) (η : V)
    (r : Fin N → V) (v : Fin p → V) : Method (LRet V N) Bool := do
  let mtr ← mtrRowsLoop d r N 0 (fun _ => default)
  let bd : Bool ← domainCheckLoop d r N 0
  if bd then do
    let bp : Bool ← priceCheckLoop d η v mtr p 0
    if bp then do
      let bc : Bool ← primalCheckLoop d η r v N 0
      if bc then pure true else pure false
    else pure false
  else pure false

/-! ### Helper lemmas -/

private lemma sum_fin_filter_ge_succ_real {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    (∑ i : Fin n with k ≤ i.val, f i) =
      f ⟨k, hk⟩ + ∑ i : Fin n with k + 1 ≤ i.val, f i := by
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n => k ≤ i.val
  let a : Fin n := ⟨k, hk⟩
  have ha : a ∈ s := by simp [s, a]
  have hset : (Finset.univ.filter fun i : Fin n => k + 1 ≤ i.val) = s.erase a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s]
    constructor
    · intro hi
      refine ⟨?_, by omega⟩
      intro hia
      have hv : i.val = k := by
        rw [show i = a from hia]
      omega
    · intro hi
      obtain ⟨hne, hle⟩ := hi
      have hv : i.val ≠ k := by
        intro hv
        apply hne
        apply Fin.ext
        simpa [a] using hv
      omega
  rw [show (∑ i : Fin n with k ≤ i.val, f i) = ∑ i ∈ s, f i from rfl]
  rw [hset]
  rw [← Finset.sum_erase_add _ _ ha]
  ring

private lemma sum_fin_filter_ge_succ_nat {n : ℕ} (f : Fin n → ℕ) (k : ℕ) (hk : k < n) :
    (∑ i : Fin n with k ≤ i.val, f i) =
      f ⟨k, hk⟩ + ∑ i : Fin n with k + 1 ≤ i.val, f i := by
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n => k ≤ i.val
  let a : Fin n := ⟨k, hk⟩
  have ha : a ∈ s := by simp [s, a]
  have hset : (Finset.univ.filter fun i : Fin n => k + 1 ≤ i.val) = s.erase a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s]
    constructor
    · intro hi
      refine ⟨?_, by omega⟩
      intro hia
      have hv : i.val = k := by
        rw [show i = a from hia]
      omega
    · intro hi
      obtain ⟨hne, hle⟩ := hi
      have hv : i.val ≠ k := by
        intro hv
        apply hne
        apply Fin.ext
        simpa [a] using hv
      omega
  rw [show (∑ i : Fin n with k ≤ i.val, f i) = ∑ i ∈ s, f i from rfl]
  rw [hset]
  rw [← Finset.sum_erase_add _ _ ha]
  ring

private lemma within_ask_unit {V : Type} {N : ℕ} {hCost fCost : ℕ} (q : LQ V N)
    (hq : lFee hCost fCost q = 1) :
    (Method.ask (R := LRet V N) q).Within (lFee hCost fCost) 1 := by
  rw [← hq]
  exact Method.within_ask q _

private lemma within_ask_H {V : Type} {N : ℕ} {hCost fCost : ℕ} (a : V) :
    (Method.ask (R := LRet V N) (.inl (.H a))).Within (lFee hCost fCost) hCost := by
  simpa [lFee, opFee] using (Method.within_ask (R := LRet V N) (.inl (.H a))
    (lFee hCost fCost))

private lemma rowMTrLoop_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (r : Fin N → V) (c : Fin N) (hCost fCost : ℕ) :
    ∀ (fuel k : ℕ) (acc : Fin p → V),
      (rowMTrLoop d r c fuel k acc).Within (lFee hCost fCost) (2 * fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc
    simp only [rowMTrLoop]
    exact Method.within_pure acc _
  | succ fuel ih =>
    intro k acc
    simp only [rowMTrLoop]
    split_ifs with h
    · have htarget : 2 * (fuel + 1) = 1 + (1 + 2 * fuel) := by omega
      rw [htarget]
      let idx : Fin (d.rowLen c) := ⟨k, h⟩
      let j : Fin p := d.rowCol c idx
      refine (Method.within_ask (R := LRet V N)
        (q := (Sum.inl (.mul (d.rowVal c idx) (r c)) : LQ V N))
        (lFee hCost fCost)).bind (m := 1 + 2 * fuel) ?_
      intro term
      refine (Method.within_ask (R := LRet V N)
        (q := (Sum.inl (.add (acc j) term) : LQ V N))
        (lFee hCost fCost)).bind (m := 2 * fuel) ?_
      intro s
      simpa using ih (k + 1) (Function.update acc j s)
    · exact (Method.within_pure acc _).mono (Nat.zero_le _)

private lemma mtrRowsLoop_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (r : Fin N → V) (hCost fCost : ℕ) :
    ∀ (fuel k : ℕ) (acc : Fin p → V), k + fuel = N →
      (mtrRowsLoop d r fuel k acc).Within (lFee hCost fCost)
        (2 * ∑ c : Fin N with k ≤ c.val, d.rowLen c) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hk
    have hkN : k = N := by omega
    subst k
    have hsum : (∑ c : Fin N with N ≤ c.val, d.rowLen c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      simp at hc
      have := c.isLt
      omega
    simp only [mtrRowsLoop]
    have hp : (pure acc : Method (LRet V N) (Fin p → V)).Within
        (lFee hCost fCost) (2 * ∑ c : Fin N with N ≤ c.val, d.rowLen c) := by
      rw [hsum]
      exact Method.within_pure acc _
    exact hp
  | succ fuel ih =>
    intro k acc hk
    have hlt : k < N := by omega
    let c0 : Fin N := ⟨k, hlt⟩
    have hk' : k + 1 + fuel = N := by omega
    have hsum := sum_fin_filter_ge_succ_nat (fun c : Fin N => d.rowLen c) k hlt
    have htarget : 2 * ∑ c : Fin N with k ≤ c.val, d.rowLen c =
        2 * d.rowLen c0 + 2 * ∑ c : Fin N with k + 1 ≤ c.val, d.rowLen c := by
      rw [hsum]
      dsimp [c0]
      ring
    simp only [mtrRowsLoop]
    rw [dif_pos hlt]
    rw [htarget]
    refine (rowMTrLoop_within d r c0 hCost fCost (d.rowLen c0) 0 acc).bind
      (m := 2 * ∑ c : Fin N with k + 1 ≤ c.val, d.rowLen c) ?_
    intro acc'
    exact ih (k + 1) acc' hk'

private lemma priceCheckItem_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (η : V) (v : Fin p → V) (mtr : Fin p → V) (j : Fin p) (hCost fCost : ℕ) :
    (priceCheckItem d η v mtr j).Within (lFee hCost fCost) (hCost + 5) := by
  unfold priceCheckItem
  rw [show hCost + 5 = 1 + (hCost + 4) by omega]
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.add (d.g j) (mtr j)) : LQ V N) (by simp [lFee, opFee])).bind
    (m := hCost + 4) ?_
  intro eg
  refine (within_ask_H (N := N) (hCost := hCost) (fCost := fCost) (v j)).bind
    (m := 4) ?_
  intro hv
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.mul d.mu hv) : LQ V N) (by simp [lFee, opFee])).bind (m := 3) ?_
  intro mh
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.add eg mh) : LQ V N) (by simp [lFee, opFee])).bind (m := 2) ?_
  intro res
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.abs res) : LQ V N) (by simp [lFee, opFee])).bind (m := 1) ?_
  intro ar
  exact within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.le ar η) : LQ V N) (by simp [lFee, opFee])

private lemma priceCheckLoop_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (η : V) (v : Fin p → V) (mtr : Fin p → V) (hCost fCost : ℕ) :
    ∀ (fuel k : ℕ), (priceCheckLoop d η v mtr fuel k).Within (lFee hCost fCost)
      (fuel * (hCost + 5)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k
    simp only [priceCheckLoop]
    exact Method.within_pure true _
  | succ fuel ih =>
    intro k
    simp only [priceCheckLoop]
    split_ifs with h
    · rw [show (fuel + 1) * (hCost + 5) = (hCost + 5) + fuel * (hCost + 5) by ring]
      refine (priceCheckItem_within d η v mtr ⟨k, h⟩ hCost fCost).bind
        (m := fuel * (hCost + 5)) ?_
      intro b
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Method.within_pure false _).mono (Nat.zero_le _)
      | true =>
        simp only [↓reduceIte]
        exact ih (k + 1)
    · exact (Method.within_pure true _).mono (Nat.zero_le _)

private lemma domainCheckLoop_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (r : Fin N → V) (hCost fCost : ℕ) :
    ∀ (fuel k : ℕ), (domainCheckLoop d r fuel k).Within (lFee hCost fCost) fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k
    simp only [domainCheckLoop]
    exact Method.within_pure true _
  | succ fuel ih =>
    intro k
    simp only [domainCheckLoop]
    split_ifs with h
    · rw [show fuel + 1 = 1 + fuel by omega]
      let c : Fin N := ⟨k, h⟩
      refine (within_ask_unit (hCost := hCost) (fCost := fCost)
        (.inl (.le (r c) (d.lo c)) : LQ V N) (by simp [lFee, opFee])).bind
        (m := fuel) ?_
      intro b
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (k + 1)
      | true =>
        simp only [↓reduceIte]
        exact (Method.within_pure false _).mono (Nat.zero_le _)
    · exact (Method.within_pure true _).mono (Nat.zero_le _)

private lemma rowMvLoop_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (v : Fin p → V) (c : Fin N) (hCost fCost : ℕ) :
    ∀ (fuel k : ℕ) (acc : V),
      (rowMvLoop d v c fuel k acc).Within (lFee hCost fCost) (2 * fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc
    simp only [rowMvLoop]
    exact Method.within_pure acc _
  | succ fuel ih =>
    intro k acc
    simp only [rowMvLoop]
    split_ifs with h
    · have htarget : 2 * (fuel + 1) = 1 + (1 + 2 * fuel) := by omega
      rw [htarget]
      let idx : Fin (d.rowLen c) := ⟨k, h⟩
      refine (within_ask_unit (hCost := hCost) (fCost := fCost)
        (.inl (.mul (d.rowVal c idx) (v (d.rowCol c idx))) : LQ V N)
        (by simp [lFee, opFee])).bind (m := 1 + 2 * fuel) ?_
      intro term
      refine (within_ask_unit (hCost := hCost) (fCost := fCost)
        (.inl (.add acc term) : LQ V N) (by simp [lFee, opFee])).bind
        (m := 2 * fuel) ?_
      intro acc'
      simpa using ih (k + 1) acc'
    · exact (Method.within_pure acc _).mono (Nat.zero_le _)

private lemma primalCheckItem_within {V : Type} [Inhabited V] {N p q : ℕ}
    (d : SysData V N p q) (η : V) (r : Fin N → V) (v : Fin p → V) (c : Fin N)
    (hCost fCost : ℕ) :
    (primalCheckItem d η r v c).Within (lFee hCost fCost)
      (2 * d.rowLen c + (fCost + hCost + 5)) := by
  unfold primalCheckItem
  have htarget : 2 * d.rowLen c + (fCost + hCost + 5) =
      (2 * d.rowLen c) + (fCost + hCost + 5) := rfl
  rw [htarget]
  refine (rowMvLoop_within d v c hCost fCost (d.rowLen c) 0 default).bind
    (m := fCost + hCost + 5) ?_
  intro mv
  rw [show fCost + hCost + 5 =
      fCost + (hCost + 5) by omega]
  refine (Method.within_ask (R := LRet V N) (q := (Sum.inr (c, r c) : LQ V N))
    (lFee hCost fCost)).bind (m := hCost + 5) ?_
  intro fc
  rw [show hCost + 5 = hCost + 5 by rfl]
  refine (within_ask_H (N := N) (hCost := hCost) (fCost := fCost) (r c)).bind
    (m := 5) ?_
  intro hr
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.mul d.mu hr) : LQ V N) (by simp [lFee, opFee])).bind (m := 4) ?_
  intro muh
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.sub fc mv) : LQ V N) (by simp [lFee, opFee])).bind (m := 3) ?_
  intro diff
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.add diff muh) : LQ V N) (by simp [lFee, opFee])).bind (m := 2) ?_
  intro res
  refine (within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.abs res) : LQ V N) (by simp [lFee, opFee])).bind (m := 1) ?_
  intro ar
  exact within_ask_unit (hCost := hCost) (fCost := fCost)
    (.inl (.le ar η) : LQ V N) (by simp [lFee, opFee])

private lemma primalCheckLoop_within {V : Type} [Inhabited V] {N p q : ℕ}
    (d : SysData V N p q) (η : V) (r : Fin N → V) (v : Fin p → V)
    (hCost fCost : ℕ) :
    ∀ (fuel k : ℕ), k + fuel = N →
      (primalCheckLoop d η r v fuel k).Within (lFee hCost fCost)
        (∑ c : Fin N with k ≤ c.val, (2 * d.rowLen c + (fCost + hCost + 5))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hkN : k = N := by omega
    subst k
    have hsum : (∑ c : Fin N with N ≤ c.val, (2 * d.rowLen c + (fCost + hCost + 5))) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      simp at hc
      have := c.isLt
      omega
    simp only [primalCheckLoop]
    rw [hsum]
    exact Method.within_pure true _
  | succ fuel ih =>
    intro k hk
    have hlt : k < N := by omega
    let c0 : Fin N := ⟨k, hlt⟩
    have hk' : k + 1 + fuel = N := by omega
    have hsum := sum_fin_filter_ge_succ_nat
      (fun c : Fin N => 2 * d.rowLen c + (fCost + hCost + 5)) k hlt
    have htarget : (∑ c : Fin N with k ≤ c.val,
          (2 * d.rowLen c + (fCost + hCost + 5))) =
        (2 * d.rowLen c0 + (fCost + hCost + 5)) +
          ∑ c : Fin N with k + 1 ≤ c.val,
            (2 * d.rowLen c + (fCost + hCost + 5)) := by
      simpa [c0] using hsum
    simp only [primalCheckLoop]
    rw [dif_pos hlt]
    rw [htarget]
    refine (primalCheckItem_within d η r v c0 hCost fCost).bind
      (m := ∑ c : Fin N with k + 1 ≤ c.val,
        (2 * d.rowLen c + (fCost + hCost + 5))) ?_
    intro b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (Method.within_pure false _).mono (Nat.zero_le _)
    | true =>
      simp only [↓reduceIte]
      exact ih (k + 1) hk'

private lemma F_const_eq (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r : Fin S.N → ℝ) (c : Fin S.N) :
    S.F (fun _ => r c) c = S.F r c := by
  obtain ⟨hblk, hcoord, _⟩ := hd
  apply S.F_local (fun _ => r c) r c
  intro c' hc'
  have hc : c' = c := by
    have h := congrArg d.coord hc'
    simpa [hcoord] using h
  subst hc
  rfl

private lemma rowContrib_eq (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r : Fin S.N → ℝ) (c : Fin S.N) (j : Fin S.p) :
    (∑ idx : Fin (d.rowLen c),
      if d.rowCol c idx = j then d.rowVal c idx * r c else 0)
      = S.M c j * r c := by
  rcases hd with ⟨_, _, hrowInj, hrowSup, hrowVal, _⟩
  by_cases hM : S.M c j = 0
  · rw [hM, zero_mul]
    apply Finset.sum_eq_zero
    intro idx _
    by_cases hcol : d.rowCol c idx = j
    · rw [if_pos hcol, (hrowVal c idx).1, hcol, hM, zero_mul]
    · rw [if_neg hcol]
  · obtain ⟨idx0, hidx0⟩ := (hrowSup c j).mp hM
    rw [Finset.sum_eq_single idx0]
    · rw [if_pos hidx0, (hrowVal c idx0).1, hidx0]
    · intro idx _ hne
      have hcol : d.rowCol c idx ≠ j := by
        intro hcol
        apply hne
        apply hrowInj c
        rw [hcol, hidx0]
      rw [if_neg hcol]
    · intro hnot
      exact absurd (Finset.mem_univ idx0) hnot

private lemma rowWeighted_eq (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (w : Fin S.p → ℝ) (c : Fin S.N) :
    (∑ idx : Fin (d.rowLen c), d.rowVal c idx * w (d.rowCol c idx))
      = ∑ j : Fin S.p, S.M c j * w j := by
  rcases hd with ⟨_, _, hrowInj, hrowSup, hrowVal, _⟩
  let g : Fin S.p → ℝ := fun j => S.M c j * w j
  calc
    (∑ idx : Fin (d.rowLen c), d.rowVal c idx * w (d.rowCol c idx))
        = ∑ idx : Fin (d.rowLen c), g (d.rowCol c idx) := by
          apply Finset.sum_congr rfl
          intro idx _
          dsimp [g]
          rw [(hrowVal c idx).1]
    _ = ∑ j ∈ Finset.univ.image (d.rowCol c), g j := by
          exact (Finset.sum_image (s := Finset.univ) (f := g) (g := d.rowCol c)
            (fun x _ y _ hxy => hrowInj c hxy)).symm
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin S.p => S.M c j ≠ 0), g j := by
          congr 1
          ext j
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨idx, rfl⟩
            exact (hrowSup c (d.rowCol c idx)).mpr ⟨idx, rfl⟩
          · intro hne
            exact (hrowSup c j).mp hne
    _ = ∑ j : Fin S.p, g j := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : S.M c j = 0 <;> simp [g, h]

private lemma rowMTrLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r : Fin S.N → ℝ) (c : Fin S.N) :
    ∀ (fuel k : ℕ) (acc : Fin S.p → ℝ), k + fuel = d.rowLen c →
      ((rowMTrLoop d r c fuel k acc).link (exactL S)).Ensures
        (fun acc' => ∀ j : Fin S.p,
          acc' j = acc j + ∑ idx : Fin (d.rowLen c) with k ≤ idx.val,
            if d.rowCol c idx = j then d.rowVal c idx * r c else 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hk
    have hk0 : k = d.rowLen c := by omega
    simp only [rowMTrLoop, link_pure_ensures]
    intro j
    have hsum : (∑ idx : Fin (d.rowLen c) with k ≤ idx.val,
        if d.rowCol c idx = j then d.rowVal c idx * r c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      simp at hidx
      have := idx.isLt
      omega
    rw [hsum]
    ring
  | succ fuel ih =>
    intro k acc hk
    have hlt : k < d.rowLen c := by omega
    have hk' : k + 1 + fuel = d.rowLen c := by omega
    let idx : Fin (d.rowLen c) := ⟨k, hlt⟩
    let j0 : Fin S.p := d.rowCol c idx
    simp only [rowMTrLoop]
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    refine exactL_inl_of S (.mul (d.rowVal c idx) (r c)) _ ?_
    intro zTerm
    dsimp only [opRval]
    have hTerm : zTerm.val = d.rowVal c idx * r c := zTerm.property
    rw [hTerm]
    refine exactL_inl_of S (.add (acc j0) (d.rowVal c idx * r c)) _ ?_
    intro zS
    dsimp only [opRval]
    have hS : zS.val = acc j0 + d.rowVal c idx * r c := zS.property
    rw [hS]
    refine (ih (k + 1) (Function.update acc j0 (acc j0 + d.rowVal c idx * r c)) hk').weaken ?_
    intro acc' hacc'
    intro j
    rw [hacc' j]
    have hsum := sum_fin_filter_ge_succ_real
      (fun idx : Fin (d.rowLen c) =>
        if d.rowCol c idx = j then d.rowVal c idx * r c else 0) k hlt
    rw [hsum]
    dsimp only [j0]
    by_cases hcol : d.rowCol c ⟨k, hlt⟩ = j
    · rw [if_pos hcol]
      have hupd : Function.update acc (d.rowCol c ⟨k, hlt⟩)
          (acc (d.rowCol c ⟨k, hlt⟩) + d.rowVal c ⟨k, hlt⟩ * r c) j =
          acc j + d.rowVal c ⟨k, hlt⟩ * r c := by
        rw [← hcol]
        simp
      rw [hupd]
      ring
    · rw [if_neg hcol]
      have hne : j ≠ d.rowCol c ⟨k, hlt⟩ := fun h => hcol h.symm
      rw [Function.update_of_ne hne]
      ring

private lemma mtrRowsLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r : Fin S.N → ℝ) :
    ∀ (fuel k : ℕ) (acc : Fin S.p → ℝ), k + fuel = S.N →
      ((mtrRowsLoop d r fuel k acc).link (exactL S)).Ensures
        (fun acc' => ∀ j : Fin S.p, acc' j = acc j +
          ∑ c : Fin S.N with k ≤ c.val,
            (∑ idx : Fin (d.rowLen c),
              if d.rowCol c idx = j then d.rowVal c idx * r c else 0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hk
    have hkN : k = S.N := by omega
    simp only [mtrRowsLoop, link_pure_ensures]
    intro j
    have hsum : (∑ c : Fin S.N with k ≤ c.val,
        (∑ idx : Fin (d.rowLen c),
          if d.rowCol c idx = j then d.rowVal c idx * r c else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      simp at hc
      have := c.isLt
      omega
    rw [hsum]
    ring
  | succ fuel ih =>
    intro k acc hk
    have hlt : k < S.N := by omega
    have hk' : k + 1 + fuel = S.N := by omega
    let c0 : Fin S.N := ⟨k, hlt⟩
    simp only [mtrRowsLoop]
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    refine (rowMTrLoop_spec S d hd r c0 (d.rowLen c0) 0 acc (by omega)).weaken ?_
    intro acc' hrow
    refine (ih (k + 1) acc' hk').weaken ?_
    intro acc'' hacc''
    have hrow_all : ∀ j : Fin S.p, acc' j = acc j +
        ∑ idx : Fin (d.rowLen c0),
          if d.rowCol c0 idx = j then d.rowVal c0 idx * r c0 else 0 := by
      intro j
      rw [hrow j]
      congr 1
      rw [Finset.filter_true_of_mem]
      intro idx _
      exact Nat.zero_le _
    intro j
    rw [hacc'' j, hrow_all j]
    have hsum := sum_fin_filter_ge_succ_real
      (fun c : Fin S.N =>
        (∑ idx : Fin (d.rowLen c),
          if d.rowCol c idx = j then d.rowVal c idx * r c else 0)) k hlt
    rw [hsum]
    dsimp only [c0]
    ring

private lemma mtrRowsLoop_mtr (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r : Fin S.N → ℝ) :
    ((mtrRowsLoop d r S.N 0 (fun _ => (default : ℝ))).link (exactL S)).Ensures
      (fun mtr => ∀ j, mtr j = S.MT r j) := by
  refine (mtrRowsLoop_spec S d hd r S.N 0 (fun _ => (default : ℝ)) (by omega)).weaken ?_
  intro mtr hmtr j
  rw [hmtr j]
  have hfilt : (∑ c : Fin S.N with 0 ≤ c.val,
        (∑ idx : Fin (d.rowLen c),
          if d.rowCol c idx = j then d.rowVal c idx * r c else 0)) =
      ∑ c : Fin S.N, (∑ idx : Fin (d.rowLen c),
          if d.rowCol c idx = j then d.rowVal c idx * r c else 0) := by
    rw [Finset.filter_true_of_mem]
    intro c _
    exact Nat.zero_le _
  change (0 : ℝ) + (∑ c : Fin S.N with 0 ≤ c.val,
        (∑ idx : Fin (d.rowLen c),
          if d.rowCol c idx = j then d.rowVal c idx * r c else 0)) = S.MT r j
  rw [hfilt, zero_add]
  unfold SaddleSystem.MT
  apply Finset.sum_congr rfl
  intro c _
  rw [rowContrib_eq S d hd r c j]

private lemma priceCheckItem_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (η : ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (mtr : Fin S.p → ℝ)
    (hmtr : ∀ j, mtr j = S.MT r j) (j : Fin S.p) :
    ((priceCheckItem d η v mtr j).link (exactL S)).Ensures
      (fun b => b = true ↔ |S.priceResidual r v j| ≤ η) := by
  rcases hd with ⟨_, _, _, _, _, _, _, _, hg, _, _, hmu, _⟩
  unfold priceCheckItem
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.add (d.g j) (mtr j)) _ ?_
  intro zeg
  dsimp only [opRval]
  have heg : zeg.val = d.g j + mtr j := zeg.property
  rw [heg]
  refine exactL_inl_of S (.H (v j)) _ ?_
  intro zh
  dsimp only [opRval]
  have hh : zh.val = H (v j) := zh.property
  rw [hh]
  refine exactL_inl_of S (.mul d.mu (H (v j))) _ ?_
  intro zm
  dsimp only [opRval]
  have hmul : zm.val = d.mu * H (v j) := zm.property
  rw [hmul]
  refine exactL_inl_of S (.add (d.g j + mtr j) (d.mu * H (v j))) _ ?_
  intro zres
  dsimp only [opRval]
  have hres : zres.val = (d.g j + mtr j) + d.mu * H (v j) := zres.property
  rw [hres]
  refine exactL_inl_of S (.abs ((d.g j + mtr j) + d.mu * H (v j))) _ ?_
  intro zar
  dsimp only [opRval]
  have har : zar.val = |(d.g j + mtr j) + d.mu * H (v j)| := zar.property
  rw [har]
  refine exactL_inl_of S (.le |(d.g j + mtr j) + d.mu * H (v j)| η) _ ?_
  intro zle
  dsimp only [opRval]
  have hzle : zle.val = decide (|(d.g j + mtr j) + d.mu * H (v j)| ≤ η) :=
    zle.property
  change (zle.val = true ↔ |S.priceResidual r v j| ≤ η)
  rw [hzle, decide_eq_true_eq]
  have heq : (d.g j + mtr j) + d.mu * H (v j) = S.priceResidual r v j := by
    unfold SaddleSystem.priceResidual
    rw [hg j, hmu, hmtr j]
  rw [heq]

private lemma priceCheckLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (η : ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (mtr : Fin S.p → ℝ)
    (hmtr : ∀ j, mtr j = S.MT r j) :
    ∀ (fuel k : ℕ), k + fuel = S.p →
      ((priceCheckLoop d η v mtr fuel k).link (exactL S)).Ensures
        (fun b => b = true ↔ ∀ j : Fin S.p, k ≤ j.val →
          |S.priceResidual r v j| ≤ η) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hkp : k = S.p := by omega
    simp only [priceCheckLoop, link_pure_ensures]
    constructor
    · intro _ j hj
      have := j.isLt
      omega
    · intro _; trivial
  | succ fuel ih =>
    intro k hk
    have hlt : k < S.p := by omega
    have hk' : k + 1 + fuel = S.p := by omega
    simp only [priceCheckLoop]
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    refine (priceCheckItem_spec S d hd η r v mtr hmtr ⟨k, hlt⟩).weaken ?_
    intro b hb
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, link_pure_ensures]
      refine ⟨False.elim, ?_⟩
      intro hall
      have h := hb.mpr (hall ⟨k, hlt⟩ le_rfl)
      simpa using h
    | true =>
      have hA0 : |S.priceResidual r v ⟨k, hlt⟩| ≤ η := hb.mp rfl
      simp only [↓reduceIte]
      refine (ih (k + 1) hk').weaken ?_
      intro res hres
      rw [hres]
      constructor
      · intro hall j hj
        by_cases hgt : k + 1 ≤ j.val
        · exact hall j hgt
        · have hjval : j.val = k := by
            have := j.isLt
            omega
          have hjeq : j = ⟨k, hlt⟩ := Fin.ext hjval
          subst hjeq
          exact hA0
      · intro hall j hj
        exact hall j (by omega)

private lemma domainCheckLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r : Fin S.N → ℝ) :
    ∀ (fuel k : ℕ), k + fuel = S.N →
      ((domainCheckLoop d r fuel k).link (exactL S)).Ensures
        (fun b => b = true ↔ ∀ c : Fin S.N, k ≤ c.val → S.lo c < r c) := by
  rcases hd with ⟨_, _, _, _, _, _, _, _, _, _, hlo, _⟩
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hkN : k = S.N := by omega
    simp only [domainCheckLoop, link_pure_ensures]
    constructor
    · intro _ c hc
      have := c.isLt
      omega
    · intro _; trivial
  | succ fuel ih =>
    intro k hk
    have hlt : k < S.N := by omega
    have hk' : k + 1 + fuel = S.N := by omega
    let c0 : Fin S.N := ⟨k, hlt⟩
    simp only [domainCheckLoop]
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    refine exactL_inl_of S (.le (r c0) (d.lo c0)) _ ?_
    intro z
    dsimp only [opRval]
    have hz : z.val = decide (r c0 ≤ d.lo c0) := z.property
    by_cases hle : r c0 ≤ d.lo c0
    · have hzv : z.val = true := by
        rw [hz]
        exact decide_eq_true hle
      simp only [hzv, ↓reduceIte, link_pure_ensures, Bool.false_eq_true]
      refine ⟨False.elim, ?_⟩
      intro hall
      have hltc : S.lo c0 < r c0 := hall c0 le_rfl
      have hle' : r c0 ≤ S.lo c0 := by rwa [hlo c0] at hle
      linarith
    · have hzv : z.val = false := by
        rw [hz]
        exact decide_eq_false hle
      have hltc : S.lo c0 < r c0 := by
        have hdlt : d.lo c0 < r c0 := not_le.mp hle
        rwa [hlo c0] at hdlt
      simp only [hzv, Bool.false_eq_true, ↓reduceIte]
      refine (ih (k + 1) hk').weaken ?_
      intro res hres
      rw [hres]
      constructor
      · intro hall c hc
        by_cases hgt : k + 1 ≤ c.val
        · exact hall c hgt
        · have hcval : c.val = k := by
            have := c.isLt
            omega
          have hceq : c = c0 := Fin.ext hcval
          subst hceq
          exact hltc
      · intro hall c hc
        exact hall c (by omega)

private lemma rowMvLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (v : Fin S.p → ℝ) (c : Fin S.N) :
    ∀ (fuel k : ℕ) (acc : ℝ), k + fuel = d.rowLen c →
      ((rowMvLoop d v c fuel k acc).link (exactL S)).Ensures
        (fun res => res = acc + ∑ idx : Fin (d.rowLen c) with k ≤ idx.val,
          d.rowVal c idx * v (d.rowCol c idx)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hk
    have hk0 : k = d.rowLen c := by omega
    simp only [rowMvLoop, link_pure_ensures]
    have hsum : (∑ idx : Fin (d.rowLen c) with k ≤ idx.val,
        d.rowVal c idx * v (d.rowCol c idx)) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      simp at hidx
      have := idx.isLt
      omega
    rw [hsum]
    ring
  | succ fuel ih =>
    intro k acc hk
    have hlt : k < d.rowLen c := by omega
    have hk' : k + 1 + fuel = d.rowLen c := by omega
    let idx : Fin (d.rowLen c) := ⟨k, hlt⟩
    simp only [rowMvLoop]
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    refine exactL_inl_of S (.mul (d.rowVal c idx) (v (d.rowCol c idx))) _ ?_
    intro zTerm
    dsimp only [opRval]
    have hTerm : zTerm.val = d.rowVal c idx * v (d.rowCol c idx) := zTerm.property
    rw [hTerm]
    refine exactL_inl_of S (.add acc (d.rowVal c idx * v (d.rowCol c idx))) _ ?_
    intro zAcc
    dsimp only [opRval]
    have hAcc : zAcc.val = acc + d.rowVal c idx * v (d.rowCol c idx) := zAcc.property
    rw [hAcc]
    refine (ih (k + 1) (acc + d.rowVal c idx * v (d.rowCol c idx)) hk').weaken ?_
    intro res hres
    rw [hres]
    have hsum := sum_fin_filter_ge_succ_real
      (fun idx : Fin (d.rowLen c) => d.rowVal c idx * v (d.rowCol c idx)) k hlt
    rw [hsum]
    ring

private lemma primalCheckItem_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (η : ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N) :
    ((primalCheckItem d η r v c).link (exactL S)).Ensures
      (fun b => b = true ↔ |S.primalResidual r v c| ≤ η) := by
  have hd' := hd
  rcases hd' with ⟨_, _, _, _, _, _, _, _, hg, _, _, hmu, _⟩
  unfold primalCheckItem
  simp only [Method.link_bind, Method.ensures_bind]
  refine (rowMvLoop_spec S d v c (d.rowLen c) 0 (default : ℝ) (by omega)).weaken ?_
  intro mv hmv
  have hmv_eq : mv = S.Mv v c := by
    rw [hmv]
    have hfilt : (∑ idx : Fin (d.rowLen c) with 0 ≤ idx.val,
        d.rowVal c idx * v (d.rowCol c idx)) =
        ∑ idx : Fin (d.rowLen c), d.rowVal c idx * v (d.rowCol c idx) := by
      rw [Finset.filter_true_of_mem]
      intro idx _
      exact Nat.zero_le _
    change (0 : ℝ) + (∑ idx : Fin (d.rowLen c) with 0 ≤ idx.val,
        d.rowVal c idx * v (d.rowCol c idx)) = S.Mv v c
    rw [hfilt, zero_add]
    unfold SaddleSystem.Mv
    exact rowWeighted_eq S d hd v c
  rw [hmv_eq]
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine (exactL_inr_ensures S c (r c) _).mpr ?_
  intro fc hfc
  have hfc' : fc = S.F r c := hfc.trans (F_const_eq S d hd r c)
  rw [hfc']
  refine exactL_inl_of S (.H (r c)) _ ?_
  intro zh
  dsimp only [opRval]
  have hh : zh.val = H (r c) := zh.property
  rw [hh]
  refine exactL_inl_of S (.mul d.mu (H (r c))) _ ?_
  intro zm
  dsimp only [opRval]
  have hmul : zm.val = d.mu * H (r c) := zm.property
  rw [hmul]
  refine exactL_inl_of S (.sub (S.F r c) (S.Mv v c)) _ ?_
  intro zdiff
  dsimp only [opRval]
  have hdiff : zdiff.val = S.F r c - S.Mv v c := zdiff.property
  rw [hdiff]
  refine exactL_inl_of S (.add (S.F r c - S.Mv v c) (d.mu * H (r c))) _ ?_
  intro zres
  dsimp only [opRval]
  have hres : zres.val = (S.F r c - S.Mv v c) + d.mu * H (r c) := zres.property
  rw [hres]
  refine exactL_inl_of S (.abs ((S.F r c - S.Mv v c) + d.mu * H (r c))) _ ?_
  intro zar
  dsimp only [opRval]
  have har : zar.val = |(S.F r c - S.Mv v c) + d.mu * H (r c)| := zar.property
  rw [har]
  refine exactL_inl_of S (.le |(S.F r c - S.Mv v c) + d.mu * H (r c)| η) _ ?_
  intro zle
  dsimp only [opRval]
  have hzle : zle.val = decide (|(S.F r c - S.Mv v c) + d.mu * H (r c)| ≤ η) :=
    zle.property
  change (zle.val = true ↔ |S.primalResidual r v c| ≤ η)
  rw [hzle, decide_eq_true_eq]
  have heq : (S.F r c - S.Mv v c) + d.mu * H (r c) = S.primalResidual r v c := by
    unfold SaddleSystem.primalResidual
    rw [hmu]
  rw [heq]

private lemma primalCheckLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (η : ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∀ (fuel k : ℕ), k + fuel = S.N →
      ((primalCheckLoop d η r v fuel k).link (exactL S)).Ensures
        (fun b => b = true ↔ ∀ c : Fin S.N, k ≤ c.val →
          |S.primalResidual r v c| ≤ η) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hkN : k = S.N := by omega
    simp only [primalCheckLoop, link_pure_ensures]
    constructor
    · intro _ c hc
      have := c.isLt
      omega
    · intro _; trivial
  | succ fuel ih =>
    intro k hk
    have hlt : k < S.N := by omega
    have hk' : k + 1 + fuel = S.N := by omega
    simp only [primalCheckLoop]
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    refine (primalCheckItem_spec S d hd η r v ⟨k, hlt⟩).weaken ?_
    intro b hb
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, link_pure_ensures]
      refine ⟨False.elim, ?_⟩
      intro hall
      have h := hb.mpr (hall ⟨k, hlt⟩ le_rfl)
      simpa using h
    | true =>
      have hA0 : |S.primalResidual r v ⟨k, hlt⟩| ≤ η := hb.mp rfl
      simp only [↓reduceIte]
      refine (ih (k + 1) hk').weaken ?_
      intro res hres
      rw [hres]
      constructor
      · intro hall c hc
        by_cases hgt : k + 1 ≤ c.val
        · exact hall c hgt
        · have hcval : c.val = k := by
            have := c.isLt
            omega
          have hceq : c = ⟨k, hlt⟩ := Fin.ext hcval
          subst hceq
          exact hA0
      · intro hall c hc
        exact hall c (by omega)

theorem residualCheckM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (η : ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ((residualCheckM d η r v).link (exactL S)).Ensures
      (fun b => b = true ↔ ((∀ j, |S.priceResidual r v j| ≤ η) ∧
        (∀ c, |S.primalResidual r v c| ≤ η) ∧ S.Dom r)) := by
  unfold residualCheckM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine (mtrRowsLoop_mtr S d hd r).weaken ?_
  intro mtr hmtr
  refine (domainCheckLoop_spec S d hd r S.N 0 (by omega)).weaken ?_
  intro bd hbd
  cases bd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, link_pure_ensures]
    refine ⟨False.elim, ?_⟩
    intro hconj
    have h := hbd.mpr (fun c _ => hconj.2.2 c)
    simpa using h
  | true =>
    simp only [↓reduceIte]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    refine (priceCheckLoop_spec S d hd η r v mtr hmtr S.p 0 (by omega)).weaken ?_
    intro bp hbp
    cases bp with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, link_pure_ensures]
      refine ⟨False.elim, ?_⟩
      intro hconj
      have h := hbp.mpr (fun j _ => hconj.1 j)
      simpa using h
    | true =>
      simp only [↓reduceIte]
      simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
      refine (primalCheckLoop_spec S d hd η r v S.N 0 (by omega)).weaken ?_
      intro bc hbc
      cases bc with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, link_pure_ensures]
        refine ⟨False.elim, ?_⟩
        intro hconj
        have h := hbc.mpr (fun c _ => hconj.2.1 c)
        simpa using h
      | true =>
        simp only [↓reduceIte, link_pure_ensures]
        constructor
        · intro _
          exact ⟨fun j => hbp.mp rfl j (Nat.zero_le _),
            fun c => hbc.mp rfl c (Nat.zero_le _),
            fun c => hbd.mp rfl c (Nat.zero_le _)⟩
        · intro _; trivial

theorem residualCheckM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (η : V) (r : Fin N → V) (v : Fin p → V) (hCost fCost : ℕ) :
    (residualCheckM d η r v).Within (lFee hCost fCost)
      ((N + p + ∑ c, d.rowLen c + 1) * (2 * hCost + fCost + 20)) := by
  unfold residualCheckM
  have hmtr : (mtrRowsLoop d r N 0 (fun _ => default)).Within (lFee hCost fCost)
      (2 * ∑ c : Fin N, d.rowLen c) := by
    have h := mtrRowsLoop_within d r hCost fCost N 0 (fun _ => default) (by omega)
    have hfilt : (∑ c : Fin N with 0 ≤ c.val, d.rowLen c) =
        ∑ c : Fin N, d.rowLen c := by
      rw [Finset.filter_true_of_mem]
      intro c _
      exact Nat.zero_le _
    simpa [hfilt] using h
  have hdom : (domainCheckLoop d r N 0).Within (lFee hCost fCost) N := by
    simpa using domainCheckLoop_within d r hCost fCost N 0
  have hprice_all : ∀ mtr : Fin p → V,
      (priceCheckLoop d η v mtr p 0).Within (lFee hCost fCost) (p * (hCost + 5)) := by
    intro mtr
    simpa using priceCheckLoop_within d η v mtr hCost fCost p 0
  have hprimal : (primalCheckLoop d η r v N 0).Within (lFee hCost fCost)
      (∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5))) := by
    have h := primalCheckLoop_within d η r v hCost fCost N 0 (by omega)
    have hfilt : (∑ c : Fin N with 0 ≤ c.val,
        (2 * d.rowLen c + (fCost + hCost + 5))) =
        ∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5)) := by
      rw [Finset.filter_true_of_mem]
      intro c _
      exact Nat.zero_le _
    simpa [hfilt] using h
  -- compose the accounting
  have hinner : (primalCheckLoop d η r v N 0).Within (lFee hCost fCost)
      (∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5))) := hprimal
  -- Use within bind through the full let/if sequence
  have hbody : (do
      let mtr ← mtrRowsLoop d r N 0 (fun _ => default)
      let bd : Bool ← domainCheckLoop d r N 0
      if bd then do
        let bp : Bool ← priceCheckLoop d η v mtr p 0
        if bp then do
          let bc : Bool ← primalCheckLoop d η r v N 0
          if bc then pure true else pure false
        else pure false
      else pure false).Within (lFee hCost fCost)
      ((2 * ∑ c : Fin N, d.rowLen c) + (N + (p * (hCost + 5) +
        ∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5))))) := by
    refine hmtr.bind (m := N + (p * (hCost + 5) +
      ∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5)))) ?_
    intro mtr
    refine hdom.bind (m := p * (hCost + 5) +
      ∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5))) ?_
    intro bd
    cases bd with
    | false => exact (Method.within_pure false _).mono (Nat.zero_le _)
    | true =>
      simp only [↓reduceIte]
      refine (hprice_all mtr).bind (m := ∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5))) ?_
      intro bp
      cases bp with
      | false => exact (Method.within_pure false _).mono (Nat.zero_le _)
      | true =>
        simp only [↓reduceIte]
        refine hinner.bind (m := 0) ?_
        intro bc
        cases bc <;> exact Method.within_pure _ _
  have hbound : (2 * ∑ c : Fin N, d.rowLen c) + (N + (p * (hCost + 5) +
      ∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5)))) ≤
      (N + p + ∑ c : Fin N, d.rowLen c + 1) * (2 * hCost + fCost + 20) := by
    have hsum : (∑ c : Fin N, (2 * d.rowLen c + (fCost + hCost + 5))) =
        2 * (∑ c : Fin N, d.rowLen c) + N * (fCost + hCost + 5) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
    rw [hsum]
    have hC1 : 4 ≤ 2 * hCost + fCost + 20 := by omega
    have hC2 : fCost + hCost + 6 ≤ 2 * hCost + fCost + 20 := by omega
    have hC3 : hCost + 5 ≤ 2 * hCost + fCost + 20 := by omega
    have hC4 : 1 ≤ 2 * hCost + fCost + 20 := by omega
    nlinarith [Nat.zero_le N, Nat.zero_le p, Nat.zero_le (∑ c : Fin N, d.rowLen c),
      Nat.zero_le (2 * hCost + fCost + 20)]
  exact hbody.mono hbound

end BlockFlow.Impl
