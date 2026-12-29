import BlockFlow.Impl.Fair.TraceInverse

/-!
# Complete bit envelope of a directed routing call

The temporary progress row uses half-widths on the doubled grid.
The routing result only needs the original action grid and the
single denominator factor for averaging.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {r K : ℕ}

/-- Bounds on the sparse input, independent of capacity values. -/
structure Shape (rows : RowData n m L) (l r : ℕ) : Prop where
  vertices : ∀ i, (Buckets.row rows.vertices i).length ≤ 2 ^ l
  edges : ∀ i, (Buckets.row rows.edges i).length ≤ 2 ^ l
  members : ∀ i, (Buckets.row rows.members i).length ≤ r

theorem Cells.relax {f : Fin m → ℚ} (h : Cells D w f)
    (he : D ∣ E) (hv : w ≤ v) : Cells E v f :=
  fun i => ((h i).enlarge he).mono hv

-- Sketch: The inverses may have distinct denominators but all
-- are formed from sums on a single common grid.
theorem inverses (rows : RowData n m L) (hs : Shape rows l r)
    {b : Fin n → ℚ} {caps : Fin L → Fin m → ℚ}
    (hb : Cells D w b) (hc : ∀ i, Cells D w (caps i)) (hd : GridSize d D)
    (hw : inverseBits d l w ≤ W) :
    RatRun W (inversesM rows 0 1 3 b caps) (fun inv => ∀ i, RatWidth (inverseBits d l w) (inv i)) :=
  RatRun.gather (default_width (by unfold inverseBits; omega)) fun i =>
    inverse hb (hc i) hd _ _ (hs.vertices i) (hs.edges i) hw

theorem literal {A : Type} {x : ℚ} {g : ℚ → Method (OpRet ℚ) A} {P : A → Prop}
    (hx : RatWidth W x) (h : RatRun W (g x) P) :
    RatRun W (Method.ask (R := OpRet ℚ) (.const x) >>= g) P :=
  RatRun.atValue (ratWidthTrace_ask W (.const x) hx) x rfl h

def paramBits (d l w v : ℕ) := inverseBits (d+1) l (w+1) + (v+6)

def routeBits (d l w v r K : ℕ) :=
  paramBits d l w v + weightBits d l w (paramBits d l w v) r 1 K

-- Sketch: Charge the constants, form the rate, and bound the
-- progress row using doubled denominators. Apply the weight-loop
-- bound to the extended row system and original action box.
theorem routing (G : Digraph n m) (rows : RowData n m L) (S : Vector Bool n)
    (hs : Shape (rows.extend G S) l r)
    {b : Fin n → ℚ} {u : BoxData ℚ m} {c : Fin m → ℚ} {η : ℚ}
    (hb : Cells D w b) (hu : Box D w u) (hc : Cells D w c) (he : RatWidth v η)
    (hd : GridSize d D) (hn : n ≤ 2 ^ l) (hm : m ≤ 2 ^ l) (hk : K ≤ 2 ^ l)
    (hw : routeBits d l w v r K ≤ W) :
    RatRun W (routingM G rows K b u c S η)
      (fun y => ∀ f, y = some (.inr f) → Cells (D * Grid.rounds K) w f) := by
  unfold routeBits at hw
  have hW : paramBits d l w v ≤ W := by omega
  have hi : inverseBits (d+1) l (w+1) ≤ W := (Nat.le_add_right _ _).trans hW
  have h6 : v+6 ≤ W := (Nat.le_add_left _ _).trans hW
  have hcst : ∀ x : ℚ, RatWidth 6 x → RatWidth W x :=
    fun _ hx => hx.mono (by omega)
  have h36 : RatWidth 6 36 := by unfold RatWidth; decide
  unfold routingM
  refine literal (hcst 0 (by unfold RatWidth; decide)) ?_
  refine literal (hcst 1 (by unfold RatWidth; decide)) ?_
  refine literal (hcst 2 (by unfold RatWidth; decide)) ?_
  refine literal (hcst 3 (by unfold RatWidth; decide)) ?_
  refine literal (hcst 36 h36) ?_
  have hρ : RatWidth (v+6) (η / 36) := by
    rw [div_eq_mul_inv]
    exact he.mul_tight h36.inv
  have hp : OpWidth W (.div η 36) := ⟨he.mono (by omega), hcst _ h36⟩
  refine (RatRun.ask hp rfl hρ).bind fun ρ hr => ?_
  refine (width hu hd (W := W) (by unfold inverseBits at hi; omega)).bind fun half hh => ?_
  let ext := rows.extend G S
  let caps : Fin (L+1) → Fin m → ℚ := Fin.cases half (fun _ : Fin L => c)
  have hcaps : ∀ i, Cells (D * 2) (w+1) (caps i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hh
    | succ => exact hc.relax (dvd_mul_right _ _) (Nat.le_succ _)
  have hd' := hd.mul (show GridSize 1 2 by constructor <;> decide)
  refine (inverses ext hs (hb.relax (dvd_mul_right _ _) (Nat.le_succ _)) hcaps hd' hi).bind
    fun inv hinv => ?_
  have hr' := hr.mono (show v+6 ≤ paramBits d l w v from Nat.le_add_left _ _)
  have hi' : ∀ i, RatWidth (paramBits d l w v) (inv i) :=
    fun i => (hinv i).mono (Nat.le_add_right _ _)
  refine (solve G ext ext.members hu hb hr' hi' hd hn hm hs.members hs.vertices hk
    ((Nat.le_add_left _ _).trans hw)).bind fun out hout => ?_
  exact RatRun.pure (by simpa using hout)

end BlockFlow.Impl.Fair.Trace
