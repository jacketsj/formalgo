import BlockFlow.Word.Program.CircuitCodec.Stream
import BlockFlow.Word.Program.CircuitCodec.StoreOps
import BlockFlow.Applications.Circuit.DegreeBound

/-!
# WP6: Pass 6 exactness, localized `CircuitBlocks`, and `CoreProvider CircInput CircuitStore`

Proves:
1. Localized `CircuitBlocks` and `Exit.BlockView` in ascending `WordSpec.member` order.
2. Exactness of Pass 6 (`gateStep` fold) on `CircInput` whenever `d.degree ≤ tapeLen`:
   recovers `maxDeg = d.degree` and `CircuitStore.Encodes store (circBlocks x) W₀`.
3. All polynomial size/scale/metric/encoding bounds assembling `CoreProvider CircInput CircuitStore`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CircFront

open Engine Engine.Library Engine.FixedGrid Engine.Coordinates
open MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval

/-! ## 1. Localized circuits in ascending `WordSpec.member` order -/

section Localize

variable {J K : ℕ} (block : Fin J → Fin K)

def blockWidth (B : Fin K) : ℕ := (members block B).card

def localRank (B : Fin K) (j : Fin J) (hj : block j = B) : Fin (blockWidth block B) :=
  ⟨countBefore block j.val B, by
    subst hj
    exact rankOf_lt block j⟩

theorem member_localRank (B : Fin K) (j : Fin J) (hj : block j = B) :
    member block B (localRank block B j hj) = j := by
  subst hj
  exact member_countBefore block j

def locGate (B : Fin K) {n : ℕ} (g : Circuit.Gate J n)
    (hg : g.Supported {j | block j = B}) : Circuit.Gate (blockWidth block B) n :=
  match g with
  | .input j => .input (localRank block B j hg)
  | .constant a ha => .constant a ha
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .div i j => .div i j

def locDAG (B : Fin K) : {n : ℕ} → (dag : Circuit.DAG J n) →
    dag.Supported {j | block j = B} → Circuit.DAG (blockWidth block B) n
  | _, .empty, _ => .empty
  | _, .snoc dag g, h => .snoc (locDAG B dag h.1) (locGate block B g h.2)

theorem locDAG_degrees (B : Fin K) : ∀ {n : ℕ} (dag : Circuit.DAG J n)
    (h : dag.Supported {j | block j = B}),
    (locDAG block B dag h).degrees = dag.degrees
  | _, .empty, _ => rfl
  | _, .snoc dag g, h => by
    simp only [locDAG, Circuit.DAG.degrees]
    rw [locDAG_degrees B dag h.1]
    congr 1
    cases g <;> rfl

theorem locGate_eval (B : Fin K) {n : ℕ} (g : Circuit.Gate J n)
    (hg : g.Supported {j | block j = B}) (z : Fin J → ℝ) (v : Vector ℝ n) :
    (locGate block B g hg).eval (fun t => z (member block B t)) v = g.eval z v := by
  cases g with
  | input j =>
    change z (member block B (localRank block B j hg)) = z j
    rw [member_localRank]
  | constant _ _ => rfl
  | add _ _ => rfl
  | mul _ _ => rfl
  | div _ _ => rfl

theorem locDAG_values (B : Fin K) : ∀ {n : ℕ} (dag : Circuit.DAG J n)
    (h : dag.Supported {j | block j = B}) (z : Fin J → ℝ),
    (locDAG block B dag h).values (fun t => z (member block B t)) = dag.values z
  | _, .empty, _, _ => rfl
  | _, .snoc dag g, h, z => by
    simp only [locDAG, Circuit.DAG.values]
    rw [locDAG_values B dag h.1 z, locGate_eval]

theorem locDAG_defined (B : Fin K) : ∀ {n : ℕ} (dag : Circuit.DAG J n)
    (h : dag.Supported {j | block j = B}) (z : Fin J → ℝ),
    (locDAG block B dag h).Defined (fun t => z (member block B t)) ↔ dag.Defined z
  | _, .empty, _, _ => Iff.rfl
  | _, .snoc dag g, h, z => by
    simp only [locDAG, Circuit.DAG.Defined]
    rw [locDAG_defined B dag h.1 z, locDAG_values]
    cases g <;> rfl

def locCircuit (B : Fin K) (c : Circuit.BlockCost block B) : Circuit (blockWidth block B) :=
  ⟨c.circuit.size, locDAG block B c.circuit.dag c.support, c.circuit.out⟩

theorem locCircuit_cost (B : Fin K) (c : Circuit.BlockCost block B) (z : Fin J → ℝ) :
    (locCircuit block B c).cost (fun t => z (member block B t)) = c.circuit.cost z := by
  unfold locCircuit Circuit.cost
  simp only [locDAG_values]

theorem locCircuit_safe (B : Fin K) (c : Circuit.BlockCost block B) :
    (locCircuit block B c).SafeAtZero := by
  unfold locCircuit Circuit.SafeAtZero
  exact (locDAG_defined block B c.circuit.dag c.support (fun _ => 0)).mpr c.safe

end Localize

/-- The `CircuitBlocks` of a valid `CircInput`, localized in ascending `WordSpec.member` order. -/
def circBlocks (x : CircInput) : CircuitBlocks where
  K := x.1.K
  width := blockWidth x.1.block
  circuit B := locCircuit x.1.block B (x.1.cost B)
  safe B := locCircuit_safe x.1.block B (x.1.cost B)
  Q := max x.1.size x.1.degree
  one_le := (le_max_left 1 _).trans (le_max_right x.1.size _)
  size_le B :=
    (Finset.le_sup (f := fun B' : Fin x.1.K => (x.1.cost B').circuit.size)
      (Finset.mem_univ B)).trans (le_max_left _ _)
  degree_le B i := by
    have hdeg := locDAG_degrees x.1.block B (x.1.cost B).circuit.dag (x.1.cost B).support
    change (locDAG x.1.block B (x.1.cost B).circuit.dag (x.1.cost B).support).degrees[i.val] ≤ _
    rw [hdeg]
    exact (x.2.gates B i).trans (le_max_right _ _)

/-- `Exit.BlockView` tying `x.1.problem x.2.toShape` to `(circBlocks x).family`. -/
noncomputable def circBlockView (x : CircInput) :
    Exit.BlockView (x.1.problem x.2.toShape) (circBlocks x).family where
  count := rfl
  member B := member x.1.block B
  injective B := ((members x.1.block B).orderEmbOfFin rfl).injective
  covers B j := by
    change x.1.block j = B ↔ ∃ k, member x.1.block B k = j
    constructor
    · intro hj
      exact ⟨localRank x.1.block B j hj, member_localRank x.1.block B j hj⟩
    · rintro ⟨k, rfl⟩
      have hmem : member x.1.block B k ∈ members x.1.block B :=
        Finset.orderEmbOfFin_mem (members x.1.block B) rfl k
      exact (Finset.mem_filter.mp hmem).2
  cost B z := (locCircuit_cost x.1.block B (x.1.cost B) z).symm

/-! ## 2. Exactness of Pass 6 (`gateStep` fold) -/

/-- Exact base width `W₀` covering all grid constants `num / U` with `num ≤ U^2`. -/
def circW₀ (U : ℕ) : ℕ := 2 * Nat.clog 2 U + 1

theorem gridConst_fits {U num : ℕ} (hU : 1 ≤ U) (hnum : num ≤ U ^ 2) :
    SignedRatio.Fits ((num, 0), U) (circW₀ U) := by
  have hUle : U ≤ 2 ^ Nat.clog 2 U := Nat.le_pow_clog (by decide) U
  have hU2 : U ^ 2 ≤ 2 ^ (2 * Nat.clog 2 U) := by
    calc
      U ^ 2 ≤ (2 ^ Nat.clog 2 U) ^ 2 := Nat.pow_le_pow_left hUle 2
      _ = 2 ^ (2 * Nat.clog 2 U) := by rw [← pow_mul, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · change num + 0 ≤ 2 ^ (2 * Nat.clog 2 U + 1)
    exact (by omega : num + 0 ≤ U ^ 2).trans
      (hU2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · change U ≤ 2 ^ (2 * Nat.clog 2 U + 1)
    exact hUle.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem zeroRatio_fits (W : ℕ) : SignedRatio.Fits ((0, 0), 1) W :=
  ⟨by simp [magnitude], Nat.one_le_two_pow⟩

theorem read_gateRow_of_dag {J U n : ℕ} (dag : Circuit.DAG J n) (i : ℕ) (hi : i < n) :
    ∀ k < 3, read ((gateRows U dag).flatMap (fun r => r.length :: r)) (4 * i + k + 1) =
      read ((gateRows U dag)[i]'(by rw [gateRows_length]; exact hi)) k := by
  intro k hk
  have hflat := read_flatMap_const (gateRows U dag) (fun r => r.length :: r) 4
    (fun r hr => by simp [gateRows_row_len U _ r hr])
    (by rw [gateRows_length]; exact hi) (show k + 1 < 4 by omega)
  simpa [Coordinates.read, Nat.add_assoc] using hflat

/-- One gate step on a `DAG` prefix of size `m` (`m < n`): characterizes the exact row written
and the exact degree stored at `off + m`. -/
theorem gateStep_dag {J K U : ℕ} (hU : 1 ≤ U) (block : Fin J → Fin K) (B : Fin K)
    (env : GateEnv) (pos off sz out : ℕ) (cap : ℕ)
    (hK : B.val < env.1.2.2.2.1)
    (hUenv : env.1.2.2.1 = U)
    (hcap_eq : env.1.2.1 = cap)
    (hdirB : read env.2.2 B.val = (off, sz, out))
    (hranks : ∀ j : Fin J, read env.2.1 j.val = countBefore block j.val (block j)) :
    ∀ {n : ℕ} (dag : Circuit.DAG J n) (hsz : n ≤ sz)
      (hsup : dag.Supported {j | block j = B})
      (hconst : GridConstants U dag)
      (hdeg_cap : ∀ i : Fin n, dag.degrees[i.val] ≤ cap)
      (hstream : ∀ (i : ℕ) (hi : i < n) (k : ℕ), k < 3 →
        read env.1.1 (pos + 3 + 4 * i + (k + 1)) =
          read ((gateRows U dag)[i]'(by rw [gateRows_length]; exact hi)) k)
      (maxDeg0 : ℕ) (rows0 : List Rational.RatRow) (degs0 : List ℕ)
      (hrows_len : off + sz ≤ rows0.length)
      (hdegs_len : off + sz ≤ degs0.length),
      let res := (List.range n).foldl (gateStep env)
        ((B.val, 0, pos, maxDeg0), rows0, degs0)
      res.1.1 = B.val ∧
      res.1.2.1 = n ∧
      res.1.2.2.1 = pos ∧
      res.1.2.2.2 = (if hout : out < n then max maxDeg0 (dag.degrees[out]'hout) else maxDeg0) ∧
      res.2.1.length = rows0.length ∧
      res.2.2.length = degs0.length ∧
      (∀ t, t < off ∨ off + n ≤ t → read res.2.1 t = read rows0 t) ∧
      (∀ t, t < off ∨ off + n ≤ t → read res.2.2 t = read degs0 t) ∧
      (∀ i (hi : i < n), read res.2.2 (off + i) = dag.degrees[i]) ∧
      Rational.RowsRep (circW₀ U) (locDAG block B dag hsup) ((res.2.1.drop off).take n) := by
  intro n dag
  induction dag with
  | empty =>
    intro _ _ _ _ _ maxDeg0 rows0 degs0 _ _
    refine ⟨rfl, rfl, rfl, by simp, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ hi => by omega, by simp; exact .nil⟩
  | @snoc n dag g ih =>
    intro hsz hsup hconst hdeg_cap hstream maxDeg0 rows0 degs0 hrows_len hdegs_len
    have hdeg_prev : ∀ i : Fin n, dag.degrees[i.val] ≤ cap := fun i => by
      have h := hdeg_cap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simpa [Circuit.DAG.degrees] using h
    have hstream_prev : ∀ (i : ℕ) (hi : i < n) (k : ℕ), k < 3 →
        read env.1.1 (pos + 3 + 4 * i + (k + 1)) =
          read ((gateRows U dag)[i]'(by rw [gateRows_length]; exact hi)) k := by
      intro i hi k hk
      rw [hstream i (Nat.lt_succ_of_lt hi) k hk]
      simp only [gateRows]
      rw [List.getElem_append_left (by rw [gateRows_length]; exact hi)]
    obtain ⟨hB, hi_eq, hpos, hmd, hrl, hdl, hro_out, hdo_out, hdegs_prev, hrows_prev⟩ :=
      ih (Nat.le_of_succ_le hsz) hsup.1 hconst.1 hdeg_prev hstream_prev
        maxDeg0 rows0 degs0 hrows_len hdegs_len
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range n).foldl (gateStep env) ((B.val, 0, pos, maxDeg0), rows0, degs0)
    have hlt_sz : n < sz := hsz
    have hstream_last : ∀ k < 3, read env.1.1 (pos + 3 + 4 * n + (k + 1)) =
        read (gateRow U g) k := by
      intro k hk
      rw [hstream n (Nat.lt_succ_self n) k hk]
      have hlen : (gateRows U dag).length = n := gateRows_length U dag
      simp [gateRows, List.getElem_append_right hlen.le, hlen]
    have h0 := hstream_last 0 (by omega)
    have h1 := hstream_last 1 (by omega)
    have h2 := hstream_last 2 (by omega)
    have hdeg_last : g.degree dag.degrees ≤ cap := by
      have h := hdeg_cap ⟨n, Nat.lt_succ_self n⟩
      simpa [Circuit.DAG.degrees] using h
    unfold gateStep
    dsimp only
    rw [hB, if_pos hK, hdirB, hi_eq, if_pos hlt_sz, hpos, h0, h1, h2, hUenv, hcap_eq]
    have hdg_eq : (if read (gateRow U g) 0 = 0 ∨ read (gateRow U g) 0 = 1 then 1
        else if read (gateRow U g) 0 = 2 then
          max (read st.2.2 (off + read (gateRow U g) 1))
            (read st.2.2 (off + read (gateRow U g) 2))
        else min cap (read st.2.2 (off + read (gateRow U g) 1) +
          read st.2.2 (off + read (gateRow U g) 2))) = g.degree dag.degrees := by
      cases g with
      | input j => simp [gateRow, Coordinates.read, Circuit.Gate.degree]
      | constant a ha => simp [gateRow, Coordinates.read, Circuit.Gate.degree]
      | add i j =>
        have hr0 : read (gateRow U (.add i j : Circuit.Gate J n)) 0 = 2 := rfl
        have hr1 : read (gateRow U (.add i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : read (gateRow U (.add i j : Circuit.Gate J n)) 2 = j.val := rfl
        rw [hr0, hr1, hr2, hdegs_prev i.val i.isLt, hdegs_prev j.val j.isLt]
        simp [Circuit.Gate.degree]
      | mul i j =>
        have hr0 : read (gateRow U (.mul i j : Circuit.Gate J n)) 0 = 3 := rfl
        have hr1 : read (gateRow U (.mul i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : read (gateRow U (.mul i j : Circuit.Gate J n)) 2 = j.val := rfl
        rw [hr0, hr1, hr2, hdegs_prev i.val i.isLt, hdegs_prev j.val j.isLt]
        simp only [Circuit.Gate.degree] at hdeg_last
        simp [Circuit.Gate.degree, min_eq_right hdeg_last]
      | div i j =>
        have hr0 : read (gateRow U (.div i j : Circuit.Gate J n)) 0 = 4 := rfl
        have hr1 : read (gateRow U (.div i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : read (gateRow U (.div i j : Circuit.Gate J n)) 2 = j.val := rfl
        rw [hr0, hr1, hr2, hdegs_prev i.val i.isLt, hdegs_prev j.val j.isLt]
        simp only [Circuit.Gate.degree] at hdeg_last
        simp [Circuit.Gate.degree, min_eq_right hdeg_last]
    set rowWritten : Rational.RatRow :=
      if read (gateRow U g) 0 = 0 then (0, read env.2.1 (read (gateRow U g) 1), 0, ((0, 0), 1))
      else if read (gateRow U g) 0 = 1 then (1, 0, 0, ((read (gateRow U g) 1, 0), U))
      else (read (gateRow U g) 0, read (gateRow U g) 1, read (gateRow U g) 2, ((0, 0), 1))
    have hgateRep : Rational.GateRep (circW₀ U) (locGate block B g hsup.2) rowWritten := by
      cases g with
      | input j =>
        have hr0 : read (gateRow U (.input j : Circuit.Gate J n)) 0 = 0 := rfl
        have hr1 : read (gateRow U (.input j : Circuit.Gate J n)) 1 = j.val := rfl
        have hj : block j = B := hsup.2
        simp [rowWritten, hr0, hr1, locGate, Rational.GateRep, zeroRatio_fits, hranks,
          localRank, hj]
      | constant a ha =>
        obtain ⟨num, hnum_le, rfl⟩ := hconst.2
        have hUpos : (0 : ℝ) < U := by exact_mod_cast hU
        have hfloor : ⌊((num : ℝ) / U) * U⌋₊ = num := by
          rw [div_mul_cancel₀ _ hUpos.ne', Nat.floor_natCast]
        have hr0 : read (gateRow U (.constant ((num : ℝ) / U) ha : Circuit.Gate J n)) 0 = 1 := rfl
        have hr1 : read (gateRow U (.constant ((num : ℝ) / U) ha : Circuit.Gate J n)) 1 = num := by
          change ⌊((num : ℝ) / U) * U⌋₊ = num; exact hfloor
        simp [rowWritten, hr0, hr1, locGate, Rational.GateRep, gridConst_fits hU hnum_le,
          SignedRatio.model, Engine.FixedGrid.raw]
      | add i j =>
        have hr0 : read (gateRow U (.add i j : Circuit.Gate J n)) 0 = 2 := rfl
        have hr1 : read (gateRow U (.add i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : read (gateRow U (.add i j : Circuit.Gate J n)) 2 = j.val := rfl
        simp [rowWritten, hr0, hr1, hr2, locGate, Rational.GateRep, zeroRatio_fits]
      | mul i j =>
        have hr0 : read (gateRow U (.mul i j : Circuit.Gate J n)) 0 = 3 := rfl
        have hr1 : read (gateRow U (.mul i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : read (gateRow U (.mul i j : Circuit.Gate J n)) 2 = j.val := rfl
        simp [rowWritten, hr0, hr1, hr2, locGate, Rational.GateRep, zeroRatio_fits]
      | div i j =>
        have hr0 : read (gateRow U (.div i j : Circuit.Gate J n)) 0 = 4 := rfl
        have hr1 : read (gateRow U (.div i j : Circuit.Gate J n)) 1 = i.val := rfl
        have hr2 : read (gateRow U (.div i j : Circuit.Gate J n)) 2 = j.val := rfl
        simp [rowWritten, hr0, hr1, hr2, locGate, Rational.GateRep, zeroRatio_fits]
    have hoff_lt_r : off + n < st.2.1.length := by rw [hrl]; omega
    have hoff_lt_d : off + n < st.2.2.length := by rw [hdl]; omega
    refine ⟨rfl, rfl, rfl, ?_, by simp [hrl], by simp [hdl], ?_, ?_, ?_, ?_⟩
    · rw [hdg_eq, hmd]
      by_cases hno : n = out
      · subst hno
        rw [if_pos rfl, dif_neg (Nat.lt_irrefl _), dif_pos (Nat.lt_succ_self _)]
        simp [Circuit.DAG.degrees]
      · rw [if_neg hno]
        by_cases hlt : out < n
        · rw [dif_pos hlt, dif_pos (Nat.lt_succ_of_lt hlt)]
          simp [Circuit.DAG.degrees, hlt]
        · have hge : ¬ out < n + 1 := by omega
          rw [dif_neg hlt, dif_neg hge]
    · intro t ht
      have hne : off + n ≠ t := by omega
      rw [← hro_out t (by omega)]
      by_cases htl : t < st.2.1.length
      · rw [read_eq_getElem _ (by simp [htl]), List.getElem_set_ne hne, read_eq_getElem _ htl]
      · unfold Coordinates.read
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · intro t ht
      have hne : off + n ≠ t := by omega
      rw [← hdo_out t (by omega)]
      by_cases htl : t < st.2.2.length
      · rw [read_eq_getElem _ (by simp [htl]), List.getElem_set_ne hne, read_eq_getElem _ htl]
      · unfold Coordinates.read
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hne : off + n ≠ off + i := by omega
        have hi_lt : off + i < st.2.2.length := by rw [hdl]; omega
        rw [read_eq_getElem _ (by simp [hi_lt]), List.getElem_set_ne hne]
        simpa [Circuit.DAG.degrees, hlt, read_eq_getElem _ hi_lt] using hdegs_prev i hlt
      · rw [read_eq_getElem _ (by simp [hoff_lt_d]), List.getElem_set_self, hdg_eq]
        simp [Circuit.DAG.degrees]
    · have htake : ((st.2.1.set (off + n) rowWritten).drop off).take (n + 1) =
          (st.2.1.drop off).take n ++ [rowWritten] := by
        apply List.ext_getElem
        · simp [hrl]; omega
        · intro i hi1 hi2
          have hi : i < n + 1 := by
            simp only [List.length_take, List.length_drop, List.length_set] at hi1
            omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hne : off + n ≠ off + i := by omega
            have hlt_len : i < ((st.2.1.drop off).take n).length := by
              simp [hrl]; omega
            rw [List.getElem_append_left hlt_len]
            simp [List.getElem_set_ne hne]
          · have hlen_l : ((st.2.1.drop off).take i).length = i := by
              simp [hrl]; omega
            rw [List.getElem_append_right (by omega : ((st.2.1.drop off).take i).length ≤ i)]
            simp [hlen_l]
      rw [htake]
      exact .snoc hrows_prev hgateRep

/-- Full Pass 6 exactness over all `K` blocks of a valid `CircInput` when `d.degree ≤ tapeLen`. -/
theorem gateFold_exact (x : CircInput) (tapeLen : ℕ) (htape : x.1.degree ≤ tapeLen) :
    let d := x.1
    let z := parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)
    let blocks := (List.range d.J).map (blockEntry z)
    let ranks := ((List.range d.J).foldl (rankStep (d.J, blocks))
      (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2
    let dirRes := (List.range d.K).foldl (dirStep z)
      ((circuitPos0 z.2, 0, 0), (List.range d.K).map (zeroDirEntry d.K))
    let tot := dirRes.1.2.1
    let dir := dirRes.2
    let rows0 := (List.range tot).map (zeroRowEntry tot)
    let degs0 := (List.range tot).map (zeroNatEntry tot)
    let env : GateEnv := ((z.1.1, hdrTape z.2 + 1, hdrU z.2, hdrK z.2, tot + hdrK z.2), ranks, dir)
    let res := (List.range (tot + d.K)).foldl (gateStep env)
      ((0, 0, circuitPos0 z.2, 1), rows0, degs0)
    res.1.2.2.2 = d.degree ∧
    res.2.1.length = blockOffset d d.K ∧
    CircuitStore.Encodes (max d.size d.degree, dir, res.2.1) (circBlocks x) (circW₀ d.U) := by
  intro d z blocks ranks dirRes tot dir rows0 degs0 env
  have hz : z = ((Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen),
      ((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta), tapeLen)) := parseHdr_exact d tapeLen
  have hblocks : blocks = List.ofFn fun j : Fin d.J => (d.block j).val := by
    apply List.ext_getElem
    · simp [blocks, hz]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      have hb := blockEntry_exact d tapeLen ⟨i, hi2⟩
      simpa [blocks, z, hi2] using hb
  have hrank_all := rankFold_exact d.block
  have hranks : ∀ j : Fin d.J, read ranks j.val = countBefore d.block j.val (d.block j) := by
    have hr := hrank_all.2.2
    simpa only [ranks, hblocks, hz, hdrJ, hdrK] using hr
  have hdir_all := dirFold_exact d tapeLen
  have htot : tot = blockOffset d d.K := hdir_all.2.1
  have hdir_len : dir.length = d.K := hdir_all.2.2.2.1
  have hdir_at : ∀ B : Fin d.K, read dir B.val =
      (blockOffset d B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val) := hdir_all.2.2.2.2
  have hU1 : 1 ≤ d.U := le_trans x.2.net.eps_pos x.2.net.eps_le
  have hfold_b : ∀ b ≤ d.K,
      let st := (List.range (blockOffset d b + b)).foldl (gateStep env)
        ((0, 0, circuitPos0 z.2, 1), rows0, degs0)
      st.1.1 = b ∧
      st.1.2.1 = 0 ∧
      st.1.2.2.1 = blockPos d b ∧
      st.1.2.2.2 = max 1 ((Finset.univ.filter fun B : Fin d.K => B.val < b).sup
        (fun B => (d.cost B).circuit.formalDegree)) ∧
      st.2.1.length = blockOffset d d.K ∧
      st.2.2.length = blockOffset d d.K ∧
      ∀ B : Fin d.K, B.val < b →
        Rational.RowsRep (circW₀ d.U) ((circBlocks x).circuit B).dag
          ((st.2.1.drop (blockOffset d B.val)).take (d.cost B).circuit.size) := by
    intro b hb
    induction b with
    | zero =>
      rw [blockOffset_zero, Nat.add_zero, List.range_zero, List.foldl_nil]
      refine ⟨rfl, rfl, ?_, by simp, by simp [rows0, htot], by simp [degs0, htot],
        fun B hB => by omega⟩
      rw [hz]; unfold circuitPos0 blockPos blockOffset hdrM hdrN hdrJ; simp
    | succ b ih =>
      obtain ⟨hB, hi0, hpos, hmd, hrl, hdl, hprev⟩ := ih (Nat.le_of_succ_le hb)
      set B0 : Fin d.K := ⟨b, hb⟩
      set sz := (d.cost B0).circuit.size
      set off := blockOffset d b
      have hstep_split : blockOffset d (b + 1) + (b + 1) =
          (blockOffset d b + b) + sz + 1 := by
        rw [blockOffset_succ d hb]; dsimp only [sz, B0]; omega
      rw [hstep_split, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.range_add, List.foldl_append]
      set st0 := (List.range (blockOffset d b + b)).foldl (gateStep env)
        ((0, 0, circuitPos0 z.2, 1), rows0, degs0)
      have hfold_shift : ∀ (L : List ℕ) (init : GateSt),
          (L.map (fun t => blockOffset d b + b + t)).foldl (gateStep env) init =
          L.foldl (gateStep env) init := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons a L ihL => intro init; exact ihL (gateStep env init a)
      rw [hfold_shift]
      have hst0_eq : st0 = ((B0.val, 0, blockPos d b, st0.1.2.2.2), st0.2.1, st0.2.2) := by
        rcases st0 with ⟨⟨s1, s2, s3, s4⟩, s5, s6⟩
        dsimp only at hB hi0 hpos ⊢
        subst hB hi0 hpos
        rfl
      have hK_lt : B0.val < env.1.2.2.2.1 := by
        change b < hdrK z.2; rw [hz]; exact hb
      have hU_eq : env.1.2.2.1 = d.U := by change hdrU z.2 = d.U; rw [hz]; rfl
      have hcap_eq : env.1.2.1 = tapeLen + 1 := by change hdrTape z.2 + 1 = _; rw [hz]; rfl
      have hoff_sz : off + sz ≤ blockOffset d d.K := by
        have h1 : off + sz = blockOffset d (b + 1) := (blockOffset_succ d hb).symm
        rw [h1]
        have hmono : ∀ m1 m2, m1 ≤ m2 → blockOffset d m1 ≤ blockOffset d m2 := by
          intro m1 m2 hm
          unfold blockOffset
          have : List.range m2 = List.range m1 ++
              (List.range (m2 - m1)).map (fun t => m1 + t) := by
            rw [← List.range_add, Nat.add_sub_of_le hm]
          rw [this, List.map_append, List.sum_append]
          omega
        exact hmono (b + 1) d.K hb
      have hstream_B0 : ∀ (i : ℕ) (hi : i < sz) (k : ℕ), k < 3 →
          read env.1.1 (blockPos d b + 3 + 4 * i + (k + 1)) =
            read ((gateRows d.U (d.cost B0).circuit.dag)[i]'(by rw [gateRows_length]; exact hi)) k := by
        intro i hi k hk
        have henv1 : env.1.1 = Formalgo.Code.encode (Value := ℕ) d.sections := by
          change z.1.1 = _; rw [hz]
        rw [henv1]
        have hoff_lt : 3 + 4 * i + (k + 1) < (circTableEnc d B0).length := by
          rw [circTableEnc_len]; dsimp only [sz] at hi; omega
        have hread := read_circTable d B0 (3 + 4 * i + (k + 1)) hoff_lt
        have hidx : blockPos d B0.val + (3 + 4 * i + (k + 1)) =
            blockPos d b + 3 + 4 * i + (k + 1) := by dsimp only [B0]; omega
        rw [← hidx, hread]
        unfold circTableEnc
        have h3 : read ((1 + (d.cost B0).circuit.size) :: 1 :: (d.cost B0).circuit.out.val ::
            (gateRows d.U (d.cost B0).circuit.dag).flatMap (fun r => r.length :: r))
            (3 + 4 * i + (k + 1)) =
          read ((gateRows d.U (d.cost B0).circuit.dag).flatMap (fun r => r.length :: r))
            (4 * i + (k + 1)) := by
          have hsub : 3 + 4 * i + (k + 1) = (4 * i + (k + 1)) + 3 := by omega
          rw [hsub]
          rfl
        rw [h3]
        have hfl := read_flatMap_const (gateRows d.U (d.cost B0).circuit.dag)
          (fun r => r.length :: r) 4
          (fun r hr => by simp [gateRows_row_len d.U _ r hr])
          (by rw [gateRows_length]; exact hi) (show k + 1 < 4 by omega)
        simpa [Coordinates.read] using hfl
      rw [hst0_eq]
      have hdag := gateStep_dag hU1 d.block B0 env (blockPos d b) off sz
        (d.cost B0).circuit.out.val (tapeLen + 1) hK_lt hU_eq hcap_eq (hdir_at B0) hranks
        (d.cost B0).circuit.dag le_rfl (d.cost B0).support (x.2.constants B0)
        (fun i => (x.2.gates B0 i).trans (by omega)) hstream_B0 st0.1.2.2.2 st0.2.1 st0.2.2
        (by rw [hrl]; exact hoff_sz) (by rw [hdl]; exact hoff_sz)
      obtain ⟨hB1, hi1, hpos1, hmd1, hrl1, hdl1, hro_out, _, _, hrows_B0⟩ := hdag
      set st1 := (List.range sz).foldl (gateStep env)
        ((B0.val, 0, blockPos d b, st0.1.2.2.2), st0.2.1, st0.2.2)
      -- Now execute the final advancing step (`i = sz`)
      have hstep_end : gateStep env st1 (blockOffset d b + b + sz) =
          ((b + 1, 0, blockPos d (b + 1), st1.1.2.2.2), st1.2.1, st1.2.2) := by
        unfold gateStep
        dsimp only
        rw [hB1, if_pos hK_lt, hdir_at B0, hi1, if_neg (Nat.lt_irrefl _), hpos1]
        have hp_next : blockPos d b + 3 + 4 * sz = blockPos d (b + 1) := by
          unfold blockPos; rw [blockOffset_succ d hb]; dsimp only [sz, B0]; omega
        rw [hp_next]
      rw [hstep_end]
      refine ⟨rfl, rfl, rfl, ?_, by rw [hrl1, hrl], by rw [hdl1, hdl], fun B hB_lt => ?_⟩
      · rw [hmd1, dif_pos (d.cost B0).circuit.out.isLt, hmd]
        have hset : (Finset.univ.filter fun B : Fin d.K => B.val < b + 1) =
            insert B0 (Finset.univ.filter fun B : Fin d.K => B.val < b) := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self b
            · exact Nat.lt_succ_of_lt hlt
        rw [hset, Finset.sup_insert]
        change max (max 1 _) (d.cost B0).circuit.formalDegree =
          max 1 (max (d.cost B0).circuit.formalDegree _)
        omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hB_lt with hlt | heq
        · have hprevB := hprev B hlt
          have hdisj : blockOffset d B.val + (d.cost B).circuit.size ≤ off := by
            have h1 : blockOffset d B.val + (d.cost B).circuit.size =
                blockOffset d (B.val + 1) := (blockOffset_succ d B.isLt).symm
            rw [h1]
            have hmono : ∀ m1 m2, m1 ≤ m2 → blockOffset d m1 ≤ blockOffset d m2 := by
              intro m1 m2 hm
              unfold blockOffset
              have : List.range m2 = List.range m1 ++
                  (List.range (m2 - m1)).map (fun t => m1 + t) := by
                rw [← List.range_add, Nat.add_sub_of_le hm]
              rw [this, List.map_append, List.sum_append]
              omega
            exact hmono (B.val + 1) b hlt
          have heq_slice : (st1.2.1.drop (blockOffset d B.val)).take (d.cost B).circuit.size =
              (st0.2.1.drop (blockOffset d B.val)).take (d.cost B).circuit.size := by
            apply List.ext_getElem
            · simp [hrl1, hrl]
            · intro i hi1 hi2
              have hi_sz : i < (d.cost B).circuit.size := by
                simp only [List.length_take] at hi1; omega
              have hlt1 : blockOffset d B.val + i < st1.2.1.length := by
                rw [hrl1, hrl]; omega
              have hlt0 : blockOffset d B.val + i < st0.2.1.length := by
                rw [hrl]; omega
              have hr := hro_out (blockOffset d B.val + i) (Or.inl (by omega))
              rw [read_eq_getElem _ hlt1, read_eq_getElem _ hlt0] at hr
              simpa [List.getElem_take, List.getElem_drop] using hr
          rw [heq_slice]
          exact hprevB
        · have hB0 : B = B0 := Fin.ext heq
          subst hB0
          exact hrows_B0
  obtain ⟨_, _, _, hdeg_eq, hrows_len, _, hrows_all⟩ := hfold_b d.K le_rfl
  have hdeg_final : max 1 ((Finset.univ.filter fun B : Fin d.K => B.val < d.K).sup
      (fun B => (d.cost B).circuit.formalDegree)) = d.degree := by
    unfold CircData.degree
    congr 2
    ext B; simp
  rw [hdeg_final] at hdeg_eq
  have htot_eq : tot + d.K = blockOffset d d.K + d.K := by rw [htot]
  rw [htot_eq]
  refine ⟨hdeg_eq, hrows_len, ?_⟩
  refine ⟨rfl, hdir_len, fun B => ⟨blockOffset d B.val, ?_, ?_⟩⟩
  · have h := hdir_at B
    simpa [Coordinates.read, circBlocks, locCircuit] using h
  · exact hrows_all B B.isLt

/-! ## 3. Exactness of `frontOut` and polynomial bounds for `CoreProvider` -/

/-- The `CoreInstance CircuitStore` corresponding to `x : CircInput`. -/
noncomputable def circCoreInstance (E_A : ℕ) (x : CircInput) : CoreInstance CircuitStore where
  net := x.1.toNetData
  valid := x.2.net
  J := x.1.J
  K := x.1.K
  group := x.1.group
  onto := x.2.onto
  coeff := x.1.coeff
  coeff_pos := x.2.coeff_pos
  coeff_le := x.2.coeff_le
  block := x.1.block
  cost B := (x.1.cost B).circuit.cost
  cost_local B _ _ hxy := (x.1.cost B).local_cost hxy
  cost_nonneg B _ hx := (x.1.cost B).nonneg hx
  cost_convex B := (x.1.cost B).convex
  cost_continuous B := (x.1.cost B).continuous
  Lnum := 2 * x.1.degree
  Lden := 1
  Lden_pos := Nat.one_pos
  L_one_le := by have : 1 ≤ x.1.degree := le_max_left _ _; omega
  Lden_le := by
    have hU : 1 ≤ x.1.U := le_trans x.2.net.eps_pos x.2.net.eps_le
    nlinarith
  smooth := by
    have hdeg1 : (1 : ℝ) ≤ x.1.degree := by exact_mod_cast (le_max_left 1 _ : 1 ≤ x.1.degree)
    refine ⟨by simp; linarith, fun B => ?_⟩
    simp only [Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_ofNat]
    have hdB : ((x.1.cost B).circuit.formalDegree : ℝ) ≤ x.1.degree := by
      exact_mod_cast (Finset.le_sup (f := fun B' : Fin x.1.K => (x.1.cost B').circuit.formalDegree)
        (Finset.mem_univ B)).trans (le_max_right 1 _)
    exact (x.1.cost B).curvature.mono (by linarith)
  start_cost := x.2.start_cost
  family := (circBlocks x).family
  view := circBlockView x
  view_asc B := rfl
  store := (frontOut (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), x.1.degree)).2
  κ := 512 * ((circBlocks x).Q : ℝ) ^ 4
  W₀ := circW₀ x.1.U
  Tbase := x.1.size + blockArity x.1.block + 1
  queryWork := fun W b => E_A * (x.1.size + blockArity x.1.block + 1) *
    (b + W + Nat.clog 2 (circBlocks x).Q + 1)
  queryExp := circuitExponent (circBlocks x).Q

private theorem frontOut_eq_parts (d : CircData) (tapeLen : ℕ) :
    let z := parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)
    let edges := (List.range d.m).map (edgeEntry (z.1.1, d.n, d.m))
    let demands := (List.range d.n).map (demandEntry z)
    let blocks := (List.range d.J).map (blockEntry z)
    let rankRes := (List.range d.J).foldl (rankStep (d.J, blocks))
      (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))
    let dirRes := (List.range d.K).foldl (dirStep z)
      ((circuitPos0 z.2, 0, 0), (List.range d.K).map (zeroDirEntry d.K))
    let tot := dirRes.1.2.1
    let maxSize := dirRes.1.2.2
    let dir := dirRes.2
    let rows0 := (List.range tot).map (zeroRowEntry tot)
    let degs0 := (List.range tot).map (zeroNatEntry tot)
    let env : GateEnv := ((z.1.1, hdrTape z.2 + 1, d.U, d.K, tot + d.K), rankRes.2.2, dir)
    let gateRes := (List.range (tot + d.K)).foldl (gateStep env)
      ((0, 0, circuitPos0 z.2, 1), rows0, degs0)
    let maxDeg := gateRes.1.2.2.2
    let N := 2 + d.n + d.m + d.K + d.U + maxSize
    let Rpub := 2 * max N maxDeg
    frontOut (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen) =
      ((((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta)),
        (2 * maxDeg, 1),
        (Rpub, rankRes.1, maxSize + rankRes.1 + 1),
        edges, demands, blocks),
       (max maxSize maxDeg, dir, gateRes.2.1)) := by
  have hhdr := parseHdr_exact d tapeLen
  set z := parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)
  have hN : hdrN z.2 = d.n := by rw [show z = _ from hhdr]; rfl
  have hM : hdrM z.2 = d.m := by rw [show z = _ from hhdr]; rfl
  have hJ : hdrJ z.2 = d.J := by rw [show z = _ from hhdr]; rfl
  have hK : hdrK z.2 = d.K := by rw [show z = _ from hhdr]; rfl
  have hU : hdrU z.2 = d.U := by rw [show z = _ from hhdr]; rfl
  have hE : hdrEps z.2 = d.eps := by rw [show z = _ from hhdr]; rfl
  have hD : hdrDelta z.2 = d.delta := by rw [show z = _ from hhdr]; rfl
  unfold frontOut
  dsimp only
  simp only [show parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen) = z from rfl,
    hN, hM, hJ, hK, hU, hE, hD]

private theorem gateFold_rows_indep (env1 env2 : GateEnv)
    (h1 : env1.1.1 = env2.1.1) (h2 : env1.1.2.2 = env2.1.2.2) (h3 : env1.2 = env2.2)
    (k : ℕ) (st1 st2 : GateSt)
    (hB : st1.1.1 = st2.1.1) (hi : st1.1.2.1 = st2.1.2.1)
    (hp : st1.1.2.2.1 = st2.1.2.2.1) (hr : st1.2.1 = st2.2.1) :
    let r1 := (List.range k).foldl (gateStep env1) st1
    let r2 := (List.range k).foldl (gateStep env2) st2
    r1.1.1 = r2.1.1 ∧ r1.1.2.1 = r2.1.2.1 ∧ r1.1.2.2.1 = r2.1.2.2.1 ∧ r1.2.1 = r2.2.1 := by
  induction k with
  | zero => exact ⟨hB, hi, hp, hr⟩
  | succ k ih =>
    obtain ⟨hBk, hik, hpk, hrk⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set r1 := (List.range k).foldl (gateStep env1) st1
    set r2 := (List.range k).foldl (gateStep env2) st2
    unfold gateStep
    dsimp only
    have hKeq : env1.1.2.2.2.1 = env2.1.2.2.2.1 := congrArg (fun p => p.2.1) h2
    have hUeq : env1.1.2.2.1 = env2.1.2.2.1 := congrArg (fun p => p.1) h2
    have hrkeq : env1.2.1 = env2.2.1 := congrArg Prod.fst h3
    have hdreq : env1.2.2 = env2.2.2 := congrArg Prod.snd h3
    rw [hBk, hik, hpk, hrk, hKeq, h1, hUeq, hrkeq, hdreq]
    by_cases hc1 : r2.1.1 < env2.1.2.2.2.1
    · simp only [if_pos hc1]
      by_cases hc2 : r2.1.2.1 < (read env2.2.2 r2.1.1).2.1
      · simp only [if_pos hc2]; simp
      · simp only [if_neg hc2]; simp
    · simp only [if_neg hc1]; simp [hBk, hik, hpk, hrk]

theorem frontOut_exact (E_A : ℕ) (x : CircInput) (tapeLen : ℕ) (htape : x.1.degree ≤ tapeLen) :
    frontOut (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) =
      ((circCoreInstance E_A x).toParsed (PublicInput.R x), (circCoreInstance E_A x).store) := by
  set d := x.1
  have hgate := gateFold_exact x tapeLen htape
  have hgate0 := gateFold_exact x d.degree le_rfl
  have hhdr := parseHdr_exact d tapeLen
  have hhdr0 := parseHdr_exact d d.degree
  have hdir := dirFold_exact d tapeLen
  have hdir0 := dirFold_exact d d.degree
  have hblocks_eq : ∀ tl, (List.range d.J).map
      (blockEntry (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tl))) =
      List.ofFn fun j : Fin d.J => (d.block j).val := fun tl => by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      have hb := blockEntry_exact d tl ⟨i, hi2⟩
      simpa [hi2] using hb
  have hrank := rankFold_exact d.block
  have hedges : (List.range d.m).map
      (edgeEntry (Formalgo.Code.encode (Value := ℕ) d.sections, d.n, d.m)) =
      List.ofFn fun e : Fin d.m =>
        (((d.tail e).val, (d.head e).val),
         (((d.lower e).toNat, (-d.lower e).toNat),
          ((d.upper e).toNat, (-d.upper e).toNat),
          ((d.start e).toNat, (-d.start e).toNat)),
         (d.group e).val, d.coeff e) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      simpa [hi2] using edgeEntry_exact d ⟨i, hi2⟩
  have hdemands : (List.range d.n).map
      (demandEntry (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen))) =
      List.ofFn fun v : Fin d.n => ((d.demand v).toNat, (-d.demand v).toNat) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      simpa [hi2] using demandEntry_exact d tapeLen ⟨i, hi2⟩
  change frontOut (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen) =
    ((circCoreInstance E_A x).toParsed (PublicInput.R x),
     (frontOut (Formalgo.Code.encode (Value := ℕ) d.sections, d.degree)).2)
  rw [frontOut_eq_parts d tapeLen, frontOut_eq_parts d d.degree]
  dsimp only
  set z1 := parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)
  set z0 := parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, d.degree)
  have hK1 : hdrK z1.2 = d.K := by rw [show z1 = _ from hhdr]; rfl
  have hK0 : hdrK z0.2 = d.K := by rw [show z0 = _ from hhdr0]; rfl
  have hU1 : hdrU z1.2 = d.U := by rw [show z1 = _ from hhdr]; rfl
  have hU0 : hdrU z0.2 = d.U := by rw [show z0 = _ from hhdr0]; rfl
  have hs1 : z1.1.1 = Formalgo.Code.encode (Value := ℕ) d.sections := by
    rw [show z1 = _ from hhdr]
  have hs0 : z0.1.1 = Formalgo.Code.encode (Value := ℕ) d.sections := by
    rw [show z0 = _ from hhdr0]
  have hp1 : circuitPos0 z1.2 = circuitPos0 z0.2 := by
    rw [show z1 = _ from hhdr, show z0 = _ from hhdr0]; rfl
  set dir1 := (List.range d.K).foldl (dirStep z1)
    ((circuitPos0 z1.2, 0, 0), (List.range d.K).map (zeroDirEntry d.K))
  set dir0 := (List.range d.K).foldl (dirStep z0)
    ((circuitPos0 z0.2, 0, 0), (List.range d.K).map (zeroDirEntry d.K))
  have hdir_eq : dir1 = dir0 := by
    dsimp only [dir1, dir0]
    rw [show z1 = _ from hhdr, show z0 = _ from hhdr0]
    unfold dirStep circuitPos0 hdrM hdrN hdrJ
    rfl
  have hsz1 : dir1.1.2.2 = d.size := hdir.2.2.1
  have hsz0 : dir0.1.2.2 = d.size := hdir0.2.2.1
  have htot_eq : dir1.1.2.1 = dir0.1.2.1 := congrArg (fun p => p.1.2.1) hdir_eq
  have hdeg1 : ((List.range (dir1.1.2.1 + d.K)).foldl
      (gateStep ((z1.1.1, hdrTape z1.2 + 1, d.U, d.K, dir1.1.2.1 + d.K),
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z1)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2,
        dir1.2))
      ((0, 0, circuitPos0 z1.2, 1), (List.range dir1.1.2.1).map (zeroRowEntry dir1.1.2.1),
       (List.range dir1.1.2.1).map (zeroNatEntry dir1.1.2.1))).1.2.2.2 = d.degree := by
    have h := hgate.1
    rw [show parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen) = z1 from rfl] at h
    rw [hU1, hK1] at h
    exact h
  have hdeg0 : ((List.range (dir0.1.2.1 + d.K)).foldl
      (gateStep ((z0.1.1, hdrTape z0.2 + 1, d.U, d.K, dir0.1.2.1 + d.K),
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z0)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2,
        dir0.2))
      ((0, 0, circuitPos0 z0.2, 1), (List.range dir0.1.2.1).map (zeroRowEntry dir0.1.2.1),
       (List.range dir0.1.2.1).map (zeroNatEntry dir0.1.2.1))).1.2.2.2 = d.degree := by
    have h := hgate0.1
    rw [show parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, d.degree) = z0 from rfl] at h
    rw [hU0, hK0] at h
    exact h
  have hrows_eq : ((List.range (dir1.1.2.1 + d.K)).foldl
      (gateStep ((z1.1.1, hdrTape z1.2 + 1, d.U, d.K, dir1.1.2.1 + d.K),
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z1)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2,
        dir1.2))
      ((0, 0, circuitPos0 z1.2, 1), (List.range dir1.1.2.1).map (zeroRowEntry dir1.1.2.1),
       (List.range dir1.1.2.1).map (zeroNatEntry dir1.1.2.1))).2.1 =
    ((List.range (dir0.1.2.1 + d.K)).foldl
      (gateStep ((z0.1.1, hdrTape z0.2 + 1, d.U, d.K, dir0.1.2.1 + d.K),
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z0)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2,
        dir0.2))
      ((0, 0, circuitPos0 z0.2, 1), (List.range dir0.1.2.1).map (zeroRowEntry dir0.1.2.1),
       (List.range dir0.1.2.1).map (zeroNatEntry dir0.1.2.1))).2.1 := by
    have hrk_eq :
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z1)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2 =
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z0)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2 := by
      rw [hblocks_eq tapeLen, hblocks_eq d.degree]
    have hdir2 : dir1.2 = dir0.2 := congrArg Prod.snd hdir_eq
    have hres := gateFold_rows_indep
      ((z1.1.1, hdrTape z1.2 + 1, d.U, d.K, dir1.1.2.1 + d.K),
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z1)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2,
        dir1.2)
      ((z0.1.1, hdrTape z0.2 + 1, d.U, d.K, dir0.1.2.1 + d.K),
        ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z0)))
          (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).2.2,
        dir0.2)
      (by rw [hs1, hs0])
      (by simp only [htot_eq])
      (Prod.ext hrk_eq hdir2)
      (dir0.1.2.1 + d.K)
      ((0, 0, circuitPos0 z1.2, 1), (List.range dir1.1.2.1).map (zeroRowEntry dir1.1.2.1),
       (List.range dir1.1.2.1).map (zeroNatEntry dir1.1.2.1))
      ((0, 0, circuitPos0 z0.2, 1), (List.range dir0.1.2.1).map (zeroRowEntry dir0.1.2.1),
       (List.range dir0.1.2.1).map (zeroNatEntry dir0.1.2.1))
      rfl rfl hp1 (by rw [htot_eq])
    rw [htot_eq]
    exact hres.2.2.2
  have harity : ((List.range d.J).foldl (rankStep (d.J, (List.range d.J).map (blockEntry z1)))
      (1, (List.range d.K).map (zeroNatEntry d.K), (List.range d.J).map (zeroNatEntry d.J))).1 =
      blockArity d.block := by
    rw [hblocks_eq tapeLen]; exact hrank.1
  have hdir2 : dir1.2 = dir0.2 := congrArg Prod.snd hdir_eq
  refine Prod.ext ?_ ?_
  · rw [hsz1, hdeg1, harity, hs1, hedges, hdemands, hblocks_eq tapeLen]
    rfl
  · rw [hsz1, hsz0, hdeg1, hdeg0, hrows_eq, hdir2]

/-! ## 4. Polynomial encoding, store, and size bounds for `CircInput` -/

theorem circ_encode_len (x : CircInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      40 * (PublicInput.size x + 1) := by
  set d := x.1
  change (Formalgo.Code.encode (Value := ℕ) d.sections).length ≤ _
  rw [circStream_split, List.length_append, prefixEnc_len]
  have hcirc_len : (secCircEnc d).length = 3 * d.K + 4 * blockOffset d d.K := by
    unfold secCircEnc
    have h := blockEnc_prefix_len d d.K le_rfl
    simpa [List.take_of_length_le] using h
  rw [hcirc_len]
  have hoff := blockOffset_le_mul d d.K le_rfl
  have hJ : d.J ≤ d.m := by
    have := Fintype.card_le_of_surjective d.group x.2.onto
    simpa using this
  have hsz : d.n + d.m + d.J + d.K + d.K * d.size + 1 ≤ 2 * PublicInput.size x + 1 := by
    change _ ≤ 2 * solverSize d.n d.m d.K (blockArity d.block)
      (d.size + blockArity d.block + 1) d.degree d.U d.eps + 1
    unfold solverSize
    have hk : 1 ≤ blockArity d.block := le_max_left _ _
    have hdeg : 1 ≤ d.degree := le_max_left _ _
    have hsq : 1 ≤ Nat.sqrt (d.U / d.eps) + 1 := Nat.succ_pos _
    have h1 : 1 ≤ blockArity d.block ^ 2 *
        (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) :=
      Nat.mul_pos (Nat.one_le_pow _ _ hk) (by omega)
    have hm_le : d.m ≤ d.m * blockArity d.block ^ 2 *
        (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ h1
    have hK_le : d.K + d.K * d.size ≤ d.K * (1 + (d.size + blockArity d.block + 1)) := by
      have : d.K + d.K * d.size = d.K * (1 + d.size) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    have hmul : (d.n + d.m * blockArity d.block ^ 2 *
          (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
          d.K * (1 + (d.size + blockArity d.block + 1)) + 1) ≤
        (d.n + d.m * blockArity d.block ^ 2 *
          (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
          d.K * (1 + (d.size + blockArity d.block + 1)) + 1) * d.degree *
          (Nat.sqrt (d.U / d.eps) + 1) := by
      rw [Nat.mul_assoc _ d.degree]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hdeg hsq)
    omega
  omega

theorem circ_encode_metric (x : CircInput) :
    inputMetric (PublicInput.encode x) ≤ 40 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  set d := x.1
  set M := 40 * (PublicInput.R x + PublicInput.size x + 2) ^ 2
  have hR : 2 * (2 + d.n + d.m + d.K + d.U + d.size) ≤ PublicInput.R x := by
    change 2 * d.N ≤ 2 * max d.N d.degree
    exact Nat.mul_le_mul_left 2 (le_max_left _ _)
  have hJ : d.J ≤ d.m := by
    have := Fintype.card_le_of_surjective d.group x.2.onto; simpa using this
  have hU_le : d.U ≤ PublicInput.R x := by omega
  have hU2_le : d.U ^ 2 ≤ M := by
    have h1 : d.U ^ 2 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    dsimp only [M]; omega
  have hlen : (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤ M := by
    have h1 := circ_encode_len x
    have h2 : PublicInput.size x + 1 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
      nlinarith
    dsimp only [M]; omega
  have hfold : ∀ (ws : List ℕ) (a : ℕ), a ≤ M → (∀ w ∈ ws, w ≤ M) → ws.foldr max a ≤ M := by
    intro ws a ha hw
    induction ws with
    | nil => exact ha
    | cons w ws ih =>
      simp only [List.foldr_cons]
      exact max_le (hw w List.mem_cons_self)
        (ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)))
  unfold inputMetric
  apply hfold _ _ hlen
  intro w hw
  change w ∈ Formalgo.Code.encode (Value := ℕ) d.sections at hw
  rw [circStream_eq] at hw
  have hR_le_M : PublicInput.R x + 10 ≤ M := by
    have hsq : PublicInput.R x + 4 ≤ (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
      have : (PublicInput.R x + PublicInput.size x + 2) ^ 2 =
          (PublicInput.R x + PublicInput.size x) ^ 2 +
            4 * (PublicInput.R x + PublicInput.size x) + 4 := by ring
      omega
    dsimp only [M]; omega
  have hsmall : ∀ z : ℤ, d.Small z → z.toNat ≤ M ∧ (-z).toNat ≤ M := fun z hz => by
    have h1 : z.toNat ≤ z.natAbs := by omega
    have h2 : (-z).toNat ≤ z.natAbs := by omega
    have h3 : z.natAbs ≤ d.U ^ 2 := hz
    exact ⟨h1.trans (h3.trans hU2_le), h2.trans (h3.trans hU2_le)⟩
  simp only [List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | ((((((hw | hw) | hw) | hw) | hw) | hw) | hw)
  · omega
  · simp only [sec0Enc, List.mem_cons, List.not_mem_nil, or_false] at hw
    have heps : d.eps ≤ d.U := x.2.net.eps_le
    have hdel : d.delta ≤ d.U := x.2.net.delta_le
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [sec1Enc, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | ⟨r, hr, hwr⟩
    · omega
    · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr
      simp only [NetData.edgeRow, NetData.signed, List.length_cons, List.length_nil,
        List.mem_cons, List.cons_append, List.nil_append, List.not_mem_nil, or_false] at hwr
      have hl := hsmall (d.lower e) (x.2.net.lower_small e)
      have hu := hsmall (d.upper e) (x.2.net.upper_small e)
      have hs := hsmall (d.start e) (x.2.net.start_small e)
      have ht := (d.tail e).isLt
      have hh := (d.head e).isLt
      rcases hwr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [sec2Enc, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | ⟨r, hr, hwr⟩
    · omega
    · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
      simp only [NetData.signed, List.length_cons, List.length_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwr
      have hd := hsmall (d.demand v) (x.2.net.demand_small v)
      rcases hwr with rfl | rfl | rfl <;> omega
  · simp only [sec3Enc, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  · simp only [sec4Enc, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | ⟨r, hr, hwr⟩
    · omega
    · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr
      simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false] at hwr
      have hg := (d.group e).isLt
      have hc : d.coeff e ≤ d.U ^ 2 := x.2.coeff_le e
      rcases hwr with rfl | rfl | rfl <;> omega
  · simp only [sec5Enc, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | ⟨r, hr, hwr⟩
    · omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwr
      have hb := (d.block j).isLt
      rcases hwr with rfl | rfl <;> (try simp; omega)
  · unfold secCircEnc at hw
    rw [List.mem_flatten] at hw
    obtain ⟨tbl, htbl, hwt⟩ := hw
    obtain ⟨B, rfl⟩ := List.mem_ofFn.mp htbl
    have hszB : (d.cost B).circuit.size ≤ d.size :=
      Finset.le_sup (f := fun B' : Fin d.K => (d.cost B').circuit.size) (Finset.mem_univ B)
    have houtB : (d.cost B).circuit.out.val < (d.cost B).circuit.size := (d.cost B).circuit.out.isLt
    simp only [circTableEnc, List.mem_cons, List.mem_flatMap] at hwt
    rcases hwt with rfl | rfl | rfl | ⟨r, hr, hwr⟩
    · omega
    · omega
    · omega
    · have hdag_mem : ∀ {n : ℕ} (dag : Circuit.DAG d.J n), n ≤ d.size →
          GridConstants d.U dag →
          ∀ row ∈ gateRows d.U dag, ∀ v ∈ row.length :: row, v ≤ M := by
        intro n dag
        induction dag with
        | empty => intro _ _ _ hr; simp [gateRows] at hr
        | @snoc n dag g ih =>
          intro hn hc row hr v hv
          simp only [gateRows, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · exact ih (Nat.le_of_succ_le hn) hc.1 row hr v hv
          · simp only [List.mem_cons] at hv
            rcases hv with rfl | hv
            · rw [gateRow_len]; omega
            · cases g with
              | input j =>
                simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hv
                have := j.isLt
                rcases hv with rfl | rfl | rfl <;> omega
              | constant a ha =>
                obtain ⟨num, hnum, rfl⟩ := hc.2
                have hUpos : (0 : ℝ) < d.U := x.2.net.U_pos
                have hfl : ⌊((num : ℝ) / d.U) * d.U⌋₊ = num := by
                  rw [div_mul_cancel₀ _ hUpos.ne', Nat.floor_natCast]
                simp only [gateRow, hfl, List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl <;> omega
              | add i j =>
                simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hv
                have := i.isLt; have := j.isLt
                rcases hv with rfl | rfl | rfl <;> omega
              | mul i j =>
                simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hv
                have := i.isLt; have := j.isLt
                rcases hv with rfl | rfl | rfl <;> omega
              | div i j =>
                simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hv
                have := i.isLt; have := j.isLt
                rcases hv with rfl | rfl | rfl <;> omega
      exact hdag_mem (d.cost B).circuit.dag hszB (x.2.constants B) r hr w (List.mem_cons.mpr hwr)

private theorem code_encode_dir_mem {xs : List (ℕ × ℕ × ℕ)} {w : ℕ}
    (hw : w ∈ Formalgo.Code.encode (Value := ℕ) xs) :
    w = xs.length ∨ ∃ p ∈ xs, w ∈ [p.1, p.2.1, p.2.2] := by
  change w ∈ xs.length :: xs.flatMap (fun p => [p.1, p.2.1, p.2.2]) at hw
  simpa only [List.mem_cons, List.mem_flatMap] using hw

private theorem code_encode_rows_mem {xs : List Rational.RatRow} {w : ℕ}
    (hw : w ∈ Formalgo.Code.encode (Value := ℕ) xs) :
    w = xs.length ∨ ∃ p ∈ xs,
      w ∈ [p.1, p.2.1, p.2.2.1, p.2.2.2.1.1, p.2.2.2.1.2, p.2.2.2.2] := by
  change w ∈ xs.length :: xs.flatMap
    (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2.1.1, p.2.2.2.1.2, p.2.2.2.2]) at hw
  simpa only [List.mem_cons, List.mem_flatMap] using hw

theorem circ_store_encodes (E_A : ℕ) (x : CircInput) :
    (circCoreInstance E_A x).store.Encodes (circBlocks x) (circW₀ x.1.U) ∧
    (circCoreInstance E_A x).store.2.2.length = blockOffset x.1 x.1.K ∧
    ∀ B : Fin x.1.K, read (circCoreInstance E_A x).store.2.1 B.val =
      (blockOffset x.1 B.val, (x.1.cost B).circuit.size, (x.1.cost B).circuit.out.val) := by
  set d := x.1
  have hgate := gateFold_exact x d.degree le_rfl
  have hdir := dirFold_exact d d.degree
  have hhdr := parseHdr_exact d d.degree
  have hK : hdrK (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, d.degree)).2 = d.K := by
    rw [hhdr]; rfl
  have hU : hdrU (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, d.degree)).2 = d.U := by
    rw [hhdr]; rfl
  have hfp := frontOut_eq_parts d d.degree
  have hstore : (circCoreInstance E_A x).store =
      (frontOut (Formalgo.Code.encode (Value := ℕ) d.sections, d.degree)).2 := rfl
  rw [hstore, hfp]
  dsimp only
  dsimp only at hgate hdir
  rw [hK, hU] at hgate
  rw [hdir.2.2.1, hgate.1]
  exact ⟨hgate.2.2, hgate.2.1, hdir.2.2.2.2⟩

theorem circ_store_metric (E_A : ℕ) (x : CircInput) :
    inputMetric (circCoreInstance E_A x).store ≤
      (PublicInput.R x + 2) ^ 5 * (PublicInput.size x + 1) := by
  set d := x.1
  set s := (circCoreInstance E_A x).store
  obtain ⟨henc, hrows_len, hdir_read⟩ := circ_store_encodes E_A x
  set R := PublicInput.R x
  set M := (R + 2) ^ 5 * (PublicInput.size x + 1)
  have hR : 2 * (2 + d.n + d.m + d.K + d.U + d.size) ≤ R :=
    Nat.mul_le_mul_left 2 (le_max_left _ _)
  have hdegR : 2 * d.degree ≤ R := Nat.mul_le_mul_left 2 (le_max_right _ _)
  have hQ : s.1 ≤ R := by rw [henc.bound]; change max d.size d.degree ≤ R; omega
  have hdir_len : s.2.1.length = d.K := henc.blocks
  have hoff : blockOffset d d.K ≤ d.K * d.size := blockOffset_le_mul d d.K le_rfl
  have hcode_len : (Formalgo.Code.encode (Value := ℕ) s).length =
      3 + 3 * s.2.1.length + 6 * s.2.2.length := by
    have hcode1 : ∀ (xs : List (ℕ × ℕ × ℕ)),
        (Formalgo.Code.encode (Value := ℕ) xs).length = 1 + 3 * xs.length := by
      intro xs
      change ([xs.length] ++ xs.flatMap (fun p => [p.1, p.2.1, p.2.2])).length = _
      rw [List.length_append, List.length_singleton, flatMap_const_len _ _ 3 (fun _ _ => rfl)]
    have hcode2 : ∀ (xs : List Rational.RatRow),
        (Formalgo.Code.encode (Value := ℕ) xs).length = 1 + 6 * xs.length := by
      intro xs
      change ([xs.length] ++ xs.flatMap
        (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2.1.1, p.2.2.2.1.2, p.2.2.2.2])).length = _
      rw [List.length_append, List.length_singleton, flatMap_const_len _ _ 6 (fun _ _ => rfl)]
    change ([s.1] ++ Formalgo.Code.encode (Value := ℕ) s.2.1 ++
      Formalgo.Code.encode (Value := ℕ) s.2.2).length = _
    rw [List.length_append, List.length_append, List.length_singleton, hcode1, hcode2]
    omega
  have hKsz : d.K + d.K * d.size ≤ PublicInput.size x := by
    change _ ≤ solverSize d.n d.m d.K (blockArity d.block)
      (d.size + blockArity d.block + 1) d.degree d.U d.eps
    unfold solverSize
    have hdeg1 : 1 ≤ d.degree := le_max_left _ _
    have hsq1 : 1 ≤ Nat.sqrt (d.U / d.eps) + 1 := Nat.succ_pos _
    have h1 : d.K + d.K * d.size ≤ d.K * (1 + (d.size + blockArity d.block + 1)) := by
      have : d.K + d.K * d.size = d.K * (1 + d.size) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : d.K * (1 + (d.size + blockArity d.block + 1)) ≤
        (d.n + d.m * blockArity d.block ^ 2 *
          (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
          d.K * (1 + (d.size + blockArity d.block + 1)) + 1) * d.degree *
          (Nat.sqrt (d.U / d.eps) + 1) := by
      rw [Nat.mul_assoc _ d.degree]
      have h0 : d.K * (1 + (d.size + blockArity d.block + 1)) ≤
          d.n + d.m * blockArity d.block ^ 2 *
            (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
            d.K * (1 + (d.size + blockArity d.block + 1)) + 1 := by omega
      exact h0.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hdeg1 hsq1))
    omega
  have hpow5 : (R + 2) ^ 5 = R ^ 5 + 10 * R ^ 4 + 40 * R ^ 3 + 80 * R ^ 2 + 80 * R + 32 := by
    ring
  have hlen_le : (Formalgo.Code.encode (Value := ℕ) s).length ≤ M := by
    rw [hcode_len, hdir_len, hrows_len]
    have hR5 : 16 ≤ (R + 2) ^ 5 := by omega
    have h1 : 3 + 3 * d.K + 6 * blockOffset d d.K ≤ 16 * (PublicInput.size x + 1) := by omega
    exact h1.trans (Nat.mul_le_mul_right _ hR5)
  have hR2_le : R ^ 2 + 10 ≤ M := by
    have h1 : R ^ 2 + 10 ≤ (R + 2) ^ 5 := by omega
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hR_le_M : R ≤ M := by
    have h1 : R ≤ (R + 2) ^ 5 := by omega
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hfold : ∀ (ws : List ℕ) (a : ℕ), a ≤ M → (∀ w ∈ ws, w ≤ M) → ws.foldr max a ≤ M := by
    intro ws a ha hw
    induction ws with
    | nil => exact ha
    | cons w ws ih =>
      simp only [List.foldr_cons]
      exact max_le (hw w List.mem_cons_self)
        (ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)))
  unfold inputMetric
  apply hfold _ _ hlen_le
  intro w hw
  change w ∈ [s.1] ++ Formalgo.Code.encode (Value := ℕ) s.2.1 ++
    Formalgo.Code.encode (Value := ℕ) s.2.2 at hw
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with (rfl | hw) | hw
  · exact hQ.trans hR_le_M
  · rcases code_encode_dir_mem hw with rfl | ⟨p, hp, hwp⟩
    · rw [hdir_len]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hiK : i < d.K := by omega
      have hp_eq : s.2.1[i] = (blockOffset d i, (d.cost ⟨i, hiK⟩).circuit.size,
          (d.cost ⟨i, hiK⟩).circuit.out.val) := by
        have hread : read s.2.1 i = s.2.1[i] := read_eq_getElem _ hi
        rw [← hread]
        exact hdir_read ⟨i, hiK⟩
      rw [hp_eq] at hwp
      have hoffi : blockOffset d i ≤ d.K * d.size :=
        (blockOffset_le_mul d i hiK.le).trans (Nat.mul_le_mul_right _ hiK.le)
      have hszi : (d.cost ⟨i, hiK⟩).circuit.size ≤ d.size :=
        Finset.le_sup (f := fun B' : Fin d.K => (d.cost B').circuit.size)
          (Finset.mem_univ (⟨i, hiK⟩ : Fin d.K))
      have houti : (d.cost ⟨i, hiK⟩).circuit.out.val < (d.cost ⟨i, hiK⟩).circuit.size :=
        (d.cost ⟨i, hiK⟩).circuit.out.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp
      have hKd : d.K * d.size ≤ R ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      rcases hwp with rfl | rfl | rfl <;> omega
  · rcases code_encode_rows_mem hw with rfl | ⟨p, hp, hwp⟩
    · rw [hrows_len]
      have hKd : d.K * d.size ≤ R ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      change blockOffset d d.K ≤ M
      omega
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hrows_len] at hidx
      -- Every gate index `idx < blockOffset d d.K` lies in some block `B : Fin d.K`
      have hfind : ∃ B : Fin d.K, blockOffset d B.val ≤ idx ∧
          idx < blockOffset d B.val + (d.cost B).circuit.size := by
        suffices ∀ b ≤ d.K, idx < blockOffset d b →
            ∃ B : Fin d.K, B.val < b ∧ blockOffset d B.val ≤ idx ∧
              idx < blockOffset d B.val + (d.cost B).circuit.size by
          obtain ⟨B, _, h1, h2⟩ := this d.K le_rfl hidx
          exact ⟨B, h1, h2⟩
        intro b hb
        induction b with
        | zero => intro h0; simp [blockOffset_zero] at h0
        | succ b ih =>
          intro hlt
          rw [blockOffset_succ d hb] at hlt
          by_cases hlt' : idx < blockOffset d b
          · obtain ⟨B, hBb, h1, h2⟩ := ih (Nat.le_of_succ_le hb) hlt'
            exact ⟨B, Nat.lt_succ_of_lt hBb, h1, h2⟩
          · refine ⟨⟨b, hb⟩, Nat.lt_succ_self b, ?_, ?_⟩
            · change blockOffset d b ≤ idx; omega
            · change idx < blockOffset d b + (d.cost ⟨b, hb⟩).circuit.size; omega
      obtain ⟨B, hlo, hhi⟩ := hfind
      obtain ⟨offB, hdirB, hrepB⟩ := henc.block B
      have hoffB : offB = blockOffset d B.val := by
        have h1 : s.2.1.getD B.val default = read s.2.1 B.val := rfl
        rw [h1, hdir_read B] at hdirB
        exact (Prod.mk.inj hdirB).1.symm
      rw [hoffB] at hrepB
      have hmem_slice : s.2.2[idx] ∈ (s.2.2.drop (blockOffset d B.val)).take
          (d.cost B).circuit.size := by
        rw [List.mem_iff_getElem]
        refine ⟨idx - blockOffset d B.val, ?_, ?_⟩
        · simp; omega
        · simp [Nat.add_sub_of_le hlo]
      have hrep_le : ∀ {J' n : ℕ} (dag : Circuit.DAG J' n) (rows : List Rational.RatRow),
          J' ≤ R → n ≤ R → Rational.RowsRep (circW₀ d.U) dag rows →
          ∀ r ∈ rows, ∀ v ∈ [r.1, r.2.1, r.2.2.1, r.2.2.2.1.1, r.2.2.2.1.2, r.2.2.2.2], v ≤ M := by
        intro J' n dag rows hJ' hn hrep
        induction hrep with
        | nil => intro _ hr; simp at hr
        | @snoc n dag rows g r hprev hgr ih =>
          intro r' hr' v hv
          simp only [List.mem_append, List.mem_singleton] at hr'
          rcases hr' with hr' | rfl
          · exact ih (Nat.le_of_succ_le hn) r' hr' v hv
          · have hfits := hgr.1
            have hW_le : 2 ^ circW₀ d.U ≤ 8 * d.U ^ 2 := by
              unfold circW₀
              have hcl : 2 ^ Nat.clog 2 d.U ≤ 2 * d.U := by
                have hU1 : 1 ≤ d.U := le_trans x.2.net.eps_pos x.2.net.eps_le
                by_cases hUeq : d.U = 1
                · rw [hUeq]; norm_num
                · have hU2 : 1 < d.U := by omega
                  have hpos : 0 < Nat.clog 2 d.U := Nat.clog_pos (by decide) hU2
                  have hlt : 2 ^ (Nat.clog 2 d.U - 1) < d.U :=
                    Nat.pow_pred_clog_lt_self (b := 2) (by decide) hU2
                  have hpow : 2 ^ Nat.clog 2 d.U = 2 * 2 ^ (Nat.clog 2 d.U - 1) := by
                    rw [← pow_succ', Nat.sub_add_cancel hpos]
                  omega
              calc
                2 ^ (2 * Nat.clog 2 d.U + 1) = 2 * (2 ^ Nat.clog 2 d.U) ^ 2 := by
                  rw [pow_succ, Nat.mul_comm 2, pow_mul]; ring
                _ ≤ 2 * (2 * d.U) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcl 2)
                _ = 8 * d.U ^ 2 := by ring
            have h8U : 8 * d.U ^ 2 ≤ M := by
              have hU2 : d.U ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have h5 : 8 * R ^ 2 ≤ (R + 2) ^ 5 := by omega
              exact (Nat.mul_le_mul_left 8 hU2).trans
                (h5.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
            have hnum1 : r'.2.2.2.1.1 ≤ M :=
              ((show r'.2.2.2.1.1 ≤ magnitude r'.2.2.2.1 by unfold magnitude; omega).trans
                hfits.num).trans (hW_le.trans h8U)
            have hnum2 : r'.2.2.2.1.2 ≤ M :=
              ((show r'.2.2.2.1.2 ≤ magnitude r'.2.2.2.1 by unfold magnitude; omega).trans
                hfits.num).trans (hW_le.trans h8U)
            have hden : r'.2.2.2.2 ≤ M := hfits.den.trans (hW_le.trans h8U)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            cases g with
            | input j =>
              obtain ⟨_, h1, h2, h3⟩ := hgr
              have := j.isLt
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            | constant a ha =>
              obtain ⟨_, h1, h2, h3, _⟩ := hgr
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            | add i j =>
              obtain ⟨_, h1, h2, h3⟩ := hgr
              have := i.isLt; have := j.isLt
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            | mul i j =>
              obtain ⟨_, h1, h2, h3⟩ := hgr
              have := i.isLt; have := j.isLt
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            | div i j =>
              obtain ⟨_, h1, h2, h3⟩ := hgr
              have := i.isLt; have := j.isLt
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hbw : blockWidth d.block B ≤ R := by
        have h1 : blockWidth d.block B ≤ d.J := by
          unfold blockWidth
          simpa using Finset.card_le_univ (members d.block B)
        have hJ : d.J ≤ d.m := by
          have := Fintype.card_le_of_surjective d.group x.2.onto; simpa using this
        omega
      have hszB : (d.cost B).circuit.size ≤ R := by
        have := Finset.le_sup (f := fun B' : Fin d.K => (d.cost B').circuit.size) (Finset.mem_univ B)
        change (d.cost B).circuit.size ≤ d.size at this
        omega
      exact hrep_le _ _ hbw hszB hrepB _ hmem_slice w hwp

/-! ## 5. Assembly of `CoreProvider CircInput CircuitStore` -/

noncomputable def mkCircProvider (E : Evaluator CircuitStore) (E_A : ℕ)
    (hE : ∀ (P : CircuitBlocks) (s : CircuitStore) (W₀ k sMax : ℕ), s.Encodes P W₀ →
      (∀ B, P.width B ≤ k) → (∀ B, (P.circuit B).size ≤ sMax) →
      Implements E P.family s (512 * (P.Q : ℝ) ^ 4) W₀
        (fun W b => E_A * (sMax + k + 1) * (b + W + Nat.clog 2 P.Q + 1))
        (circuitExponent P.Q)) :
    CoreProvider CircInput CircuitStore where
  evaluator := E
  copyStore := CircuitCodecOps.copyRegion
  measureStore := CircuitCodecOps.measureRegion
  front := frontOut
  frontRegion := frontRegion
  core := circCoreInstance E_A
  C_front := 120
  d_front := 2
  C_eval := 2 * E_A + 1
  d_eval := 1
  C_κ := 14
  C_W₀ := 4
  C_H := 20
  d_H := 2
  C_size := 10
  minTape x := x.1.degree
  minTape_le x := by
    have hdeg : x.1.degree ≤ PublicInput.size x := by
      change x.1.degree ≤ solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
        (x.1.size + blockArity x.1.block + 1) x.1.degree x.1.U x.1.eps
      unfold solverSize
      have h1 : 1 ≤ x.1.n + x.1.m * blockArity x.1.block ^ 2 *
          (blockArity x.1.block ^ 2 + (x.1.size + blockArity x.1.block + 1)) +
          x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) + 1 := by omega
      have hsq : 1 ≤ Nat.sqrt (x.1.U / x.1.eps) + 1 := Nat.succ_pos _
      calc
        x.1.degree ≤ 1 * x.1.degree * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) hsq
    omega
  front_eq x tapeLen htape := frontOut_exact E_A x tapeLen htape
  front_cost x tapeLen := by
    have h := frontRegion_cost_circ x tapeLen
    have hlog : 1 ≤ logScale x := by unfold logScale; omega
    have hpow : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ hlog
    exact h.trans (Nat.le_mul_of_pos_right _ hpow)
  implements x := by
    have henc := (circ_store_encodes E_A x).1
    have hk : ∀ B : Fin (circBlocks x).K, (circBlocks x).width B ≤ blockArity x.1.block := fun B =>
      (Finset.le_sup (f := fun B' : Fin x.1.K => blockWidth x.1.block B') (Finset.mem_univ B)).trans
        (le_max_right 1 _)
    have hsMax : ∀ B : Fin (circBlocks x).K, ((circBlocks x).circuit B).size ≤ x.1.size := fun B =>
      Finset.le_sup (f := fun B' : Fin x.1.K => (x.1.cost B').circuit.size) (Finset.mem_univ B)
    exact hE (circBlocks x) (circCoreInstance E_A x).store (circW₀ x.1.U)
      (blockArity x.1.block) x.1.size henc hk hsMax
  copyStore_cost x := by
    obtain ⟨henc, hrows, _⟩ := circ_store_encodes E_A x
    have hcost := CircuitCodecOps.copy_cost_le (circCoreInstance E_A x).store
    have hoff := blockOffset_le_mul x.1 x.1.K le_rfl
    have hKsz : x.1.K + x.1.K * x.1.size ≤ PublicInput.size x := by
      change _ ≤ solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
        (x.1.size + blockArity x.1.block + 1) x.1.degree x.1.U x.1.eps
      unfold solverSize
      have hdeg : 1 ≤ x.1.degree := le_max_left _ _
      have hsq : 1 ≤ Nat.sqrt (x.1.U / x.1.eps) + 1 := Nat.succ_pos _
      have h1 : x.1.K + x.1.K * x.1.size ≤ x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) := by
        have : x.1.K + x.1.K * x.1.size = x.1.K * (1 + x.1.size) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      have h0 : x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) ≤
          x.1.n + x.1.m * blockArity x.1.block ^ 2 *
            (blockArity x.1.block ^ 2 + (x.1.size + blockArity x.1.block + 1)) +
            x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) + 1 := by omega
      have h2 : x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) ≤
          (x.1.n + x.1.m * blockArity x.1.block ^ 2 *
            (blockArity x.1.block ^ 2 + (x.1.size + blockArity x.1.block + 1)) +
            x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) + 1) * x.1.degree *
            (Nat.sqrt (x.1.U / x.1.eps) + 1) := by
        rw [Nat.mul_assoc _ x.1.degree]
        exact h0.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hdeg hsq))
      omega
    have hdir : (circCoreInstance E_A x).store.2.1.length = x.1.K := henc.blocks
    have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
    have hle : 12 * ((circCoreInstance E_A x).store.2.1.length +
        (circCoreInstance E_A x).store.2.2.length + 1) ≤ 120 * (PublicInput.size x + 1) := by
      rw [hdir, hrows]; omega
    exact (hcost.trans hle).trans (Nat.le_mul_of_pos_right _ hlog)
  measureStore_cost x := by
    obtain ⟨henc, hrows, _⟩ := circ_store_encodes E_A x
    have hcost := CircuitCodecOps.measure_cost_le (circCoreInstance E_A x).store
    have hoff := blockOffset_le_mul x.1 x.1.K le_rfl
    have hKsz : x.1.K + x.1.K * x.1.size ≤ PublicInput.size x := by
      change _ ≤ solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
        (x.1.size + blockArity x.1.block + 1) x.1.degree x.1.U x.1.eps
      unfold solverSize
      have hdeg : 1 ≤ x.1.degree := le_max_left _ _
      have hsq : 1 ≤ Nat.sqrt (x.1.U / x.1.eps) + 1 := Nat.succ_pos _
      have h1 : x.1.K + x.1.K * x.1.size ≤ x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) := by
        have : x.1.K + x.1.K * x.1.size = x.1.K * (1 + x.1.size) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      have h0 : x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) ≤
          x.1.n + x.1.m * blockArity x.1.block ^ 2 *
            (blockArity x.1.block ^ 2 + (x.1.size + blockArity x.1.block + 1)) +
            x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) + 1 := by omega
      have h2 : x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) ≤
          (x.1.n + x.1.m * blockArity x.1.block ^ 2 *
            (blockArity x.1.block ^ 2 + (x.1.size + blockArity x.1.block + 1)) +
            x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) + 1) * x.1.degree *
            (Nat.sqrt (x.1.U / x.1.eps) + 1) := by
        rw [Nat.mul_assoc _ x.1.degree]
        exact h0.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hdeg hsq))
      omega
    have hdir : (circCoreInstance E_A x).store.2.1.length = x.1.K := henc.blocks
    have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
    have hle : 12 * ((circCoreInstance E_A x).store.2.1.length +
        (circCoreInstance E_A x).store.2.2.length + 1) ≤ 120 * (PublicInput.size x + 1) := by
      rw [hdir, hrows]; omega
    exact (hcost.trans hle).trans (Nat.le_mul_of_pos_right _ hlog)
  store_metric x := by
    have h := circ_store_metric E_A x
    have hpow : (PublicInput.R x + 2) ^ 5 ≤ (PublicInput.R x + 2) ^ 120 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    exact h.trans (Nat.mul_le_mul_right _ hpow)
  queryWork_le x W b := by
    change E_A * (x.1.size + blockArity x.1.block + 1) *
        (b + W + Nat.clog 2 (max x.1.size x.1.degree) + 1) ≤
      (2 * E_A + 1) * (x.1.size + blockArity x.1.block + 1 + 1) * (b + W + logScale x) ^ 1
    have hQ : max x.1.size x.1.degree ≤ PublicInput.R x := by
      have hR1 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) ≤ PublicInput.R x :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hR2 : 2 * x.1.degree ≤ PublicInput.R x := Nat.mul_le_mul_left 2 (le_max_right _ _)
      omega
    have hclog : Nat.clog 2 (max x.1.size x.1.degree) + 1 ≤ logScale x := by
      unfold logScale
      have := Nat.clog_mono_right 2 hQ
      omega
    rw [pow_one]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega))
      (by omega)
  kappa_le x := by
    change 512 * ((max x.1.size x.1.degree : ℕ) : ℝ) ^ 4 ≤ (PublicInput.R x + 2 : ℝ) ^ 14
    have hQ : max x.1.size x.1.degree ≤ PublicInput.R x := by
      have hR1 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) ≤ PublicInput.R x :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hR2 : 2 * x.1.degree ≤ PublicInput.R x := Nat.mul_le_mul_left 2 (le_max_right _ _)
      omega
    have hR2 : (2 : ℝ) ≤ PublicInput.R x + 2 := by
      have : (0 : ℝ) ≤ (PublicInput.R x : ℝ) := Nat.cast_nonneg _
      linarith
    have h512 : (512 : ℝ) ≤ (PublicInput.R x + 2 : ℝ) ^ 10 := by
      calc
        (512 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ (PublicInput.R x + 2 : ℝ) ^ 10 := by gcongr
    have hQ4 : ((max x.1.size x.1.degree : ℕ) : ℝ) ^ 4 ≤ (PublicInput.R x + 2 : ℝ) ^ 4 := by
      gcongr
      have : ((max x.1.size x.1.degree : ℕ) : ℝ) ≤ PublicInput.R x := by exact_mod_cast hQ
      linarith
    calc
      512 * ((max x.1.size x.1.degree : ℕ) : ℝ) ^ 4
          ≤ (PublicInput.R x + 2 : ℝ) ^ 10 * (PublicInput.R x + 2 : ℝ) ^ 4 :=
        mul_le_mul h512 hQ4 (by positivity) (by positivity)
      _ = (PublicInput.R x + 2 : ℝ) ^ 14 := by ring
  W₀_le x := by
    change 2 * Nat.clog 2 x.1.U + 1 ≤ 4 * logScale x
    have hU : x.1.U ≤ PublicInput.R x := by
      have hR1 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) ≤ PublicInput.R x :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      omega
    have hcl := Nat.clog_mono_right 2 hU
    unfold logScale
    omega
  H_le x W b := by
    set Q := max x.1.size x.1.degree
    set R := PublicInput.R x
    set L := W + b + logScale x
    change (2 * W + 1 + Q) * Q + 2 * b + 2 * Nat.clog 2 Q + 2 * W + 6 ≤
      20 * (R + 2) ^ 2 * L ^ 2
    have hQ : Q ≤ R := by
      have hR1 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) ≤ R :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      have hR2 : 2 * x.1.degree ≤ R := Nat.mul_le_mul_left 2 (le_max_right _ _)
      omega
    have hclog : Nat.clog 2 Q ≤ logScale x := by
      unfold logScale; exact (Nat.clog_mono_right 2 hQ).trans (Nat.le_succ _)
    have hL1 : 1 ≤ L := by dsimp only [L]; unfold logScale; omega
    have h1 : (2 * W + 1 + Q) * Q ≤ (2 * L + R + 2) * (R + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * L + R + 2) * (R + 2) ≤ 3 * (R + 2) ^ 2 * L := by
      have : (2 * L + R + 2) ≤ 3 * (R + 2) * L := by nlinarith
      calc
        (2 * L + R + 2) * (R + 2) ≤ (3 * (R + 2) * L) * (R + 2) := Nat.mul_le_mul_right _ this
        _ = 3 * (R + 2) ^ 2 * L := by ring
    have h3 : 3 * (R + 2) ^ 2 * L ≤ 3 * (R + 2) ^ 2 * L ^ 2 := by
      have : L ≤ L ^ 2 := by nlinarith
      exact Nat.mul_le_mul_left _ this
    have h4 : 2 * b + 2 * Nat.clog 2 Q + 2 * W + 6 ≤ 8 * L := by omega
    have h5 : 8 * L ≤ 8 * (R + 2) ^ 2 * L ^ 2 := by
      have hR2 : 1 ≤ (R + 2) ^ 2 := by nlinarith
      have hL2 : L ≤ L ^ 2 := by nlinarith
      calc
        8 * L ≤ 8 * 1 * L ^ 2 := by omega
        _ ≤ 8 * (R + 2) ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hR2)
    have hsum : 3 * (R + 2) ^ 2 * L ^ 2 + 8 * (R + 2) ^ 2 * L ^ 2 ≤ 20 * (R + 2) ^ 2 * L ^ 2 := by
      have : 3 * (R + 2) ^ 2 * L ^ 2 + 8 * (R + 2) ^ 2 * L ^ 2 = 11 * ((R + 2) ^ 2 * L ^ 2) := by ring
      have : 20 * (R + 2) ^ 2 * L ^ 2 = 20 * ((R + 2) ^ 2 * L ^ 2) := by ring
      omega
    have hA1 : (2 * W + 1 + Q) * Q ≤ 3 * (R + 2) ^ 2 * L ^ 2 := h1.trans (h2.trans h3)
    have hA2 : 2 * b + 2 * Nat.clog 2 Q + 2 * W + 6 ≤ 8 * (R + 2) ^ 2 * L ^ 2 := h4.trans h5
    omega
  R_two x := by
    have hR1 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) ≤ PublicInput.R x :=
      Nat.mul_le_mul_left 2 (le_max_left _ _)
    omega
  R_dims x := by
    have hR1 : 2 * (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) ≤ PublicInput.R x :=
      Nat.mul_le_mul_left 2 (le_max_left _ _)
    change x.1.n + x.1.m + x.1.K + 2 * x.1.U ≤ PublicInput.R x
    omega
  R_curv x := by
    change ((2 * x.1.degree : ℕ) : ℝ) / (1 : ℕ) ≤ PublicInput.R x
    simp only [Nat.cast_one, div_one]
    exact_mod_cast (Nat.mul_le_mul_left 2 (le_max_right x.1.N x.1.degree))
  size_dom x := by
    change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
        (x.1.size + blockArity x.1.block + 1) ((2 * x.1.degree + 1 - 1) / 1) x.1.U x.1.eps ≤
      10 * solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
        (x.1.size + blockArity x.1.block + 1) x.1.degree x.1.U x.1.eps
    have hd : (2 * x.1.degree + 1 - 1) / 1 = 2 * x.1.degree := by omega
    rw [hd]
    unfold solverSize
    set S0 := x.1.n + x.1.m * blockArity x.1.block ^ 2 *
        (blockArity x.1.block ^ 2 + (x.1.size + blockArity x.1.block + 1)) +
        x.1.K * (1 + (x.1.size + blockArity x.1.block + 1)) + 1
    set Q0 := Nat.sqrt (x.1.U / x.1.eps) + 1
    have hmul : S0 * (2 * x.1.degree) * Q0 = 2 * (S0 * x.1.degree * Q0) := by ring
    omega
  size_le_R x := by
    set d := x.1
    set R := PublicInput.R x
    have hR1 : 2 * (2 + d.n + d.m + d.K + d.U + d.size) ≤ R :=
      Nat.mul_le_mul_left 2 (le_max_left _ _)
    have hR2 : 2 * d.degree ≤ R := Nat.mul_le_mul_left 2 (le_max_right _ _)
    have hJ : d.J ≤ d.m := by
      have := Fintype.card_le_of_surjective d.group x.2.onto; simpa using this
    have hk : blockArity d.block ≤ R + 2 := by
      have hsup : (Finset.univ.sup fun B => (members d.block B).card) ≤ d.J :=
        Finset.sup_le fun B _ => by
          simpa using Finset.card_le_univ (members d.block B)
      unfold blockArity; omega
    have hT : d.size + blockArity d.block + 1 ≤ 2 * (R + 2) := by omega
    have hsq : Nat.sqrt (d.U / d.eps) + 1 ≤ R + 2 := by
      have : Nat.sqrt (d.U / d.eps) ≤ d.U :=
        (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
      omega
    change solverSize d.n d.m d.K (blockArity d.block)
        (d.size + blockArity d.block + 1) d.degree d.U d.eps ≤ (R + 2) ^ 10
    unfold solverSize
    have hA : blockArity d.block ^ 2 + (d.size + blockArity d.block + 1) ≤ 3 * (R + 2) ^ 2 := by
      have h1 : blockArity d.block ^ 2 ≤ (R + 2) ^ 2 := Nat.pow_le_pow_left hk 2
      have h2 : 2 * (R + 2) ≤ 2 * (R + 2) ^ 2 := Nat.mul_le_mul_left 2 (by nlinarith)
      omega
    have hB : d.m * blockArity d.block ^ 2 *
        (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) ≤ 3 * (R + 2) ^ 5 := by
      have h1 : d.m ≤ R + 2 := by omega
      have h2 : blockArity d.block ^ 2 ≤ (R + 2) ^ 2 := Nat.pow_le_pow_left hk 2
      calc
        d.m * blockArity d.block ^ 2 * _ ≤ (R + 2) * (R + 2) ^ 2 * (3 * (R + 2) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hA
        _ = 3 * (R + 2) ^ 5 := by ring
    have hC : d.K * (1 + (d.size + blockArity d.block + 1)) ≤ 3 * (R + 2) ^ 2 := by
      have h1 : d.K ≤ R + 2 := by omega
      have h2 : 1 + (d.size + blockArity d.block + 1) ≤ 3 * (R + 2) := by omega
      calc
        d.K * _ ≤ (R + 2) * (3 * (R + 2)) := Nat.mul_le_mul h1 h2
        _ = 3 * (R + 2) ^ 2 := by ring
    have hS : d.n + d.m * blockArity d.block ^ 2 *
        (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
        d.K * (1 + (d.size + blockArity d.block + 1)) + 1 ≤ 8 * (R + 2) ^ 5 := by
      have h1 : d.n + 1 ≤ (R + 2) ^ 5 := by
        have : R + 2 ≤ (R + 2) ^ 5 := Nat.le_self_pow (by decide) _
        omega
      have h2 : 3 * (R + 2) ^ 2 ≤ 3 * (R + 2) ^ 5 :=
        Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by decide))
      omega
    have h8 : 8 ≤ (R + 2) ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (R + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc
      (d.n + d.m * blockArity d.block ^ 2 *
          (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
          d.K * (1 + (d.size + blockArity d.block + 1)) + 1) * d.degree *
          (Nat.sqrt (d.U / d.eps) + 1)
          ≤ (8 * (R + 2) ^ 5) * (R + 2) * (R + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hS (by omega)) hsq
      _ = 8 * (R + 2) ^ 7 := by ring
      _ ≤ (R + 2) ^ 3 * (R + 2) ^ 7 := Nat.mul_le_mul_right _ h8
      _ = (R + 2) ^ 10 := by ring
  encode_len x := by
    have h := circ_encode_len x
    have hlog : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
    exact (h.trans (by omega : 40 * (PublicInput.size x + 1) ≤ 120 * (PublicInput.size x + 1))).trans
      (Nat.le_mul_of_pos_right _ hlog)
  encode_metric x := by
    have h := circ_encode_metric x
    exact h.trans (Nat.mul_le_mul_right _ (by omega : 40 ≤ 120))

end BlockFlow.Word.Program.CircFront
