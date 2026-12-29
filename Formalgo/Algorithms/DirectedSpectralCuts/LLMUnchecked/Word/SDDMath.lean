import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SDDRefinement
import BlockFlow.Word.Program.SolverRegion
import BlockFlow.Word.Applications.Direct.StreamCodec

set_option linter.all false

/-!
# Compiled Word-RAM SDD Linear Solver: Reduction & Convergence Mathematics (`SDDMath.lean`)

Mathematical foundation connecting `circSolverRegion` (`CircInput`, `AcceptsDual`) to the
pure-mathematics iterative-refinement theory in
`Formalgo.Algorithms.DirectedSpectralCuts.Math.SDDRefinement` (THEORY.md §4.1):

1. **`SDDInstance` / `SDDInput`**: flat rational grounded symmetric Laplacian
   `M = diag(g) + L_w` over common denominator `D_M ≥ 1` with positive integer ground weights
   `gNum : Fin n → ℕ`, nonnegative integer edge weights `wNum : Fin m → ℕ`, signed RHS
   `b = (bPos - bNeg) / D_b`, target accuracy `δ_vec = 1 / D_acc`, and iteration count `iters`.
   Includes active positive-weight edge compaction (`wNum e > 0`), flat section encoding
   `SDDInstance.sections`, `PublicInput SDDInput`, and direct stream-offset lemmas.
2. **4-gate `.div` circuit (`sddQuadBlockCost`)**: `f_a² / (2 w_a)` on `[0, M_box]` with
   `SafeAtZero`, `formalDegree = 3`, `size = 4`, exact `GridConstants U`, and fixed 19-word
   flat circuit encoding.
3. **One-step bidirected `CircData` (`sddStepCircData`)**: `n + 1` vertices (`V ∪ {⋆}`),
   `2(n + m⁺)` arcs, explicit interior starting flow in `[1, 2]`, `Valid`, linear
   `PublicInput.size ≤ 450 * (n + m⁺ + 1)`, polynomial `R`, and exact closed-form flat
   `Code.encode (sddStepCircData ...).sections` formula (`sddEmitCirc_eq`).
4. **Exact bridge to `SDDRefinement`**: `Certificate.dual = bidirDual`, completing-the-square
   primal lower bound `(1/2) ‖Δ*‖_M² ≤ bidirCost`, `AcceptsDual` → one-step contraction
   `‖p̃ - M⁻¹ r_grid‖_M ≤ (1/2) ‖M⁻¹ r_grid‖_M` → one-step refinement with exact integer
   grid snapping and non-binding `zCap` clamp → multi-step convergence `‖z^(T) - M⁻¹ b‖_M ≤ δ_vec`.
5. **Adaptive disjoint-slice `tapeFraction` union bound** (`tapeFraction_cond_slice_le`,
   `tapeFraction_exists_range_le`) for multi-step randomized soundness.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open BlockFlow BlockFlow.Applications BlockFlow.Ipm BlockFlow.Ipm.Certificate
open BlockFlow.Ipm.Nonlinear
open BlockFlow.Word.Applications.Direct
open scoped Matrix

/-! ## 1. Flat Rational Grounded SDD Instance (`SDDInstance`, `SDDInput`) -/

/-- Flat rational grounded symmetric Laplacian linear system `M z = b` with
`M = diag(g) + L_w`, `g(v) = gNum v / D_M > 0`, `w(e) = wNum e / D_M ≥ 0`,
`b(v) = (bPos v - bNeg v) / D_b`, target energy error `δ_vec = 1 / D_acc`,
and refinement iteration count `iters`. -/
structure SDDInstance where
  n : ℕ
  m : ℕ
  D_M : ℕ
  D_b : ℕ
  D_acc : ℕ
  iters : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  gNum : Fin n → ℕ
  wNum : Fin m → ℕ
  bPos : Fin n → ℕ
  bNeg : Fin n → ℕ

namespace SDDInstance

variable (I : SDDInstance)

/-- Real ground weights `g(v) = gNum v / D_M`. -/
noncomputable def gReal : Fin I.n → ℝ := fun v => (I.gNum v : ℝ) / I.D_M

/-- Real edge weights `w(e) = wNum e / D_M`. -/
noncomputable def wReal : Fin I.m → ℝ := fun e => (I.wNum e : ℝ) / I.D_M

/-- Real right-hand side `b(v) = (bPos v - bNeg v) / D_b`. -/
noncomputable def bReal : Fin I.n → ℝ := fun v => ((I.bPos v : ℝ) - I.bNeg v) / I.D_b

/-- Grounded symmetric Laplacian matrix `M = diag(g) + L_w`. -/
noncomputable def matrix : Matrix (Fin I.n) (Fin I.n) ℝ :=
  groundedLaplacian I.gReal I.tail I.head I.wReal

/-- Exact solution `z* = M⁻¹ b`. -/
noncomputable def zStar : Fin I.n → ℝ := I.matrix⁻¹ *ᵥ I.bReal

/-- Target energy-norm accuracy `δ_vec = 1 / D_acc`. -/
noncomputable def deltaVec : ℝ := 1 / (I.D_acc : ℝ)

/-- Maximum ground weight numerator. -/
def gMaxNum : ℕ := Finset.univ.sup I.gNum

/-- Maximum edge weight numerator. -/
def wMaxNum : ℕ := Finset.univ.sup I.wNum

/-- Maximum RHS numerator magnitude. -/
def bMaxNum : ℕ := Finset.univ.sup fun v => max (I.bPos v) (I.bNeg v)

/-- Positive integer upper bound on all conductances (in units of `1 / D_M`). -/
def W_max : ℕ := max 1 (max I.gMaxNum I.wMaxNum)

/-- Positive integer upper bound on `D_M * Λ_max` (`g_max + 2 m w_max + 1`). -/
def Λ_num : ℕ := I.gMaxNum + 2 * I.m * I.wMaxNum + 1

/-- Residual snapping denominator `Q_r = 100 * n * Λ_num`. -/
def Q_r : ℕ := 100 * I.n * I.Λ_num

/-- Multiplier `q_z = 5 * D_acc * n * Λ_num` so `D_z = q_z * D_b`. -/
def q_z : ℕ := 5 * I.D_acc * I.n * I.Λ_num

/-- Fixed iterate denominator `D_z = q_z * D_b`. -/
def D_z : ℕ := I.q_z * I.D_b

/-- Exact residual denominator `D_res = D_M * D_z`. -/
def D_res : ℕ := I.D_M * I.D_z

/-- Non-binding integer numerator cap on iterates `zPos[v], zNeg[v]`. -/
def zCap : ℕ := I.D_M * (2 * I.n * (I.bMaxNum + 1) * I.D_M + 1) * I.D_z + 2

/-- Required logarithmic iteration count for `‖z^(T) - z*‖_M ≤ δ_vec`. -/
def sddReqIters : ℕ :=
  2 * Nat.clog 2 (2 * I.n * (I.bMaxNum + 1) * I.D_M * I.D_acc + 2)

/-- Public scale parameter `R ≥ 2`. -/
def R : ℕ :=
  2 + I.n + I.m + I.D_M + I.D_b + I.D_acc + I.iters + I.gMaxNum + I.wMaxNum + I.bMaxNum

/-- Active positive-weight edge list (`wNum e > 0`). -/
def activeEdges : List (Fin I.m) :=
  (List.finRange I.m).filter fun e => decide (0 < I.wNum e)

/-- Number of active positive-weight edges `m⁺ ≤ m`. -/
def mPos : ℕ := I.activeEdges.length

def actEdge (k : Fin I.mPos) : Fin I.m := I.activeEdges[k.val]'k.isLt

def actTail (k : Fin I.mPos) : Fin I.n := I.tail (I.actEdge k)
def actHead (k : Fin I.mPos) : Fin I.n := I.head (I.actEdge k)
def actWNum (k : Fin I.mPos) : ℕ := I.wNum (I.actEdge k)

noncomputable def actWReal (k : Fin I.mPos) : ℝ := (I.actWNum k : ℝ) / I.D_M

theorem mPos_le : I.mPos ≤ I.m := by
  unfold mPos activeEdges
  exact (List.length_filter_le _ _).trans_eq (List.length_finRange)

theorem actWNum_pos (k : Fin I.mPos) : 1 ≤ I.actWNum k := by
  unfold actWNum actEdge
  have hmem : I.activeEdges[k.val]'k.isLt ∈ I.activeEdges := List.getElem_mem k.isLt
  have hfilt := (List.mem_filter.mp hmem).2
  have hpos : 0 < I.wNum (I.activeEdges[k.val]'k.isLt) := of_decide_eq_true hfilt
  omega

theorem gNum_le_gMaxNum (v : Fin I.n) : I.gNum v ≤ I.gMaxNum :=
  Finset.le_sup (f := I.gNum) (Finset.mem_univ v)

theorem wNum_le_wMaxNum (e : Fin I.m) : I.wNum e ≤ I.wMaxNum :=
  Finset.le_sup (f := I.wNum) (Finset.mem_univ e)

theorem actWNum_le_wMaxNum (k : Fin I.mPos) : I.actWNum k ≤ I.wMaxNum :=
  I.wNum_le_wMaxNum (I.actEdge k)

theorem bPos_le_bMaxNum (v : Fin I.n) : I.bPos v ≤ I.bMaxNum :=
  (le_max_left _ _).trans (Finset.le_sup (f := fun u => max (I.bPos u) (I.bNeg u)) (Finset.mem_univ v))

theorem bNeg_le_bMaxNum (v : Fin I.n) : I.bNeg v ≤ I.bMaxNum :=
  (le_max_right _ _).trans (Finset.le_sup (f := fun u => max (I.bPos u) (I.bNeg u)) (Finset.mem_univ v))

theorem activeEdges_nodup : I.activeEdges.Nodup :=
  (List.nodup_finRange I.m).filter _

theorem actEdge_injective : Function.Injective I.actEdge := by
  intro a b hab
  have hnd := I.activeEdges_nodup
  have heq : a.val = b.val := (List.Nodup.getElem_inj_iff hnd).mp hab
  exact Fin.ext heq

/-- Dropping zero-weight edges does not change the grounded Laplacian matrix. -/
theorem matrix_eq_active :
    I.matrix = groundedLaplacian I.gReal I.actTail I.actHead I.actWReal := by
  unfold matrix groundedLaplacian
  congr 1
  ext i j
  simp only [laplacianMatrix, Matrix.of_apply]
  have hsum_eq :
      ∑ k : Fin I.mPos,
          I.actWReal k *
            ((if I.actTail k = i then (1 : ℝ) else 0) - (if I.actHead k = i then (1 : ℝ) else 0)) *
            ((if I.actTail k = j then (1 : ℝ) else 0) - (if I.actHead k = j then (1 : ℝ) else 0)) =
        ∑ e ∈ Finset.univ.filter (fun e : Fin I.m => 0 < I.wNum e),
          I.wReal e *
            ((if I.tail e = i then (1 : ℝ) else 0) - (if I.head e = i then (1 : ℝ) else 0)) *
            ((if I.tail e = j then (1 : ℝ) else 0) - (if I.head e = j then (1 : ℝ) else 0)) := by
    refine Finset.sum_nbij (fun k : Fin I.mPos => I.actEdge k) ?_ ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := I.actWNum_pos k
      unfold actWNum at this
      omega
    · intro a _ b _ hab
      exact I.actEdge_injective hab
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hmem : e ∈ I.activeEdges := by
        unfold activeEdges
        rw [List.mem_filter]
        exact ⟨List.mem_finRange e, decide_eq_true he⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
    · intro k _
      rfl
  rw [hsum_eq]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro e _ hnot
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
  simp [wReal, hnot]

/-- Well-formedness and sufficient iteration count for `SDDInstance`. -/
structure Valid : Prop where
  n_pos : 1 ≤ I.n
  D_M_pos : 1 ≤ I.D_M
  D_b_pos : 1 ≤ I.D_b
  D_acc_pos : 1 ≤ I.D_acc
  gNum_pos : ∀ v : Fin I.n, 1 ≤ I.gNum v
  iters_ge : I.sddReqIters ≤ I.iters

theorem Valid.R_ge_two {I : SDDInstance} (_h : I.Valid) : 2 ≤ I.R := by unfold R; omega
theorem Valid.W_max_pos {I : SDDInstance} (_h : I.Valid) : 1 ≤ I.W_max := le_max_left _ _
theorem Valid.Λ_num_pos {I : SDDInstance} (_h : I.Valid) : 1 ≤ I.Λ_num := by unfold Λ_num; omega
theorem Valid.Q_r_pos {I : SDDInstance} (h : I.Valid) : 1 ≤ I.Q_r := by
  unfold Q_r; have := h.n_pos; have := h.Λ_num_pos; nlinarith
theorem Valid.q_z_pos {I : SDDInstance} (h : I.Valid) : 1 ≤ I.q_z := by
  unfold q_z
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 5) h.D_acc_pos) h.n_pos) h.Λ_num_pos
theorem Valid.D_z_pos {I : SDDInstance} (h : I.Valid) : 1 ≤ I.D_z := by
  unfold D_z; have := h.q_z_pos; have := h.D_b_pos; nlinarith
theorem Valid.D_res_pos {I : SDDInstance} (h : I.Valid) : 1 ≤ I.D_res := by
  unfold D_res; have := h.D_M_pos; have := h.D_z_pos; nlinarith

theorem Valid.gReal_pos {I : SDDInstance} (h : I.Valid) (v : Fin I.n) : 0 < I.gReal v := by
  unfold gReal
  have h1 : (0 : ℝ) < I.gNum v := by exact_mod_cast h.gNum_pos v
  have h2 : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  exact div_pos h1 h2

theorem Valid.wReal_nonneg {I : SDDInstance} (_h : I.Valid) (e : Fin I.m) : 0 ≤ I.wReal e := by
  unfold wReal
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Valid.actWReal_pos {I : SDDInstance} (h : I.Valid) (k : Fin I.mPos) : 0 < I.actWReal k := by
  unfold actWReal
  have h1 : (0 : ℝ) < I.actWNum k := by exact_mod_cast I.actWNum_pos k
  have h2 : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  exact div_pos h1 h2

theorem Valid.matrix_posDef {I : SDDInstance} (h : I.Valid) : I.matrix.PosDef :=
  groundedLaplacian_posDef h.gReal_pos I.tail I.head h.wReal_nonneg

theorem Valid.spectral_bounds {I : SDDInstance} (h : I.Valid) (z : Fin I.n → ℝ) :
    ((1 : ℝ) / I.D_M) * l2Sq z ≤ energySq I.matrix z ∧
      energySq I.matrix z ≤ ((I.Λ_num : ℝ) / I.D_M) * l2Sq z := by
  have hDM : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  have hb := groundedLaplacian_bounds (g := I.gReal)
    (g_min := (1 : ℝ) / I.D_M)
    (g_max := (I.gMaxNum : ℝ) / I.D_M)
    (w_max := (I.wMaxNum : ℝ) / I.D_M)
    (fun v => div_le_div_of_nonneg_right (by exact_mod_cast h.gNum_pos v) (le_of_lt hDM))
    (fun v => div_le_div_of_nonneg_right (by exact_mod_cast I.gNum_le_gMaxNum v) (le_of_lt hDM))
    I.tail I.head h.wReal_nonneg
    (fun e => div_le_div_of_nonneg_right (by exact_mod_cast I.wNum_le_wMaxNum e) (le_of_lt hDM)) z
  refine ⟨hb.1, hb.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (l2Sq_nonneg z)
  have hrew : (I.gMaxNum : ℝ) / I.D_M + 2 * (I.m : ℝ) * ((I.wMaxNum : ℝ) / I.D_M) =
      ((I.gMaxNum : ℝ) + 2 * (I.m : ℝ) * (I.wMaxNum : ℝ)) / I.D_M := by ring
  rw [hrew]
  apply div_le_div_of_nonneg_right _ (le_of_lt hDM)
  unfold Λ_num
  push_cast
  linarith

/-- Flat section encoding of `SDDInstance` into `List (List (List ℕ))`:
- Section 0: `[[n, m, D_M, D_b, D_acc, iters]]`
- Section 1: `n` rows `[gNum v, bPos v, bNeg v]`
- Section 2: `m` rows `[tail e, head e, wNum e]`. -/
def sections : List (List (List ℕ)) :=
  [ [[I.n, I.m, I.D_M, I.D_b, I.D_acc, I.iters]],
    List.ofFn fun v => [I.gNum v, I.bPos v, I.bNeg v],
    List.ofFn fun e => [(I.tail e).val, (I.head e).val, I.wNum e] ]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, DM, Db, Da, it, t, h, g, w, bp, bn⟩
    ⟨n', m', DM', Db', Da', it', t', h', g', w', bp', bn'⟩ heq
  simp only [sections, List.cons.injEq, and_true] at heq
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hv, he⟩ := heq
  have hv := List.ofFn_injective hv
  have he := List.ofFn_injective he
  have hg : g = g' := funext fun v => by
    have := congrFun hv v; simp only [List.cons.injEq, and_true] at this; exact this.1
  have hbp : bp = bp' := funext fun v => by
    have := congrFun hv v; simp only [List.cons.injEq, and_true] at this; exact this.2.1
  have hbn : bn = bn' := funext fun v => by
    have := congrFun hv v; simp only [List.cons.injEq, and_true] at this; exact this.2.2
  have ht : t = t' := funext fun e => Fin.ext (by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have hh : h = h' := funext fun e => Fin.ext (by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.2.1)
  have hw : w = w' := funext fun e => by
    have := congrFun he e; simp only [List.cons.injEq, and_true] at this; exact this.2.2
  subst hg hbp hbn ht hh hw
  rfl

/-- Trivial valid 1-vertex, 0-edge witness for `PublicInput SDDInput`. -/
def witnessData : SDDInstance where
  n := 1
  m := 0
  D_M := 1
  D_b := 1
  D_acc := 1
  iters := 4
  tail := Fin.elim0
  head := Fin.elim0
  gNum := fun _ => 1
  wNum := Fin.elim0
  bPos := fun _ => 0
  bNeg := fun _ => 0

theorem witnessData_valid : witnessData.Valid where
  n_pos := le_rfl
  D_M_pos := le_rfl
  D_b_pos := le_rfl
  D_acc_pos := le_rfl
  gNum_pos := fun _ => le_rfl
  iters_ge := by decide

/-- Exact flat length of `Code.encode (Value := ℕ) I.sections`. -/
theorem encode_length :
    (Formalgo.Code.encode (Value := ℕ) I.sections).length = 11 + 4 * I.n + 4 * I.m := by
  rw [code_encode_sections]
  unfold sections encodeSec
  simp only [List.length_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_nil]
  have h1 : ((List.ofFn fun v : Fin I.n => [I.gNum v, I.bPos v, I.bNeg v]).flatMap
      (fun r => r.length :: r)).length = I.n * 4 :=
    flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have h2 : ((List.ofFn fun e : Fin I.m => [(I.tail e).val, (I.head e).val, I.wNum e]).flatMap
      (fun r => r.length :: r)).length = I.m * 4 :=
    flatMap_ofFn_uniform_length _ (fun _ => rfl)
  rw [h1, h2]
  omega

/-- Exact header reads from `Code.encode (Value := ℕ) I.sections`. -/
theorem header_getD :
    let s := Formalgo.Code.encode (Value := ℕ) I.sections
    s.getD 3 0 = I.n ∧ s.getD 4 0 = I.m ∧ s.getD 5 0 = I.D_M ∧
      s.getD 6 0 = I.D_b ∧ s.getD 7 0 = I.D_acc ∧ s.getD 8 0 = I.iters := by
  intro s
  have hs : s = 3 :: 1 :: 6 :: I.n :: I.m :: I.D_M :: I.D_b :: I.D_acc :: I.iters ::
      (encodeSec (List.ofFn fun v : Fin I.n => [I.gNum v, I.bPos v, I.bNeg v]) ++
       encodeSec (List.ofFn fun e : Fin I.m => [(I.tail e).val, (I.head e).val, I.wNum e])) := by
    change Formalgo.Code.encode (Value := ℕ) I.sections = _
    rw [code_encode_sections]
    simp [sections, encodeSec]
  rw [hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact vertex-row reads from `Code.encode (Value := ℕ) I.sections`. -/
theorem vertex_getD (v : Fin I.n) :
    let s := Formalgo.Code.encode (Value := ℕ) I.sections
    let o := 10 + 4 * v.val
    s.getD (o + 1) 0 = I.gNum v ∧ s.getD (o + 2) 0 = I.bPos v ∧ s.getD (o + 3) 0 = I.bNeg v := by
  intro s o
  have hs : s = 3 :: 1 :: 6 :: I.n :: I.m :: I.D_M :: I.D_b :: I.D_acc :: I.iters :: I.n ::
      (((List.ofFn fun u : Fin I.n => [I.gNum u, I.bPos u, I.bNeg u]).flatMap
          (fun r => r.length :: r)) ++
       encodeSec (List.ofFn fun e : Fin I.m => [(I.tail e).val, (I.head e).val, I.wNum e])) := by
    change Formalgo.Code.encode (Value := ℕ) I.sections = _
    rw [code_encode_sections]
    simp [sections, encodeSec]
  have hrow (j : ℕ) (hj : j < 3) :
      s.getD (10 + 4 * v.val + 1 + j) 0 = ([I.gNum v, I.bPos v, I.bNeg v]).getD j 0 := by
    rw [hs]
    have hidx : 10 + 4 * v.val + 1 + j = (v.val * 4 + 1 + j) + 10 := by omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hlen : ((List.ofFn fun u : Fin I.n => [I.gNum u, I.bPos u, I.bNeg u]).flatMap
        (fun r => r.length :: r)).length = I.n * 4 :=
      flatMap_ofFn_uniform_length _ (fun _ => rfl)
    have hlt : v.val * 4 + 1 + j <
        ((List.ofFn fun u : Fin I.n => [I.gNum u, I.bPos u, I.bNeg u]).flatMap
          (fun r => r.length :: r)).length := by
      rw [hlen]
      have hv := v.isLt
      have : v.val * 4 + 4 ≤ I.n * 4 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 4 (by omega)
      omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD (fun u : Fin I.n => [I.gNum u, I.bPos u, I.bNeg u])
      (fun _ => rfl) v j hj
  refine ⟨?_, ?_, ?_⟩
  · simpa [o] using hrow 0 (by decide)
  · simpa [o] using hrow 1 (by decide)
  · simpa [o] using hrow 2 (by decide)

/-- Exact edge-row reads from `Code.encode (Value := ℕ) I.sections`. -/
theorem edge_getD (e : Fin I.m) :
    let s := Formalgo.Code.encode (Value := ℕ) I.sections
    let o := 11 + 4 * I.n + 4 * e.val
    s.getD (o + 1) 0 = (I.tail e).val ∧
      s.getD (o + 2) 0 = (I.head e).val ∧
      s.getD (o + 3) 0 = I.wNum e := by
  intro s o
  have hs : s = 3 :: 1 :: 6 :: I.n :: I.m :: I.D_M :: I.D_b :: I.D_acc :: I.iters :: I.n ::
      (((List.ofFn fun u : Fin I.n => [I.gNum u, I.bPos u, I.bNeg u]).flatMap
          (fun r => r.length :: r)) ++
       (I.m :: ((List.ofFn fun e' : Fin I.m =>
          [(I.tail e').val, (I.head e').val, I.wNum e']).flatMap
          (fun r => r.length :: r)))) := by
    change Formalgo.Code.encode (Value := ℕ) I.sections = _
    rw [code_encode_sections]
    simp [sections, encodeSec]
  have hlenV : ((List.ofFn fun u : Fin I.n => [I.gNum u, I.bPos u, I.bNeg u]).flatMap
      (fun r => r.length :: r)).length = I.n * 4 :=
    flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hrow (j : ℕ) (hj : j < 3) :
      s.getD (11 + 4 * I.n + 4 * e.val + 1 + j) 0 =
        ([(I.tail e).val, (I.head e).val, I.wNum e]).getD j 0 := by
    rw [hs]
    have hidx : 11 + 4 * I.n + 4 * e.val + 1 + j = (I.n * 4 + (e.val * 4 + 1 + j + 1)) + 10 := by
      omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hge : ((List.ofFn fun u : Fin I.n => [I.gNum u, I.bPos u, I.bNeg u]).flatMap
        (fun r => r.length :: r)).length ≤ I.n * 4 + (e.val * 4 + 1 + j + 1) := by
      rw [hlenV]; omega
    rw [List.getElem?_append_right hge, hlenV, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD
      (fun e' : Fin I.m => [(I.tail e').val, (I.head e').val, I.wNum e'])
      (fun _ => rfl) e j hj
  refine ⟨?_, ?_, ?_⟩
  · simpa [o] using hrow 0 (by decide)
  · simpa [o] using hrow 1 (by decide)
  · simpa [o] using hrow 2 (by decide)

/-- Every word in `Code.encode (Value := ℕ) I.sections` is bounded by `6 + 4 * I.R`. -/
theorem encode_metric_le :
    inputMetric (Formalgo.Code.encode (Value := ℕ) I.sections) ≤ 12 + 4 * I.R := by
  apply Engine.WordMetric.metric_le
  · rw [Engine.WordMetric.list_iff]
    refine ⟨?_, ?_⟩
    · rw [encode_length]; unfold R; omega
    · intro w hw
      rw [Engine.WordMetric.nat_iff]
      rw [code_encode_sections] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [sections]; omega
      · obtain ⟨sec, hsec, hw⟩ := List.mem_flatMap.mp hw
        unfold encodeSec at hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp only [sections, List.mem_cons, List.mem_nil_iff, or_false] at hsec
          rcases hsec with rfl | rfl | rfl
          · simp; omega
          · simp only [List.length_ofFn]; unfold R; omega
          · simp only [List.length_ofFn]; unfold R; omega
        · obtain ⟨row, hrow, hw⟩ := List.mem_flatMap.mp hw
          simp only [sections, List.mem_cons, List.mem_nil_iff, or_false] at hsec
          rcases hsec with rfl | rfl | rfl
          · simp only [List.mem_singleton] at hrow
            subst hrow
            simp only [List.mem_cons, List.mem_nil_iff, List.length_cons, List.length_nil,
              or_false] at hw
            unfold R
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hrow
            simp only [List.mem_cons, List.mem_nil_iff, List.length_cons, List.length_nil,
              or_false] at hw
            have hg := I.gNum_le_gMaxNum v
            have hbp := I.bPos_le_bMaxNum v
            have hbn := I.bNeg_le_bMaxNum v
            unfold R
            rcases hw with rfl | rfl | rfl | rfl <;> omega
          · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hrow
            simp only [List.mem_cons, List.mem_nil_iff, List.length_cons, List.length_nil,
              or_false] at hw
            have ht := (I.tail e).isLt
            have hh := (I.head e).isLt
            have hwe := I.wNum_le_wMaxNum e
            unfold R
            rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rw [code_encode_list_nat, List.length_cons, encode_length]
    unfold R; omega

end SDDInstance

/-- Public valid SDD input subtype. -/
abbrev SDDInput := { I : SDDInstance // I.Valid }

instance : PublicInput SDDInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (SDDInstance.sections_injective h)
  witness := ⟨SDDInstance.witnessData, SDDInstance.witnessData_valid⟩
  R x := x.1.R
  size x := (x.1.n + x.1.m + 1) * (x.1.iters + 1)

/-- Acceptance specification for the compiled Word-RAM SDD solver:
returns a vector `y.price : Fin x.1.n → ℝ` over an `O(log R)`-bit denominator `y.2.1`
satisfying `‖y.price - M⁻¹ b‖_M ≤ δ_vec`. -/
def SDDInput.accepts (x : SDDInput) (y : Output) : Prop :=
  0 < y.2.1 ∧ y.2.1 ≤ 20 * x.1.R ^ 5 ∧ y.2.2.2.length = x.1.n ∧
    energyNorm x.1.matrix (y.price - x.1.zStar) ≤ x.1.deltaVec

/-! ## 2. 4-Gate `.div` Quadratic Block Cost (`f_a² / (2 w_a)`) -/

section QuadCircuit

/-- 4-gate DAG computing `(x B)² / (c_num / U)`:
- Gate 0: `.input B`
- Gate 1: `.mul 0 0` (`(x B)²`)
- Gate 2: `.constant (c_num / U)` (`2 * w_a`)
- Gate 3: `.div 1 2` (`(x B)² / (2 * w_a)`). -/
noncomputable def sddQuadDAG (J : ℕ) (B : Fin J) (c_num U : ℕ) : Circuit.DAG J 4 :=
  ((((Circuit.DAG.empty.snoc (.input B)).snoc
      (.mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
      (.constant ((c_num : ℝ) / U) (by positivity))).snoc
      (.div ⟨1, by omega⟩ ⟨2, by omega⟩))

/-- 4-gate rational circuit computing `(x B)² / (c_num / U)`. -/
noncomputable def sddQuadCircuit (J : ℕ) (B : Fin J) (c_num U : ℕ) : Circuit J where
  size := 4
  dag := sddQuadDAG J B c_num U
  out := ⟨3, by omega⟩

theorem sddQuadCircuit_cost_eq (J : ℕ) (B : Fin J) (c_num U : ℕ) (x : Fin J → ℝ) :
    (sddQuadCircuit J B c_num U).cost x = (x B) ^ 2 / ((c_num : ℝ) / U) := by
  simp [sddQuadCircuit, sddQuadDAG, Circuit.cost, Circuit.DAG.values, Circuit.Gate.eval, sq]

theorem sddQuadCircuit_safe (J : ℕ) (B : Fin J) {c_num U : ℕ}
    (hc : 0 < c_num) (hU : 0 < U) :
    (sddQuadCircuit J B c_num U).SafeAtZero := by
  simp only [sddQuadCircuit, sddQuadDAG, Circuit.SafeAtZero, Circuit.DAG.Defined,
    Circuit.Gate.Defined, Circuit.DAG.values, Circuit.Gate.eval, true_and]
  have h1 : (0 : ℝ) < c_num := by exact_mod_cast hc
  have h2 : (0 : ℝ) < U := by exact_mod_cast hU
  exact ne_of_gt (div_pos h1 h2)

theorem sddQuadCircuit_supported (J : ℕ) (B : Fin J) (c_num U : ℕ) :
    (sddQuadCircuit J B c_num U).Supported { j : Fin J | id j = B } := by
  simp [sddQuadCircuit, sddQuadDAG, Circuit.Supported, Circuit.DAG.Supported,
    Circuit.Gate.Supported]

theorem sddQuadCircuit_convex (J : ℕ) (B : Fin J) {c_num U : ℕ}
    (hc : 0 < c_num) (hU : 0 < U) :
    ConvexOn ℝ (Nonneg J) (sddQuadCircuit J B c_num U).cost := by
  have hpos : (0 : ℝ) < (c_num : ℝ) / U :=
    div_pos (by exact_mod_cast hc) (by exact_mod_cast hU)
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  · intro x _ y _ a b ha hb hab
    simp only [sddQuadCircuit_cost_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : (a * x B + b * y B) ^ 2 ≤ a * (x B) ^ 2 + b * (y B) ^ 2 := by
      have hident : a * (x B) ^ 2 + b * (y B) ^ 2 - (a * x B + b * y B) ^ 2 =
          a * b * (x B - y B) ^ 2 := by
        have h1 : a = 1 - b := by linarith
        rw [h1]; ring
      have hnn : 0 ≤ a * b * (x B - y B) ^ 2 := by positivity
      linarith
    have hdiv := div_le_div_of_nonneg_right hsq (le_of_lt hpos)
    calc
      (a * x B + b * y B) ^ 2 / ((c_num : ℝ) / U)
          ≤ (a * (x B) ^ 2 + b * (y B) ^ 2) / ((c_num : ℝ) / U) := hdiv
      _ = a * ((x B) ^ 2 / ((c_num : ℝ) / U)) + b * ((y B) ^ 2 / ((c_num : ℝ) / U)) := by ring

/-- `BlockCost` package for the 4-gate `.div` quadratic arc cost `(x B)² / (2 w_B)`. -/
noncomputable def sddQuadBlockCost (J : ℕ) (B : Fin J) {c_num U : ℕ}
    (hc : 0 < c_num) (hU : 0 < U) : Circuit.BlockCost (id : Fin J → Fin J) B where
  circuit := sddQuadCircuit J B c_num U
  safe := sddQuadCircuit_safe J B hc hU
  support := sddQuadCircuit_supported J B c_num U
  convex := sddQuadCircuit_convex J B hc hU

theorem sddQuadCircuit_formalDegree (J : ℕ) (B : Fin J) (c_num U : ℕ) :
    (sddQuadCircuit J B c_num U).formalDegree = 3 := by
  simp [sddQuadCircuit, sddQuadDAG, Circuit.formalDegree, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem sddQuadCircuit_degrees_le (J : ℕ) (B : Fin J) (c_num U : ℕ) (i : Fin 4) :
    (sddQuadDAG J B c_num U).degrees[i.val] ≤ 3 := by
  fin_cases i <;> simp [sddQuadDAG, Circuit.DAG.degrees, Circuit.Gate.degree]

theorem sddQuadDAG_gridConstants (J : ℕ) (B : Fin J) {c_num U : ℕ} (hle : c_num ≤ U ^ 2) :
    GridConstants U (sddQuadDAG J B c_num U) := by
  refine ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨c_num, hle, rfl⟩⟩, trivial⟩

/-- Exact row table of `sddQuadCircuit` under `circuitRows U`. -/
theorem sddQuadCircuit_rows_eq (J : ℕ) (B : Fin J) (c_num : ℕ) {U : ℕ} (hU : 0 < U) :
    circuitRows U (sddQuadCircuit J B c_num U) =
      [[3], [0, B.val, 0], [3, 0, 0], [1, c_num, 0], [4, 1, 2]] := by
  have hU' : (U : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hU
  simp only [circuitRows, sddQuadCircuit, sddQuadDAG, gateRows, gateRow, List.nil_append,
    List.cons_append]
  rw [div_mul_cancel₀ _ hU', Nat.floor_natCast]

/-- Exact 19-word flat encoding of one 4-gate quadratic circuit section. -/
theorem sddQuadCircuit_encodeSec_eq (J : ℕ) (B : Fin J) (c_num : ℕ) {U : ℕ} (hU : 0 < U) :
    encodeSec (circuitRows U (sddQuadCircuit J B c_num U)) =
      [5, 1, 3, 3, 0, B.val, 0, 3, 3, 0, 0, 3, 1, c_num, 0, 3, 4, 1, 2] := by
  rw [sddQuadCircuit_rows_eq J B c_num hU]
  rfl

end QuadCircuit

/-! ## 3. One-Step Bidirected Electrical-Flow `CircData` (`sddStepCircData`) -/

namespace SDDInstance

variable (I : SDDInstance)

/-- Box bound `M_box ≥ max(12, √(4 (K₀ + 1) w_max))`. -/
def stepMBox : ℕ := max 12 (2 * (5 * I.n + I.mPos + 1) * I.W_max + 2)

/-- Scaling multiplier `U_mult` covering `M_box`, `32 Λ_num`, `K₀`, `2 W_max`, `n`, and `R`. -/
def stepUMult : ℕ :=
  max (max I.stepMBox (32 * I.Λ_num))
    (max ((5 * I.n + I.mPos) * I.D_M) (max (2 * I.W_max) I.R))

/-- Common denominator `U = 16 * D_M * Q_r * U_mult` for one `CircData` step. -/
def stepU : ℕ := 16 * I.D_M * I.Q_r * I.stepUMult

/-- Accuracy numerator `eps = U / 16` (`eps / U = 1 / 16`). -/
def stepEps : ℕ := I.D_M * I.Q_r * I.stepUMult

/-- Exact quotient `U / D_M`. -/
def stepUOverDM : ℕ := 16 * I.Q_r * I.stepUMult

/-- Exact quotient `U / Q_r`. -/
def stepUOverQr : ℕ := 16 * I.D_M * I.stepUMult

/-- Number of vertices `n + 1` in the grounded bidirected network (`n` is `⋆`). -/
abbrev stepN : ℕ := I.n + 1

/-- Number of arcs `2 * n + 2 * m⁺` in the grounded bidirected network. -/
abbrev stepM : ℕ := 2 * I.n + 2 * I.mPos

theorem stepU_eq_16_eps : I.stepU = 16 * I.stepEps := by
  unfold stepU stepEps; ring

theorem stepU_eq_DM_mul : I.stepU = I.D_M * I.stepUOverDM := by
  unfold stepU stepUOverDM; ring

theorem stepU_eq_Qr_mul : I.stepU = I.Q_r * I.stepUOverQr := by
  unfold stepU stepUOverQr; ring

theorem Valid.stepUMult_pos {I : SDDInstance} (_h : I.Valid) : 1 ≤ I.stepUMult := by
  have : 12 ≤ I.stepMBox := le_max_left _ _
  have : I.stepMBox ≤ I.stepUMult := (le_max_left _ _).trans (le_max_left _ _)
  omega

theorem Valid.stepEps_pos {I : SDDInstance} (h : I.Valid) : 1 ≤ I.stepEps := by
  unfold stepEps
  exact Nat.mul_pos (Nat.mul_pos h.D_M_pos h.Q_r_pos) h.stepUMult_pos

theorem Valid.stepU_pos {I : SDDInstance} (h : I.Valid) : 1 ≤ I.stepU := by
  rw [stepU_eq_16_eps]; have := h.stepEps_pos; omega

theorem Valid.stepUOverDM_pos {I : SDDInstance} (h : I.Valid) : 1 ≤ I.stepUOverDM := by
  unfold stepUOverDM
  have h2 := h.Q_r_pos; have h3 := h.stepUMult_pos
  nlinarith

theorem Valid.stepU_ge_UMult {I : SDDInstance} (h : I.Valid) : I.stepUMult ≤ I.stepU := by
  unfold stepU
  have h1 : 1 ≤ 16 * I.D_M * I.Q_r := by
    have := h.D_M_pos; have := h.Q_r_pos; nlinarith
  exact Nat.le_mul_of_pos_left _ h1

theorem Valid.stepMBox_le_U {I : SDDInstance} (h : I.Valid) : I.stepMBox ≤ I.stepU :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans h.stepU_ge_UMult

theorem Valid.step_32Λ_le_U {I : SDDInstance} (h : I.Valid) : 32 * I.Λ_num ≤ I.stepU :=
  ((le_max_right _ _).trans (le_max_left _ _)).trans h.stepU_ge_UMult

theorem Valid.step_K0_le_U {I : SDDInstance} (h : I.Valid) : (5 * I.n + I.mPos) * I.D_M ≤ I.stepU :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans h.stepU_ge_UMult

theorem Valid.step_2W_le_U {I : SDDInstance} (h : I.Valid) : 2 * I.W_max ≤ I.stepU :=
  (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h.stepU_ge_UMult

theorem Valid.step_R_le_U {I : SDDInstance} (h : I.Valid) : I.R ≤ I.stepU :=
  (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h.stepU_ge_UMult

theorem Valid.step_n_le_U {I : SDDInstance} (h : I.Valid) : I.n ≤ I.stepU := by
  have : I.n ≤ I.R := by unfold R; omega
  exact this.trans h.step_R_le_U

/-- Polynomial upper bound `stepU ≤ 2000000 * R ^ 6`. -/
theorem Valid.stepU_poly {I : SDDInstance} (h : I.Valid) : I.stepU ≤ 2000000 * I.R ^ 6 := by
  have hR2 : 2 ≤ I.R := h.R_ge_two
  have hn : I.n ≤ I.R := by unfold R; omega
  have hm : I.m ≤ I.R := by unfold R; omega
  have hmP : I.mPos ≤ I.R := I.mPos_le.trans hm
  have hDM : I.D_M ≤ I.R := by unfold R; omega
  have hg : I.gMaxNum ≤ I.R := by unfold R; omega
  have hw : I.wMaxNum ≤ I.R := by unfold R; omega
  have hW : I.W_max ≤ I.R := by unfold W_max; omega
  have hΛ : I.Λ_num ≤ 4 * I.R ^ 2 := by
    unfold Λ_num
    nlinarith
  have hQr : I.Q_r ≤ 400 * I.R ^ 3 := by
    unfold Q_r
    calc 100 * I.n * I.Λ_num ≤ 100 * I.R * (4 * I.R ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 100 hn) hΛ
      _ = 400 * I.R ^ 3 := by ring
  have hMbox : I.stepMBox ≤ 20 * I.R ^ 2 := by
    unfold stepMBox
    have h1 : 2 * (5 * I.n + I.mPos + 1) * I.W_max + 2 ≤ 20 * I.R ^ 2 := by
      have hsum : 5 * I.n + I.mPos + 1 ≤ 7 * I.R := by omega
      calc 2 * (5 * I.n + I.mPos + 1) * I.W_max + 2
          ≤ 2 * (7 * I.R) * I.R + 2 := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsum) hW
            omega
        _ = 14 * I.R ^ 2 + 2 := by ring
        _ ≤ 20 * I.R ^ 2 := by nlinarith
    have h2 : 12 ≤ 20 * I.R ^ 2 := by nlinarith
    exact max_le h2 h1
  have hUMult : I.stepUMult ≤ 128 * I.R ^ 2 := by
    unfold stepUMult
    have h1 : 32 * I.Λ_num ≤ 128 * I.R ^ 2 := by omega
    have h2 : (5 * I.n + I.mPos) * I.D_M ≤ 128 * I.R ^ 2 := by
      have : 5 * I.n + I.mPos ≤ 6 * I.R := by omega
      calc (5 * I.n + I.mPos) * I.D_M ≤ (6 * I.R) * I.R := Nat.mul_le_mul this hDM
        _ = 6 * I.R ^ 2 := by ring
        _ ≤ 128 * I.R ^ 2 := by nlinarith
    have h3 : 2 * I.W_max ≤ 128 * I.R ^ 2 := by nlinarith
    have h4 : I.R ≤ 128 * I.R ^ 2 := by nlinarith
    exact max_le (max_le (hMbox.trans (by nlinarith)) h1) (max_le h2 (max_le h3 h4))
  unfold stepU
  calc 16 * I.D_M * I.Q_r * I.stepUMult
      ≤ 16 * I.R * (400 * I.R ^ 3) * (128 * I.R ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hDM) hQr) hUMult
    _ = 819200 * I.R ^ 6 := by ring
    _ ≤ 2000000 * I.R ^ 6 := by omega

/-- Arc tail index in `Fin (n + 1)` (`n` is the ground vertex `⋆`):
- `[0, n)`: ground-in `⋆ → v`
- `[n, 2n)`: ground-out `v → ⋆`
- `[2n, 2n + m⁺)`: forward `actTail k → actHead k`
- `[2n + m⁺, 2n + 2m⁺)`: backward `actHead k → actTail k`. -/
def stepTail (e : Fin I.stepM) : Fin I.stepN :=
  if h1 : e.val < I.n then ⟨I.n, by dsimp only [stepN]; omega⟩
  else if h2 : e.val < 2 * I.n then ⟨e.val - I.n, by dsimp only [stepN]; omega⟩
  else if h3 : e.val < 2 * I.n + I.mPos then
    ⟨(I.actTail ⟨e.val - 2 * I.n, by omega⟩).val,
      lt_trans (I.actTail _).isLt (by dsimp only [stepN]; omega)⟩
  else
    ⟨(I.actHead ⟨e.val - (2 * I.n + I.mPos), by have he := e.isLt; dsimp only [stepM] at he; omega⟩).val,
      lt_trans (I.actHead _).isLt (by dsimp only [stepN]; omega)⟩

/-- Arc head index in `Fin (n + 1)`. -/
def stepHead (e : Fin I.stepM) : Fin I.stepN :=
  if h1 : e.val < I.n then ⟨e.val, by dsimp only [stepN]; omega⟩
  else if h2 : e.val < 2 * I.n then ⟨I.n, by dsimp only [stepN]; omega⟩
  else if h3 : e.val < 2 * I.n + I.mPos then
    ⟨(I.actHead ⟨e.val - 2 * I.n, by omega⟩).val,
      lt_trans (I.actHead _).isLt (by dsimp only [stepN]; omega)⟩
  else
    ⟨(I.actTail ⟨e.val - (2 * I.n + I.mPos), by have he := e.isLt; dsimp only [stepM] at he; omega⟩).val,
      lt_trans (I.actTail _).isLt (by dsimp only [stepN]; omega)⟩

/-- Arc conductance numerator (in units of `1 / D_M`). -/
def stepCondNum (e : Fin I.stepM) : ℕ :=
  if h1 : e.val < I.n then I.gNum ⟨e.val, h1⟩
  else if h2 : e.val < 2 * I.n then I.gNum ⟨e.val - I.n, by omega⟩
  else if h3 : e.val < 2 * I.n + I.mPos then I.actWNum ⟨e.val - 2 * I.n, by omega⟩
  else I.actWNum ⟨e.val - (2 * I.n + I.mPos), by have he := e.isLt; dsimp only [stepM] at he; omega⟩

/-- Real arc conductance `w_a = stepCondNum e / D_M`. -/
noncomputable def stepCondReal (e : Fin I.stepM) : ℝ := (I.stepCondNum e : ℝ) / I.D_M

/-- Circuit denominator constant numerator `c_e = 2 * stepCondNum e * (U / D_M)`
representing `2 * w_a = c_e / U`. -/
def stepConstNum (e : Fin I.stepM) : ℕ := 2 * I.stepCondNum e * I.stepUOverDM

theorem Valid.stepCondNum_pos {I : SDDInstance} (h : I.Valid) (e : Fin I.stepM) :
    1 ≤ I.stepCondNum e := by
  unfold stepCondNum
  split_ifs
  · exact h.gNum_pos _
  · exact h.gNum_pos _
  · exact I.actWNum_pos _
  · exact I.actWNum_pos _

theorem stepCondNum_le_W_max (e : Fin I.stepM) : I.stepCondNum e ≤ I.W_max := by
  unfold stepCondNum W_max
  split_ifs
  · exact ((I.gNum_le_gMaxNum _).trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact ((I.gNum_le_gMaxNum _).trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact ((I.actWNum_le_wMaxNum _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((I.actWNum_le_wMaxNum _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem Valid.stepConstNum_pos {I : SDDInstance} (h : I.Valid) (e : Fin I.stepM) :
    0 < I.stepConstNum e := by
  unfold stepConstNum
  have h1 := h.stepCondNum_pos e
  have h2 := h.stepUOverDM_pos
  nlinarith

theorem Valid.stepConstNum_le_U_sq {I : SDDInstance} (h : I.Valid) (e : Fin I.stepM) :
    I.stepConstNum e ≤ I.stepU ^ 2 := by
  unfold stepConstNum
  have h1 : 2 * I.stepCondNum e ≤ I.stepU :=
    (Nat.mul_le_mul_left 2 (I.stepCondNum_le_W_max e)).trans h.step_2W_le_U
  have h2 : I.stepUOverDM ≤ I.stepU := by
    rw [stepU_eq_DM_mul]; exact Nat.le_mul_of_pos_left _ h.D_M_pos
  calc 2 * I.stepCondNum e * I.stepUOverDM ≤ I.stepU * I.stepU := Nat.mul_le_mul h1 h2
    _ = I.stepU ^ 2 := by ring

theorem Valid.stepConstReal_eq {I : SDDInstance} (h : I.Valid) (e : Fin I.stepM) :
    (I.stepConstNum e : ℝ) / I.stepU = 2 * I.stepCondReal e := by
  unfold stepConstNum stepCondReal
  rw [stepU_eq_DM_mul]
  push_cast
  have hDM : (I.D_M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_M_pos
  have hq : (I.stepUOverDM : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.stepUOverDM_pos
  field_simp [hDM, hq]

/-- Valid snapped normalized residual on the `Q_r`-grid:
`r_grid(v) = (rGridPos v - rGridNeg v) / Q_r` with `|r_grid v| ≤ 1` and disjoint signs. -/
structure ValidGridResidual (rGridPos rGridNeg : Fin I.n → ℕ) : Prop where
  pos_le : ∀ v, rGridPos v ≤ I.Q_r
  neg_le : ∀ v, rGridNeg v ≤ I.Q_r
  disjoint : ∀ v, rGridPos v = 0 ∨ rGridNeg v = 0

/-- Real vector `r_grid(v) = (rGridPos v - rGridNeg v) / Q_r`. -/
noncomputable def rGridReal (rGridPos rGridNeg : Fin I.n → ℕ) (v : Fin I.n) : ℝ :=
  ((rGridPos v : ℝ) - rGridNeg v) / I.Q_r

theorem rGridReal_abs_le_one (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) (v : Fin I.n) :
    |I.rGridReal rGridPos rGridNeg v| ≤ 1 := by
  unfold rGridReal
  have hQr : (0 : ℝ) < I.Q_r := by exact_mod_cast h.Q_r_pos
  rw [abs_div, abs_of_pos hQr, div_le_one hQr]
  have hp : (rGridPos v : ℝ) ≤ I.Q_r := by exact_mod_cast hr.pos_le v
  have hn : (rGridNeg v : ℝ) ≤ I.Q_r := by exact_mod_cast hr.neg_le v
  rcases hr.disjoint v with h0 | h0
  · rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hn
  · rw [h0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hp

/-- Integer starting flow numerator (over `U`) for arc `e`:
- ground-in `⋆ → v`: `U + rGridPos v * (U / Q_r)` (in `[U, 2 U]`)
- ground-out `v → ⋆`: `U + rGridNeg v * (U / Q_r)` (in `[U, 2 U]`)
- graph arcs: `U`. -/
def stepStartNum (rGridPos rGridNeg : Fin I.n → ℕ) (e : Fin I.stepM) : ℕ :=
  if h1 : e.val < I.n then I.stepU + rGridPos ⟨e.val, h1⟩ * I.stepUOverQr
  else if h2 : e.val < 2 * I.n then I.stepU + rGridNeg ⟨e.val - I.n, by omega⟩ * I.stepUOverQr
  else I.stepU

/-- Integer signed demand numerator (over `U`) at vertex `v : Fin (n + 1)`. -/
def stepDemand (rGridPos rGridNeg : Fin I.n → ℕ) (v : Fin I.stepN) : ℤ :=
  if h1 : v.val < I.n then
    (((rGridPos ⟨v.val, h1⟩ : ℤ) - (rGridNeg ⟨v.val, h1⟩ : ℤ)) * (I.stepUOverQr : ℤ))
  else
    -(∑ u : Fin I.n,
      (((rGridPos u : ℤ) - (rGridNeg u : ℤ)) * (I.stepUOverQr : ℤ)))

/-- Bidirected 4-gate `.div` `CircData` for one iterative-refinement step. -/
noncomputable def stepCircData (h : I.Valid) (rGridPos rGridNeg : Fin I.n → ℕ) : CircData where
  n := I.stepN
  m := I.stepM
  U := I.stepU
  eps := I.stepEps
  delta := 1
  tail := I.stepTail
  head := I.stepHead
  lower := fun _ => 0
  upper := fun _ => (I.stepMBox * I.stepU : ℕ)
  start := fun e => (I.stepStartNum rGridPos rGridNeg e : ℤ)
  demand := I.stepDemand rGridPos rGridNeg
  J := I.stepM
  K := I.stepM
  group := id
  coeff := fun _ => I.stepU
  block := id
  cost := fun B => sddQuadBlockCost I.stepM B (h.stepConstNum_pos B) h.stepU_pos

/-- Exact decomposition of a sum over `Fin I.stepM` into the 4 arc families. -/
theorem sum_stepM {α : Type*} [AddCommMonoid α] (f : Fin I.stepM → α) :
    ∑ e : Fin I.stepM, f e =
      (∑ v : Fin I.n, f ⟨v.val, by unfold stepM; omega⟩) +
      (∑ v : Fin I.n, f ⟨I.n + v.val, by unfold stepM; omega⟩) +
      (∑ k : Fin I.mPos, f ⟨2 * I.n + k.val, by unfold stepM; omega⟩) +
      (∑ k : Fin I.mPos, f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩) := by
  have h1 : ∀ a b (g : Fin (a + b) → α),
      ∑ x : Fin (a + b), g x =
        (∑ x : Fin a, g ⟨x.val, by omega⟩) + ∑ x : Fin b, g ⟨a + x.val, by omega⟩ := by
    intro a b g
    simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add g
  have hcast : ∀ {a b : ℕ} (hab : a = b) (g : Fin a → α),
      ∑ x : Fin a, g x = ∑ x : Fin b, g ⟨x.val, by omega⟩ := by
    intro a b hab g; subst hab; rfl
  rw [hcast (show I.stepM = ((I.n + I.n) + I.mPos) + I.mPos by unfold stepM; omega)]
  rw [h1 ((I.n + I.n) + I.mPos) I.mPos]
  rw [h1 (I.n + I.n) I.mPos]
  rw [h1 I.n I.n]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · apply Finset.sum_congr rfl; intro k _
    congr 1; ext; dsimp; omega
  · apply Finset.sum_congr rfl; intro k _
    congr 1; ext; dsimp; omega

/-- Helper: inflow at vertex `v` of any flow on `stepCircData`. -/
theorem stepGraph_inflow_eq {α : Type*} [AddCommGroup α] (f : Fin I.stepM → α) (u : Fin I.stepN) :
    (⟨I.stepTail, I.stepHead⟩ : Digraph I.stepN I.stepM).inflow f u =
      if hu : u.val < I.n then
        let v : Fin I.n := ⟨u.val, hu⟩
        (f ⟨v.val, by unfold stepM; omega⟩ - f ⟨I.n + v.val, by unfold stepM; omega⟩) +
        (∑ k : Fin I.mPos, if I.actHead k = v then f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0) -
        (∑ k : Fin I.mPos, if I.actTail k = v then f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0) +
        (∑ k : Fin I.mPos, if I.actTail k = v then f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0) -
        (∑ k : Fin I.mPos, if I.actHead k = v then f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0)
      else
        ∑ v : Fin I.n, (f ⟨I.n + v.val, by unfold stepM; omega⟩ - f ⟨v.val, by unfold stepM; omega⟩) := by
  change ∑ e : Fin I.stepM, ((if I.stepHead e = u then f e else 0) -
      (if I.stepTail e = u then f e else 0)) = _
  rw [I.sum_stepM]
  split_ifs with hu
  · let v : Fin I.n := ⟨u.val, hu⟩
    have hG1 : ∑ w : Fin I.n,
        ((if I.stepHead ⟨w.val, by unfold stepM; omega⟩ = u then
            f ⟨w.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨w.val, by unfold stepM; omega⟩ = u then
            f ⟨w.val, by unfold stepM; omega⟩ else 0)) =
        f ⟨v.val, by unfold stepM; omega⟩ := by
      rw [Finset.sum_eq_single v]
      · have hh : I.stepHead ⟨v.val, by unfold stepM; omega⟩ = u := by
          dsimp only [stepHead]; rw [dif_pos v.isLt]
        have ht : I.stepTail ⟨v.val, by unfold stepM; omega⟩ ≠ u := by
          dsimp only [stepTail]; rw [dif_pos v.isLt]; intro heq
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [hh, ht]
      · intro w _ hw
        have hh : I.stepHead ⟨w.val, by unfold stepM; omega⟩ ≠ u := by
          dsimp only [stepHead]; rw [dif_pos w.isLt]; intro heq
          have hv := congrArg Fin.val heq
          exact hw (Fin.ext hv)
        have ht : I.stepTail ⟨w.val, by unfold stepM; omega⟩ ≠ u := by
          dsimp only [stepTail]; rw [dif_pos w.isLt]; intro heq
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [hh, ht]
      · intro h; exact absurd (Finset.mem_univ v) h
    have hG2 : ∑ w : Fin I.n,
        ((if I.stepHead ⟨I.n + w.val, by unfold stepM; omega⟩ = u then
            f ⟨I.n + w.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨I.n + w.val, by unfold stepM; omega⟩ = u then
            f ⟨I.n + w.val, by unfold stepM; omega⟩ else 0)) =
        -f ⟨I.n + v.val, by unfold stepM; omega⟩ := by
      rw [Finset.sum_eq_single v]
      · have hh : I.stepHead ⟨I.n + v.val, by unfold stepM; omega⟩ ≠ u := by
          dsimp only [stepHead]; rw [dif_neg (by omega), dif_pos (by omega)]; intro heq
          have := congrArg Fin.val heq; dsimp at this; omega
        have ht : I.stepTail ⟨I.n + v.val, by unfold stepM; omega⟩ = u := by
          dsimp only [stepTail]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact Fin.ext (by dsimp [v]; omega)
        simp [hh, ht]
      · intro w _ hw
        have hh : I.stepHead ⟨I.n + w.val, by unfold stepM; omega⟩ ≠ u := by
          dsimp only [stepHead]; rw [dif_neg (by omega), dif_pos (by omega)]; intro heq
          have := congrArg Fin.val heq; dsimp at this; omega
        have ht : I.stepTail ⟨I.n + w.val, by unfold stepM; omega⟩ ≠ u := by
          dsimp only [stepTail]; rw [dif_neg (by omega), dif_pos (by omega)]; intro heq
          have := congrArg Fin.val heq; dsimp at this
          exact hw (Fin.ext (by dsimp [v]; omega))
        simp [hh, ht]
      · intro h; exact absurd (Finset.mem_univ v) h
    have hE1 : ∑ k : Fin I.mPos,
        ((if I.stepHead ⟨2 * I.n + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨2 * I.n + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0)) =
        (∑ k : Fin I.mPos, if I.actHead k = v then f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0) -
        (∑ k : Fin I.mPos, if I.actTail k = v then f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0) := by
      rw [Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
      · have hh : I.stepHead ⟨2 * I.n + k.val, by unfold stepM; omega⟩ = u ↔ I.actHead k = v := by
          dsimp only [stepHead]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hk : (⟨2 * I.n + k.val - 2 * I.n, by omega⟩ : Fin I.mPos) = k :=
            Fin.ext (by dsimp; omega)
          simp only [hk]
          constructor <;> intro heq <;> (have hv := congrArg Fin.val heq; exact Fin.ext hv)
        simp [hh]
      · have ht : I.stepTail ⟨2 * I.n + k.val, by unfold stepM; omega⟩ = u ↔ I.actTail k = v := by
          dsimp only [stepTail]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hk : (⟨2 * I.n + k.val - 2 * I.n, by omega⟩ : Fin I.mPos) = k :=
            Fin.ext (by dsimp; omega)
          simp only [hk]
          constructor <;> intro heq <;> (have hv := congrArg Fin.val heq; exact Fin.ext hv)
        simp [ht]
    have hE2 : ∑ k : Fin I.mPos,
        ((if I.stepHead ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0)) =
        (∑ k : Fin I.mPos, if I.actTail k = v then f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0) -
        (∑ k : Fin I.mPos, if I.actHead k = v then f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0) := by
      rw [Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
      · have hh : I.stepHead ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ = u ↔ I.actTail k = v := by
          dsimp only [stepHead]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have hk : (⟨2 * I.n + I.mPos + k.val - (2 * I.n + I.mPos), by omega⟩ : Fin I.mPos) = k :=
            Fin.ext (by dsimp; omega)
          simp only [hk]
          constructor <;> intro heq <;> (have hv := congrArg Fin.val heq; exact Fin.ext hv)
        simp [hh]
      · have ht : I.stepTail ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ = u ↔ I.actHead k = v := by
          dsimp only [stepTail]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have hk : (⟨2 * I.n + I.mPos + k.val - (2 * I.n + I.mPos), by omega⟩ : Fin I.mPos) = k :=
            Fin.ext (by dsimp; omega)
          simp only [hk]
          constructor <;> intro heq <;> (have hv := congrArg Fin.val heq; exact Fin.ext hv)
        simp [ht]
    rw [hG1, hG2, hE1, hE2]
    dsimp only [v]
    abel
  · have hun : u.val = I.n := by have hu' := u.isLt; dsimp only [stepN] at hu'; omega
    have hG1 : ∑ w : Fin I.n,
        ((if I.stepHead ⟨w.val, by unfold stepM; omega⟩ = u then
            f ⟨w.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨w.val, by unfold stepM; omega⟩ = u then
            f ⟨w.val, by unfold stepM; omega⟩ else 0)) =
        ∑ w : Fin I.n, -f ⟨w.val, by unfold stepM; omega⟩ := by
      apply Finset.sum_congr rfl; intro w _
      have hh : I.stepHead ⟨w.val, by unfold stepM; omega⟩ ≠ u := by
        dsimp only [stepHead]; rw [dif_pos w.isLt]; intro heq
        have := congrArg Fin.val heq; dsimp at this; omega
      have ht : I.stepTail ⟨w.val, by unfold stepM; omega⟩ = u := by
        dsimp only [stepTail]; rw [dif_pos w.isLt]; exact Fin.ext (by dsimp; omega)
      simp [hh, ht]
    have hG2 : ∑ w : Fin I.n,
        ((if I.stepHead ⟨I.n + w.val, by unfold stepM; omega⟩ = u then
            f ⟨I.n + w.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨I.n + w.val, by unfold stepM; omega⟩ = u then
            f ⟨I.n + w.val, by unfold stepM; omega⟩ else 0)) =
        ∑ w : Fin I.n, f ⟨I.n + w.val, by unfold stepM; omega⟩ := by
      apply Finset.sum_congr rfl; intro w _
      have hh : I.stepHead ⟨I.n + w.val, by unfold stepM; omega⟩ = u := by
        dsimp only [stepHead]; rw [dif_neg (by omega), dif_pos (by omega)]
        exact Fin.ext (by dsimp; omega)
      have ht : I.stepTail ⟨I.n + w.val, by unfold stepM; omega⟩ ≠ u := by
        dsimp only [stepTail]; rw [dif_neg (by omega), dif_pos (by omega)]; intro heq
        have := congrArg Fin.val heq; dsimp at this; omega
      simp [hh, ht]
    have hE1 : ∑ k : Fin I.mPos,
        ((if I.stepHead ⟨2 * I.n + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨2 * I.n + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + k.val, by unfold stepM; omega⟩ else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hh : I.stepHead ⟨2 * I.n + k.val, by unfold stepM; omega⟩ ≠ u := by
        dsimp only [stepHead]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        intro heq; have := congrArg Fin.val heq; dsimp at this
        have := (I.actHead ⟨2 * I.n + k.val - 2 * I.n, by omega⟩).isLt; omega
      have ht : I.stepTail ⟨2 * I.n + k.val, by unfold stepM; omega⟩ ≠ u := by
        dsimp only [stepTail]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        intro heq; have := congrArg Fin.val heq; dsimp at this
        have := (I.actTail ⟨2 * I.n + k.val - 2 * I.n, by omega⟩).isLt; omega
      simp [hh, ht]
    have hE2 : ∑ k : Fin I.mPos,
        ((if I.stepHead ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0) -
         (if I.stepTail ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ = u then
            f ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hh : I.stepHead ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ ≠ u := by
        dsimp only [stepHead]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        intro heq; have := congrArg Fin.val heq; dsimp at this
        have := (I.actTail ⟨2 * I.n + I.mPos + k.val - (2 * I.n + I.mPos), by omega⟩).isLt; omega
      have ht : I.stepTail ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ ≠ u := by
        dsimp only [stepTail]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        intro heq; have := congrArg Fin.val heq; dsimp at this
        have := (I.actHead ⟨2 * I.n + I.mPos + k.val - (2 * I.n + I.mPos), by omega⟩).isLt; omega
      simp [hh, ht]
    rw [hG1, hG2, hE1, hE2, add_zero, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w _; abel

private theorem stepStartNum_bounds (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) (e : Fin I.stepM) :
    I.stepU ≤ I.stepStartNum rGridPos rGridNeg e ∧
    I.stepStartNum rGridPos rGridNeg e ≤ 2 * I.stepU := by
  unfold stepStartNum
  split_ifs with h1 h2
  · have hp : rGridPos ⟨e.val, h1⟩ * I.stepUOverQr ≤ I.stepU := by
      rw [stepU_eq_Qr_mul]
      exact Nat.mul_le_mul_right _ (hr.pos_le _)
    omega
  · have hn : rGridNeg ⟨e.val - I.n, by omega⟩ * I.stepUOverQr ≤ I.stepU := by
      rw [stepU_eq_Qr_mul]
      exact Nat.mul_le_mul_right _ (hr.neg_le _)
    omega
  · omega

private theorem stepCircData_start_cost (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) :
    ∑ e : Fin I.stepM,
      (I.stepCircData h rGridPos rGridNeg).values
        (I.stepCircData h rGridPos rGridNeg).startFlow e ≤ (I.stepU : ℝ) := by
  have hU_rpos : (0 : ℝ) < I.stepU := by exact_mod_cast h.stepU_pos
  have hDM : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  have hval : ∀ e : Fin I.stepM,
      (I.stepCircData h rGridPos rGridNeg).values
        (I.stepCircData h rGridPos rGridNeg).startFlow e =
      ((I.stepStartNum rGridPos rGridNeg e : ℝ) / I.stepU) ^ 2 / (2 * I.stepCondReal e) := by
    intro e
    unfold CircData.values CircData.load NetData.startFlow NetData.val
    change (sddQuadCircuit I.stepM e (I.stepConstNum e) I.stepU).cost _ = _
    rw [sddQuadCircuit_cost_eq, h.stepConstReal_eq e]
    congr 2
    have hfilt : (Finset.univ.filter fun e' : Fin I.stepM => id e' = e) = {e} := by
      ext e'; simp [eq_comm]
    change ∑ e' ∈ Finset.univ.filter (fun e' : Fin I.stepM => id e' = e),
      ((I.stepU : ℝ) / (I.stepU : ℝ)) *
      (((I.stepStartNum rGridPos rGridNeg e' : ℤ) : ℝ) / (I.stepU : ℝ) -
        ((0 : ℤ) : ℝ) / (I.stepU : ℝ)) = _
    rw [hfilt, Finset.sum_singleton]
    have hU' : (I.stepU : ℝ) ≠ 0 := ne_of_gt hU_rpos
    rw [div_self hU', one_mul, Int.cast_zero, zero_div, sub_zero, Int.cast_natCast]
  have hcond_lb : ∀ e : Fin I.stepM, (2 : ℝ) / (I.D_M : ℝ) ≤ 2 * I.stepCondReal e := by
    intro e
    have hc : (1 : ℝ) / I.D_M ≤ I.stepCondReal e := by
      unfold stepCondReal
      exact div_le_div_of_nonneg_right
        (Nat.one_le_cast.mpr (h.stepCondNum_pos e)) (le_of_lt hDM)
    have h2 : (2 : ℝ) / (I.D_M : ℝ) = 2 * ((1 : ℝ) / (I.D_M : ℝ)) := by ring
    linarith only [hc, h2]
  have hterm_le2 : ∀ e : Fin I.stepM,
      ((I.stepStartNum rGridPos rGridNeg e : ℝ) / I.stepU) ^ 2 / (2 * I.stepCondReal e) ≤
        2 * (I.D_M : ℝ) := by
    intro e
    have h1 : (I.stepStartNum rGridPos rGridNeg e : ℝ) / I.stepU ≤ 2 := by
      rw [div_le_iff₀ hU_rpos]
      have hleR : ((I.stepStartNum rGridPos rGridNeg e : ℕ) : ℝ) ≤ ((2 * I.stepU : ℕ) : ℝ) :=
        Nat.cast_le.mpr (I.stepStartNum_bounds h hr e).2
      rw [Nat.cast_mul, Nat.cast_ofNat] at hleR
      exact hleR
    have hnn : (0 : ℝ) ≤ (I.stepStartNum rGridPos rGridNeg e : ℝ) / I.stepU := by positivity
    have hsq : ((I.stepStartNum rGridPos rGridNeg e : ℝ) / I.stepU) ^ 2 ≤ 4 := by
      nlinarith only [h1, hnn]
    have hden := hcond_lb e
    have hden_pos : (0 : ℝ) < 2 / (I.D_M : ℝ) := by positivity
    calc _ ≤ 4 / (2 * I.stepCondReal e) :=
          div_le_div_of_nonneg_right hsq (le_of_lt (lt_of_lt_of_le hden_pos hden))
      _ ≤ 4 / (2 / (I.D_M : ℝ)) := div_le_div_of_nonneg_left (by norm_num) hden_pos hden
      _ = 2 * (I.D_M : ℝ) := by field_simp [ne_of_gt hDM]; ring
  have hterm_eq1 : ∀ e : Fin I.stepM,
      I.stepStartNum rGridPos rGridNeg e = I.stepU →
      ((I.stepStartNum rGridPos rGridNeg e : ℝ) / I.stepU) ^ 2 / (2 * I.stepCondReal e) ≤
        (I.D_M : ℝ) / 2 := by
    intro e hs
    rw [hs, div_self (ne_of_gt hU_rpos), one_pow]
    have hden := hcond_lb e
    have hden_pos : (0 : ℝ) < 2 / (I.D_M : ℝ) := by positivity
    calc _ ≤ 1 / (2 / (I.D_M : ℝ)) := div_le_div_of_nonneg_left (by norm_num) hden_pos hden
      _ = (I.D_M : ℝ) / 2 := by field_simp [ne_of_gt hDM]
  simp_rw [hval]
  rw [I.sum_stepM]
  have hG_bound :
      (∑ v : Fin I.n,
        ((I.stepStartNum rGridPos rGridNeg ⟨v.val, by unfold stepM; omega⟩ : ℝ) / I.stepU) ^ 2 /
          (2 * I.stepCondReal ⟨v.val, by unfold stepM; omega⟩)) +
      (∑ v : Fin I.n,
        ((I.stepStartNum rGridPos rGridNeg ⟨I.n + v.val, by unfold stepM; omega⟩ : ℝ) / I.stepU) ^ 2 /
          (2 * I.stepCondReal ⟨I.n + v.val, by unfold stepM; omega⟩)) ≤
      5 * (I.n : ℝ) * (I.D_M : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ _v : Fin I.n, (5 : ℝ) * (I.D_M : ℝ) := by
          apply Finset.sum_le_sum; intro v _
          have ha := hterm_le2 ⟨v.val, by unfold stepM; omega⟩
          have hb := hterm_le2 ⟨I.n + v.val, by unfold stepM; omega⟩
          linarith only [ha, hb, hDM]
      _ = 5 * (I.n : ℝ) * (I.D_M : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE_bound :
      (∑ k : Fin I.mPos,
        ((I.stepStartNum rGridPos rGridNeg ⟨2 * I.n + k.val, by unfold stepM; omega⟩ : ℝ) / I.stepU) ^ 2 /
          (2 * I.stepCondReal ⟨2 * I.n + k.val, by unfold stepM; omega⟩)) +
      (∑ k : Fin I.mPos,
        ((I.stepStartNum rGridPos rGridNeg ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ : ℝ) / I.stepU) ^ 2 /
          (2 * I.stepCondReal ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩)) ≤
      (I.mPos : ℝ) * (I.D_M : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ _k : Fin I.mPos, (I.D_M : ℝ) := by
          apply Finset.sum_le_sum; intro k _
          have ha := hterm_eq1 ⟨2 * I.n + k.val, by unfold stepM; omega⟩ (by
            dsimp only [stepStartNum]; rw [dif_neg (by omega), dif_neg (by omega)])
          have hb := hterm_eq1 ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ (by
            dsimp only [stepStartNum]; rw [dif_neg (by omega), dif_neg (by omega)])
          linarith only [ha, hb]
      _ = (I.mPos : ℝ) * (I.D_M : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK0 : ((5 * I.n + I.mPos) * I.D_M : ℝ) ≤ (I.stepU : ℝ) := by
    have hK0' : (((5 * I.n + I.mPos) * I.D_M : ℕ) : ℝ) ≤ (I.stepU : ℝ) :=
      Nat.cast_le.mpr h.step_K0_le_U
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hK0'
    exact hK0'
  linarith only [hG_bound, hE_bound, hK0]

theorem stepCircData_valid (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) :
    (I.stepCircData h rGridPos rGridNeg).Valid := by
  have hU_pos : 1 ≤ I.stepU := h.stepU_pos
  have hMbox12 : 12 ≤ I.stepMBox := le_max_left _ _
  have hMbox_le_U : I.stepMBox ≤ I.stepU := h.stepMBox_le_U
  have hstart_bounds := I.stepStartNum_bounds h hr
  have hnet : (I.stepCircData h rGridPos rGridNeg).toNetData.Valid := by
    refine
      { eps_pos := h.stepEps_pos
        eps_le := by change I.stepEps ≤ I.stepU; rw [stepU_eq_16_eps]; omega
        delta_pos := le_rfl
        delta_le := hU_pos
        lower_small := fun _ => by change (0 : ℤ).natAbs ≤ I.stepU ^ 2; simp
        upper_small := fun _ => by
          change ((I.stepMBox * I.stepU : ℕ) : ℤ).natAbs ≤ I.stepU ^ 2
          simp only [Int.natAbs_natCast]
          calc I.stepMBox * I.stepU ≤ I.stepU * I.stepU := Nat.mul_le_mul_right _ hMbox_le_U
            _ = I.stepU ^ 2 := by ring
        start_small := fun e => by
          change ((I.stepStartNum rGridPos rGridNeg e : ℕ) : ℤ).natAbs ≤ I.stepU ^ 2
          simp only [Int.natAbs_natCast]
          have h2 := (hstart_bounds e).2
          have hU2 : 2 ≤ I.stepU := by omega
          calc I.stepStartNum rGridPos rGridNeg e ≤ 2 * I.stepU := h2
            _ ≤ I.stepU * I.stepU := Nat.mul_le_mul_right _ hU2
            _ = I.stepU ^ 2 := by ring
        demand_small := fun u => by
          change (I.stepDemand rGridPos rGridNeg u).natAbs ≤ I.stepU ^ 2
          unfold stepDemand
          split_ifs with hu
          · have h1 : ((rGridPos ⟨u.val, hu⟩ : ℤ) - (rGridNeg ⟨u.val, hu⟩ : ℤ)).natAbs ≤ I.Q_r := by
              have hp := hr.pos_le ⟨u.val, hu⟩
              have hn := hr.neg_le ⟨u.val, hu⟩
              omega
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            calc ((rGridPos ⟨u.val, hu⟩ : ℤ) - rGridNeg ⟨u.val, hu⟩).natAbs * I.stepUOverQr
                ≤ I.Q_r * I.stepUOverQr := Nat.mul_le_mul_right _ h1
              _ = I.stepU := (stepU_eq_Qr_mul I).symm
              _ ≤ I.stepU ^ 2 := by nlinarith
          · rw [Int.natAbs_neg]
            have hterm : ∀ v : Fin I.n,
                (((rGridPos v : ℤ) - rGridNeg v) * (I.stepUOverQr : ℤ)).natAbs ≤ I.stepU := by
              intro v
              have h1 : ((rGridPos v : ℤ) - (rGridNeg v : ℤ)).natAbs ≤ I.Q_r := by
                have hp := hr.pos_le v; have hn := hr.neg_le v; omega
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              calc _ ≤ I.Q_r * I.stepUOverQr := Nat.mul_le_mul_right _ h1
                _ = I.stepU := (stepU_eq_Qr_mul I).symm
            have hsum_le : (∑ v : Fin I.n,
                (((rGridPos v : ℤ) - rGridNeg v) * (I.stepUOverQr : ℤ))).natAbs ≤ I.n * I.stepU := by
              have hle : |(∑ v : Fin I.n,
                  (((rGridPos v : ℤ) - rGridNeg v) * (I.stepUOverQr : ℤ)))| ≤
                  ∑ v : Fin I.n, |(((rGridPos v : ℤ) - rGridNeg v) * (I.stepUOverQr : ℤ))| :=
                Finset.abs_sum_le_sum_abs _ _
              have hle2 : ∑ v : Fin I.n,
                  |(((rGridPos v : ℤ) - rGridNeg v) * (I.stepUOverQr : ℤ))| ≤
                  ∑ _v : Fin I.n, (I.stepU : ℤ) := by
                apply Finset.sum_le_sum; intro v _
                rw [Int.abs_eq_natAbs]
                exact_mod_cast hterm v
              have hle3 : ∑ _v : Fin I.n, (I.stepU : ℤ) = (I.n : ℤ) * (I.stepU : ℤ) := by
                simp [Finset.sum_const]
              have hle4 : |(∑ v : Fin I.n,
                  (((rGridPos v : ℤ) - rGridNeg v) * (I.stepUOverQr : ℤ)))| ≤
                  ((I.n * I.stepU : ℕ) : ℤ) := by
                push_cast; linarith only [hle, hle2, hle3]
              rw [Int.abs_eq_natAbs] at hle4
              exact_mod_cast hle4
            calc _ ≤ I.n * I.stepU := hsum_le
              _ ≤ I.stepU * I.stepU := Nat.mul_le_mul_right _ h.step_n_le_U
              _ = I.stepU ^ 2 := by ring
        interior := fun e => by
          change (0 : ℤ) < (I.stepStartNum rGridPos rGridNeg e : ℤ) ∧
            (I.stepStartNum rGridPos rGridNeg e : ℤ) < ((I.stepMBox * I.stepU : ℕ) : ℤ)
          have hb := hstart_bounds e
          have hlt : 2 * I.stepU < I.stepMBox * I.stepU :=
            Nat.mul_lt_mul_of_pos_right (by omega) hU_pos
          omega
        balance := fun u => by
          change (⟨I.stepTail, I.stepHead⟩ : Digraph I.stepN I.stepM).inflow
            (fun e => (I.stepStartNum rGridPos rGridNeg e : ℤ)) u =
            I.stepDemand rGridPos rGridNeg u
          rw [I.stepGraph_inflow_eq]
          unfold stepDemand
          split_ifs with hu
          · have hgIn : I.stepStartNum rGridPos rGridNeg ⟨u.val, by unfold stepM; omega⟩ =
                I.stepU + rGridPos ⟨u.val, hu⟩ * I.stepUOverQr := by
              dsimp only [stepStartNum]; rw [dif_pos hu]
            have hgOut : I.stepStartNum rGridPos rGridNeg ⟨I.n + u.val, by unfold stepM; omega⟩ =
                I.stepU + rGridNeg ⟨u.val, hu⟩ * I.stepUOverQr := by
              dsimp only [stepStartNum]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hv : (⟨I.n + u.val - I.n, by omega⟩ : Fin I.n) = ⟨u.val, hu⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hv]
            have hFwd : ∀ k : Fin I.mPos,
                I.stepStartNum rGridPos rGridNeg ⟨2 * I.n + k.val, by unfold stepM; omega⟩ = I.stepU := by
              intro k; dsimp only [stepStartNum]; rw [dif_neg (by omega), dif_neg (by omega)]
            have hBwd : ∀ k : Fin I.mPos,
                I.stepStartNum rGridPos rGridNeg ⟨2 * I.n + I.mPos + k.val, by unfold stepM; omega⟩ = I.stepU := by
              intro k; dsimp only [stepStartNum]; rw [dif_neg (by omega), dif_neg (by omega)]
            simp_rw [hgIn, hgOut, hFwd, hBwd]
            push_cast
            ring
          · rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro v _
            have hgIn : I.stepStartNum rGridPos rGridNeg ⟨v.val, by unfold stepM; omega⟩ =
                I.stepU + rGridPos v * I.stepUOverQr := by
              dsimp only [stepStartNum]; rw [dif_pos v.isLt]
            have hgOut : I.stepStartNum rGridPos rGridNeg ⟨I.n + v.val, by unfold stepM; omega⟩ =
                I.stepU + rGridNeg v * I.stepUOverQr := by
              dsimp only [stepStartNum]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hv : (⟨I.n + v.val - I.n, by omega⟩ : Fin I.n) = v :=
                Fin.ext (by dsimp; omega)
              rw [hv]
            rw [hgIn, hgOut]
            push_cast
            ring }
  have hdeg : (I.stepCircData h rGridPos rGridNeg).degree = 3 := by
    unfold CircData.degree
    have hpos_M : 0 < I.stepM := by unfold stepM; have := h.n_pos; omega
    have hsup : (Finset.univ.sup fun B : Fin I.stepM =>
        ((I.stepCircData h rGridPos rGridNeg).cost B).circuit.formalDegree) = 3 := by
      apply le_antisymm
      · exact Finset.sup_le fun B _ => by
          change (sddQuadCircuit I.stepM B (I.stepConstNum B) I.stepU).formalDegree ≤ 3
          rw [sddQuadCircuit_formalDegree]
      · have h0 : Fin I.stepM := ⟨0, hpos_M⟩
        have hle := Finset.le_sup (f := fun B : Fin I.stepM =>
          ((I.stepCircData h rGridPos rGridNeg).cost B).circuit.formalDegree) (Finset.mem_univ h0)
        simpa [stepCircData, sddQuadBlockCost, sddQuadCircuit_formalDegree] using hle
    change max 1 (Finset.univ.sup fun B : Fin I.stepM =>
      ((I.stepCircData h rGridPos rGridNeg).cost B).circuit.formalDegree) = 3
    rw [hsup]
    rfl
  refine
    { net := hnet
      onto := Function.surjective_id
      coeff_pos := fun _ => hU_pos
      coeff_le := fun _ => by change I.stepU ≤ I.stepU ^ 2; nlinarith
      constants := fun B => sddQuadDAG_gridConstants I.stepM B (h.stepConstNum_le_U_sq B)
      gates := fun B i => by
        rw [hdeg]
        exact sddQuadCircuit_degrees_le I.stepM B (I.stepConstNum B) I.stepU i
      start_cost := I.stepCircData_start_cost h hr }

/-- Valid `CircInput` for one iterative-refinement step. -/
noncomputable def stepCircInput (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) : CircInput :=
  ⟨I.stepCircData h rGridPos rGridNeg, I.stepCircData_valid h hr⟩

theorem stepCircInput_size_le (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) :
    PublicInput.size (I.stepCircInput h hr) ≤ 450 * (I.n + I.mPos + 1) := by
  change solverSize I.stepN I.stepM I.stepM (blockArity (id : Fin I.stepM → Fin I.stepM))
    ((I.stepCircData h rGridPos rGridNeg).size + blockArity (id : Fin I.stepM → Fin I.stepM) + 1)
    (I.stepCircData h rGridPos rGridNeg).degree I.stepU I.stepEps ≤ _
  have hk : blockArity (id : Fin I.stepM → Fin I.stepM) = 1 := by
    unfold blockArity
    have hsup : (Finset.univ.sup fun B : Fin I.stepM =>
        (members (id : Fin I.stepM → Fin I.stepM) B).card) ≤ 1 := by
      refine Finset.sup_le fun B _ => ?_
      have hmem : members (id : Fin I.stepM → Fin I.stepM) B = {B} := by
        ext j; simp [members, eq_comm]
      rw [hmem, Finset.card_singleton]
    omega
  have hsz : (I.stepCircData h rGridPos rGridNeg).size ≤ 4 := by
    unfold CircData.size
    exact Finset.sup_le fun _ _ => le_rfl
  have hdeg : (I.stepCircData h rGridPos rGridNeg).degree ≤ 3 := by
    unfold CircData.degree
    have hsup : (Finset.univ.sup fun B : Fin I.stepM =>
        ((I.stepCircData h rGridPos rGridNeg).cost B).circuit.formalDegree) ≤ 3 :=
      Finset.sup_le fun B _ => by
        change (sddQuadCircuit I.stepM B (I.stepConstNum B) I.stepU).formalDegree ≤ 3
        rw [sddQuadCircuit_formalDegree]
    exact max_le (by decide) hsup
  have hdiv : I.stepU / I.stepEps = 16 := by
    rw [stepU_eq_16_eps]
    exact Nat.mul_div_cancel 16 h.stepEps_pos
  unfold solverSize
  rw [hk, hdiv]
  have hsqrt : Nat.sqrt 16 = 4 := Nat.sqrt_eq 4
  rw [hsqrt]
  unfold stepN stepM
  have : ((I.n + 1) + (2 * I.n + 2 * I.mPos) * 1 ^ 2 *
      (1 ^ 2 + ((I.stepCircData h rGridPos rGridNeg).size + 1 + 1)) +
      (2 * I.n + 2 * I.mPos) * (1 + ((I.stepCircData h rGridPos rGridNeg).size + 1 + 1)) + 1) ≤
      (I.n + 1) + (2 * I.n + 2 * I.mPos) * 7 + (2 * I.n + 2 * I.mPos) * 7 + 1 := by
    nlinarith only [hsz]
  have hmul : ((I.n + 1) + (2 * I.n + 2 * I.mPos) * 1 ^ 2 *
      (1 ^ 2 + ((I.stepCircData h rGridPos rGridNeg).size + 1 + 1)) +
      (2 * I.n + 2 * I.mPos) * (1 + ((I.stepCircData h rGridPos rGridNeg).size + 1 + 1)) + 1) *
      (I.stepCircData h rGridPos rGridNeg).degree * (4 + 1) ≤
      ((I.n + 1) + (2 * I.n + 2 * I.mPos) * 7 + (2 * I.n + 2 * I.mPos) * 7 + 1) * 3 * 5 := by
    exact Nat.mul_le_mul_right 5 (Nat.mul_le_mul this hdeg)
  omega

theorem stepCircInput_R_ge (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) :
    I.R ≤ PublicInput.R (I.stepCircInput h hr) := by
  change I.R ≤ 2 * max (2 + I.stepN + I.stepM + I.stepM + I.stepU +
    (I.stepCircData h rGridPos rGridNeg).size) (I.stepCircData h rGridPos rGridNeg).degree
  have := h.step_R_le_U
  omega

theorem stepCircInput_R_le (h : I.Valid) {rGridPos rGridNeg : Fin I.n → ℕ}
    (hr : I.ValidGridResidual rGridPos rGridNeg) :
    PublicInput.R (I.stepCircInput h hr) ≤ 12 * I.stepU := by
  change 2 * max (2 + I.stepN + I.stepM + I.stepM + I.stepU +
    (I.stepCircData h rGridPos rGridNeg).size) (I.stepCircData h rGridPos rGridNeg).degree ≤ _
  have hsz : (I.stepCircData h rGridPos rGridNeg).size ≤ 4 :=
    Finset.sup_le fun _ _ => le_rfl
  have hdeg : (I.stepCircData h rGridPos rGridNeg).degree ≤ 3 := by
    unfold CircData.degree
    have hsup : (Finset.univ.sup fun B : Fin I.stepM =>
        ((I.stepCircData h rGridPos rGridNeg).cost B).circuit.formalDegree) ≤ 3 :=
      Finset.sup_le fun B _ => by
        change (sddQuadCircuit I.stepM B (I.stepConstNum B) I.stepU).formalDegree ≤ 3
        rw [sddQuadCircuit_formalDegree]
    exact max_le (by decide) hsup
  have hR_um : I.R ≤ I.stepUMult :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h16um : 16 * I.stepUMult ≤ I.stepU := by
    unfold stepU
    have hDQ : 1 ≤ I.D_M * I.Q_r := Nat.mul_pos h.D_M_pos h.Q_r_pos
    calc 16 * I.stepUMult = 16 * 1 * I.stepUMult := by ring
      _ ≤ 16 * (I.D_M * I.Q_r) * I.stepUMult :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hDQ)
      _ = 16 * I.D_M * I.Q_r * I.stepUMult := by ring
  have hn : I.n ≤ I.stepUMult := (by unfold R; omega : I.n ≤ I.R).trans hR_um
  have hmP : I.mPos ≤ I.stepUMult := (I.mPos_le.trans (by unfold R; omega : I.m ≤ I.R)).trans hR_um
  have hU12 : 12 ≤ I.stepU := (le_max_left 12 _).trans h.stepMBox_le_U
  unfold stepN stepM
  omega

end SDDInstance

/-! ## 4. Exact Closed-Form Flat Stream for `Code.encode (stepCircData ...).sections` -/

/-- Exact flat stream length of `Code.encode (Value := ℕ) (I.stepCircData ...).sections`. -/
def sddCircLen (n mPos : ℕ) : ℕ :=
  let n_c := n + 1
  let m_c := 2 * n + 2 * mPos
  16 + 3 * n_c + 33 * m_c

/-- Closed-form word at index `idx` of `Code.encode (Value := ℕ) (stepCircData ...).sections`,
operating solely on precomputed integer arrays
`(gNum, actTail, actHead, actWNum, rGridPos, rGridNeg)` and scalar parameters
`(n, mPos, U, eps, M_box, uOverDM, uOverQr, sumPos, sumNeg)`. -/
def sddCircWord (n mPos U eps M_box uOverDM uOverQr sumPos sumNeg : ℕ)
    (gNum actTail actHead actWNum rGridPos rGridNeg : List ℕ) (idx : ℕ) : ℕ :=
  let n_c := n + 1
  let m_c := 2 * n + 2 * mPos
  let oDem := 9 + 9 * m_c
  let oJK := 10 + 9 * m_c + 3 * n_c
  let oGrp := oJK + 4
  let oBlk := oGrp + 1 + 3 * m_c
  let oCirc := oBlk + 1 + 2 * m_c
  if idx = 0 then 6 + m_c
  else if idx = 1 then 1
  else if idx = 2 then 5
  else if idx = 3 then n_c
  else if idx = 4 then m_c
  else if idx = 5 then U
  else if idx = 6 then eps
  else if idx = 7 then 1
  else if idx = 8 then m_c
  else if idx < oDem then
    let rel := idx - 9
    let e := rel / 9
    let f := rel % 9
    if f = 0 then 8
    else if f = 1 then
      if e < n then n
      else if e < 2 * n then e - n
      else if e < 2 * n + mPos then actTail.getD (e - 2 * n) 0
      else actHead.getD (e - (2 * n + mPos)) 0
    else if f = 2 then
      if e < n then e
      else if e < 2 * n then n
      else if e < 2 * n + mPos then actHead.getD (e - 2 * n) 0
      else actTail.getD (e - (2 * n + mPos)) 0
    else if f = 3 then 0
    else if f = 4 then 0
    else if f = 5 then M_box * U
    else if f = 6 then 0
    else if f = 7 then
      if e < n then U + rGridPos.getD e 0 * uOverQr
      else if e < 2 * n then U + rGridNeg.getD (e - n) 0 * uOverQr
      else U
    else 0
  else if idx = oDem then n_c
  else if idx < oJK then
    let rel := idx - (oDem + 1)
    let v := rel / 3
    let f := rel % 3
    if f = 0 then 2
    else if f = 1 then
      if v < n then rGridPos.getD v 0 * uOverQr
      else if sumPos ≤ sumNeg then (sumNeg - sumPos) * uOverQr else 0
    else
      if v < n then rGridNeg.getD v 0 * uOverQr
      else if sumNeg ≤ sumPos then (sumPos - sumNeg) * uOverQr else 0
  else if idx = oJK then 1
  else if idx = oJK + 1 then 2
  else if idx = oJK + 2 then m_c
  else if idx = oJK + 3 then m_c
  else if idx = oGrp then m_c
  else if idx < oBlk then
    let rel := idx - (oGrp + 1)
    let e := rel / 3
    let f := rel % 3
    if f = 0 then 2
    else if f = 1 then e
    else U
  else if idx = oBlk then m_c
  else if idx < oCirc then
    let rel := idx - (oBlk + 1)
    let j := rel / 2
    let f := rel % 2
    if f = 0 then 1 else j
  else
    let rel := idx - oCirc
    let B := rel / 19
    let f := rel % 19
    let cond :=
      if B < n then gNum.getD B 0
      else if B < 2 * n then gNum.getD (B - n) 0
      else if B < 2 * n + mPos then actWNum.getD (B - 2 * n) 0
      else actWNum.getD (B - (2 * n + mPos)) 0
    let cNum := 2 * cond * uOverDM
    if f = 0 then 5
    else if f = 1 then 1
    else if f = 2 then 3
    else if f = 3 then 3
    else if f = 4 then 0
    else if f = 5 then B
    else if f = 6 then 0
    else if f = 7 then 3
    else if f = 8 then 3
    else if f = 9 then 0
    else if f = 10 then 0
    else if f = 11 then 3
    else if f = 12 then 1
    else if f = 13 then cNum
    else if f = 14 then 0
    else if f = 15 then 3
    else if f = 16 then 4
    else if f = 17 then 1
    else 2

private theorem flatMap_ofFn_eq_flatMap_id {α β : Type*} {k : ℕ}
    (f : Fin k → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatMap id := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatMap_cons, List.flatMap_cons, id_eq]
    exact congrArg (g (f 0) ++ ·) (ih (fun i => f i.succ))

/-- Helper: uniform `List.ofFn` flatMap element access with explicit `div`/`mod` indexing. -/
private theorem flatMap_ofFn_uniform_getElem {k w : ℕ} (hw1 : 0 < w)
    (f : Fin k → List ℕ) (hlen : ∀ i, (f i).length = w)
    (idx : ℕ) (hidx : idx < k * w) :
    ((List.ofFn f).flatMap id)[idx]'(by
      rw [List.length_flatMap]
      have hm : (List.ofFn f).map (fun r => (id r).length) = List.replicate k w := by
        apply List.ext_getElem (by simp)
        intro i _ h2
        simp only [List.getElem_map, List.getElem_ofFn, id_eq, List.getElem_replicate]
        exact hlen ⟨i, by simpa using h2⟩
      rw [hm, List.sum_replicate, smul_eq_mul]; exact hidx) =
    (f ⟨idx / w, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩)[idx % w]'(by
      rw [hlen]; exact Nat.mod_lt _ hw1) := by
  induction k generalizing idx with
  | zero => simp at hidx
  | succ k ih =>
    have hfm : (List.ofFn f).flatMap id = f 0 ++ (List.ofFn (fun i : Fin k => f i.succ)).flatMap id := by
      rw [List.ofFn_succ, List.flatMap_cons]; rfl
    by_cases hlt : idx < w
    · have hdiv : idx / w = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % w = idx := Nat.mod_eq_of_lt hlt
      simp only [hfm]
      rw [List.getElem_append_left (by rw [hlen 0]; exact hlt)]
      have hfin : (0 : Fin (k + 1)) =
          ⟨idx / w, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ :=
        Fin.ext (by simp [hdiv])
      simp only [hfin, hmod]
    · have hge : w ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - w < k * w := by
        rw [Nat.succ_mul] at hidx; omega
      simp only [hfm]
      rw [List.getElem_append_right (by rw [hlen 0]; exact hge)]
      have hrec := ih (fun i => f i.succ) (fun i => hlen i.succ) (idx - w) hsub
      have hlen0 : (f 0).length = w := hlen 0
      simp only [hlen0]
      rw [hrec]
      have hdiv : (idx - w) / w + 1 = idx / w := by
        have := Nat.div_eq_sub_div hw1 hge
        omega
      have hmod : (idx - w) % w = idx % w := (Nat.mod_eq_sub_mod hge).symm
      have hfin :
          (⟨(idx - w) / w, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin k).succ =
          ⟨idx / w, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ :=
        Fin.ext (by simpa using hdiv)
      simp only [hfin, hmod]

private theorem sddCircWord_edges_eq (I : SDDInstance)
    {rGridPos rGridNeg : Fin I.n → ℕ}
    (gList actTailList actHeadList actWList rPosList rNegList : List ℕ)
    (htL : ∀ k : Fin I.mPos, actTailList.getD k.val 0 = (I.actTail k).val)
    (hhL : ∀ k : Fin I.mPos, actHeadList.getD k.val 0 = (I.actHead k).val)
    (hrpL : ∀ v : Fin I.n, rPosList.getD v.val 0 = rGridPos v)
    (hrnL : ∀ v : Fin I.n, rNegList.getD v.val 0 = rGridNeg v)
    (sumPos sumNeg idx : ℕ) (h0 : ¬ idx < 9) (hE : idx < 9 + 9 * I.stepM) :
    let rel := idx - 9
    let eM : Fin I.stepM := ⟨rel / 9, Nat.div_lt_of_lt_mul (by omega)⟩
    sddCircWord I.n I.mPos I.stepU I.stepEps I.stepMBox I.stepUOverDM I.stepUOverQr
      sumPos sumNeg gList actTailList actHeadList actWList rPosList rNegList idx =
    [8, (I.stepTail eM).val, (I.stepHead eM).val, 0, 0, I.stepMBox * I.stepU, 0,
      I.stepStartNum rGridPos rGridNeg eM, 0][rel % 9]'(by
        simp only [List.length_cons, List.length_nil]
        exact Nat.mod_lt rel (Nat.zero_lt_succ 8)) := by
  intro rel eM
  have hM_def : I.stepM = 2 * I.n + 2 * I.mPos := rfl
  unfold sddCircWord; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  have hrel_def : idx - 9 = rel := rfl
  simp only [hrel_def]
  have hmf : rel % 9 = 0 ∨ rel % 9 = 1 ∨ rel % 9 = 2 ∨ rel % 9 = 3 ∨
      rel % 9 = 4 ∨ rel % 9 = 5 ∨ rel % 9 = 6 ∨ rel % 9 = 7 ∨ rel % 9 = 8 := by omega
  rcases hmf with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 <;>
    simp only [h9, List.getElem_cons_succ, List.getElem_cons_zero]
  · rfl
  · rw [if_neg (by decide), ite_true]
    change (if eM.val < I.n then _ else _) = (I.stepTail eM).val
    unfold SDDInstance.stepTail
    split_ifs with c1 c2 c3
    · rfl
    · rfl
    · exact htL ⟨eM.val - 2 * I.n, by have := eM.isLt; dsimp only [eM] at *; omega⟩
    · exact hhL ⟨eM.val - (2 * I.n + I.mPos), by have := eM.isLt; dsimp only [eM] at *; omega⟩
  · rw [if_neg (by decide), if_neg (by decide), ite_true]
    change (if eM.val < I.n then _ else _) = (I.stepHead eM).val
    unfold SDDInstance.stepHead
    split_ifs with c1 c2 c3
    · rfl
    · rfl
    · exact hhL ⟨eM.val - 2 * I.n, by have := eM.isLt; dsimp only [eM] at *; omega⟩
    · exact htL ⟨eM.val - (2 * I.n + I.mPos), by have := eM.isLt; dsimp only [eM] at *; omega⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), ite_true]
    change (if eM.val < I.n then _ else _) = I.stepStartNum rGridPos rGridNeg eM
    unfold SDDInstance.stepStartNum
    split_ifs with c1 c2
    · rw [hrpL ⟨eM.val, c1⟩]
    · rw [hrnL ⟨eM.val - I.n, by have := eM.isLt; dsimp only [eM] at *; omega⟩]
    · rfl
  · rfl

private theorem sddCircWord_circ_eq (I : SDDInstance)
    (gList actTailList actHeadList actWList rPosList rNegList : List ℕ)
    (hgL : ∀ v : Fin I.n, gList.getD v.val 0 = I.gNum v)
    (hwL : ∀ k : Fin I.mPos, actWList.getD k.val 0 = I.actWNum k)
    (sumPos sumNeg idx : ℕ)
    (hge : 10 + 9 * I.stepM + 3 * I.stepN + 4 + 1 + 3 * I.stepM + 1 + 2 * I.stepM ≤ idx)
    (hlt : idx < sddCircLen I.n I.mPos) :
    let oCirc := 10 + 9 * I.stepM + 3 * I.stepN + 4 + 1 + 3 * I.stepM + 1 + 2 * I.stepM
    let rel := idx - oCirc
    let B : Fin I.stepM := ⟨rel / 19, Nat.div_lt_of_lt_mul (by
      dsimp only [rel, oCirc, sddCircLen, SDDInstance.stepN, SDDInstance.stepM] at hge hlt ⊢
      omega)⟩
    sddCircWord I.n I.mPos I.stepU I.stepEps I.stepMBox I.stepUOverDM I.stepUOverQr
      sumPos sumNeg gList actTailList actHeadList actWList rPosList rNegList idx =
    [5, 1, 3, 3, 0, B.val, 0, 3, 3, 0, 0, 3, 1, I.stepConstNum B, 0, 3, 4, 1, 2][rel % 19]'(by
      simp only [List.length_cons, List.length_nil]
      exact Nat.mod_lt rel (Nat.zero_lt_succ 18)) := by
  intro oCirc rel B
  have hN_def : I.stepN = I.n + 1 := rfl
  have hM_def : I.stepM = 2 * I.n + 2 * I.mPos := rfl
  unfold sddCircWord; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hrel_def :
      idx - (10 + 9 * (2 * I.n + 2 * I.mPos) + 3 * (I.n + 1) + 4 + 1 +
        3 * (2 * I.n + 2 * I.mPos) + 1 + 2 * (2 * I.n + 2 * I.mPos)) = rel := rfl
  simp only [hrel_def]
  have hcond_eq :
      (if B.val < I.n then gList.getD B.val 0
       else if B.val < 2 * I.n then gList.getD (B.val - I.n) 0
       else if B.val < 2 * I.n + I.mPos then actWList.getD (B.val - 2 * I.n) 0
       else actWList.getD (B.val - (2 * I.n + I.mPos)) 0) =
      I.stepCondNum B := by
    unfold SDDInstance.stepCondNum
    split_ifs with c1 c2 c3
    · exact hgL ⟨B.val, c1⟩
    · exact hgL ⟨B.val - I.n, by omega⟩
    · exact hwL ⟨B.val - 2 * I.n, by omega⟩
    · exact hwL ⟨B.val - (2 * I.n + I.mPos), by omega⟩
  have hmf : rel % 19 = 0 ∨ rel % 19 = 1 ∨ rel % 19 = 2 ∨ rel % 19 = 3 ∨
      rel % 19 = 4 ∨ rel % 19 = 5 ∨ rel % 19 = 6 ∨ rel % 19 = 7 ∨
      rel % 19 = 8 ∨ rel % 19 = 9 ∨ rel % 19 = 10 ∨ rel % 19 = 11 ∨
      rel % 19 = 12 ∨ rel % 19 = 13 ∨ rel % 19 = 14 ∨ rel % 19 = 15 ∨
      rel % 19 = 16 ∨ rel % 19 = 17 ∨ rel % 19 = 18 := by omega
  rcases hmf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf |
      hf | hf | hf <;>
    simp only [hf, List.getElem_cons_succ, List.getElem_cons_zero]
  all_goals try rfl
  · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), ite_true]
    change 2 * (if B.val < I.n then gList.getD B.val 0
       else if B.val < 2 * I.n then gList.getD (B.val - I.n) 0
       else if B.val < 2 * I.n + I.mPos then actWList.getD (B.val - 2 * I.n) 0
       else actWList.getD (B.val - (2 * I.n + I.mPos)) 0) * I.stepUOverDM =
      2 * I.stepCondNum B * I.stepUOverDM
    rw [hcond_eq]

private theorem sddCircWord_dem_eq (I : SDDInstance)
    {rGridPos rGridNeg : Fin I.n → ℕ} (hr : I.ValidGridResidual rGridPos rGridNeg)
    (gList actTailList actHeadList actWList rPosList rNegList : List ℕ)
    (hrpL : ∀ v : Fin I.n, rPosList.getD v.val 0 = rGridPos v)
    (hrnL : ∀ v : Fin I.n, rNegList.getD v.val 0 = rGridNeg v)
    (sumPos sumNeg idx : ℕ)
    (hsumPos : sumPos = ∑ v : Fin I.n, rGridPos v)
    (hsumNeg : sumNeg = ∑ v : Fin I.n, rGridNeg v)
    (hge : 9 + 9 * I.stepM + 1 ≤ idx)
    (hlt : idx < 10 + 9 * I.stepM + 3 * I.stepN) :
    let rel := idx - (9 + 9 * I.stepM + 1)
    let vN : Fin I.stepN := ⟨rel / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    sddCircWord I.n I.mPos I.stepU I.stepEps I.stepMBox I.stepUOverDM I.stepUOverQr
      sumPos sumNeg gList actTailList actHeadList actWList rPosList rNegList idx =
    [2, (I.stepDemand rGridPos rGridNeg vN).toNat,
      (-(I.stepDemand rGridPos rGridNeg vN)).toNat][rel % 3]'(by
        simp only [List.length_cons, List.length_nil]
        exact Nat.mod_lt rel (Nat.zero_lt_succ 2)) := by
  intro rel vN
  have hN_def : I.stepN = I.n + 1 := rfl
  have hM_def : I.stepM = 2 * I.n + 2 * I.mPos := rfl
  unfold sddCircWord; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hrel_def : idx - (9 + 9 * (2 * I.n + 2 * I.mPos) + 1) = rel := rfl
  simp only [hrel_def]
  have hsum_eq : ∑ u : Fin I.n,
      (((rGridPos u : ℤ) - (rGridNeg u : ℤ)) * (I.stepUOverQr : ℤ)) =
      ((sumPos : ℤ) - (sumNeg : ℤ)) * (I.stepUOverQr : ℤ) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsumPos, hsumNeg]
    push_cast; rfl
  have hf3 : rel % 3 = 0 ∨ rel % 3 = 1 ∨ rel % 3 = 2 := by omega
  rcases hf3 with h3 | h3 | h3 <;> simp only [h3, List.getElem_cons_succ, List.getElem_cons_zero]
  · rfl
  · rw [if_neg (by decide), ite_true]
    change (if vN.val < I.n then _ else _) = (I.stepDemand rGridPos rGridNeg vN).toNat
    unfold SDDInstance.stepDemand
    split_ifs with hv hle
    · rw [hrpL ⟨vN.val, hv⟩]
      rcases hr.disjoint ⟨vN.val, hv⟩ with h0 | h0
      · rw [h0, Nat.zero_mul, Nat.cast_zero, zero_sub, neg_mul, ← Int.natCast_mul]
        exact (Int.toNat_of_nonpos (by omega)).symm
      · rw [h0, Nat.cast_zero, sub_zero, ← Int.natCast_mul, Int.toNat_natCast]
    · rw [hsum_eq]
      have : -(((sumPos : ℤ) - (sumNeg : ℤ)) * (I.stepUOverQr : ℤ)) =
          (((sumNeg - sumPos) * I.stepUOverQr : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle]; ring
      rw [this, Int.toNat_natCast]
    · rw [hsum_eq]
      have hlt' : (sumNeg : ℤ) ≤ sumPos := by exact_mod_cast Nat.le_of_not_le hle
      have hnn : (0 : ℤ) ≤ I.stepUOverQr := Int.natCast_nonneg _
      have : -(((sumPos : ℤ) - (sumNeg : ℤ)) * (I.stepUOverQr : ℤ)) ≤ 0 := by
        nlinarith only [hlt', hnn]
      exact (Int.toNat_of_nonpos this).symm
  · rw [if_neg (by decide), if_neg (by decide)]
    change (if vN.val < I.n then _ else _) = (-(I.stepDemand rGridPos rGridNeg vN)).toNat
    unfold SDDInstance.stepDemand
    split_ifs with hv hle
    · rw [hrnL ⟨vN.val, hv⟩]
      rcases hr.disjoint ⟨vN.val, hv⟩ with h0 | h0
      · rw [h0, Nat.cast_zero, zero_sub, neg_mul, neg_neg, ← Int.natCast_mul, Int.toNat_natCast]
      · rw [h0, Nat.zero_mul, Nat.cast_zero, sub_zero, ← Int.natCast_mul]
        exact (Int.toNat_of_nonpos (by omega)).symm
    · rw [hsum_eq, neg_neg]
      have : (((sumPos : ℤ) - (sumNeg : ℤ)) * (I.stepUOverQr : ℤ)) =
          (((sumPos - sumNeg) * I.stepUOverQr : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle]
      rw [this, Int.toNat_natCast]
    · rw [hsum_eq, neg_neg]
      have hlt' : (sumPos : ℤ) ≤ sumNeg := by exact_mod_cast Nat.le_of_not_le hle
      have hnn : (0 : ℤ) ≤ I.stepUOverQr := Int.natCast_nonneg _
      have : (((sumPos : ℤ) - (sumNeg : ℤ)) * (I.stepUOverQr : ℤ)) ≤ 0 := by
        nlinarith only [hlt', hnn]
      exact (Int.toNat_of_nonpos this).symm

private theorem sddCircWord_blkHdr_eq (I : SDDInstance)
    (gList actTailList actHeadList actWList rPosList rNegList : List ℕ)
    (sumPos sumNeg : ℕ) :
    let oBlk := 10 + 9 * I.stepM + 3 * I.stepN + 4 + 1 + 3 * I.stepM
    sddCircWord I.n I.mPos I.stepU I.stepEps I.stepMBox I.stepUOverDM I.stepUOverQr
      sumPos sumNeg gList actTailList actHeadList actWList rPosList rNegList oBlk = I.stepM := by
  intro oBlk
  have hN_def : I.stepN = I.n + 1 := rfl
  have hM_def : I.stepM = 2 * I.n + 2 * I.mPos := rfl
  unfold sddCircWord; dsimp only
  rw [if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_neg (by dsimp only [oBlk]; omega), if_neg (by dsimp only [oBlk]; omega),
    if_pos rfl]

private theorem sddCircWord_blk_eq (I : SDDInstance)
    (gList actTailList actHeadList actWList rPosList rNegList : List ℕ)
    (sumPos sumNeg idx : ℕ)
    (hge : 10 + 9 * I.stepM + 3 * I.stepN + 4 + 1 + 3 * I.stepM + 1 ≤ idx)
    (hlt : idx < 10 + 9 * I.stepM + 3 * I.stepN + 4 + 1 + 3 * I.stepM + 1 + 2 * I.stepM) :
    let rel := idx - (10 + 9 * I.stepM + 3 * I.stepN + 4 + 1 + 3 * I.stepM + 1)
    sddCircWord I.n I.mPos I.stepU I.stepEps I.stepMBox I.stepUOverDM I.stepUOverQr
      sumPos sumNeg gList actTailList actHeadList actWList rPosList rNegList idx =
    ([1, rel / 2])[rel % 2]'(by
      simp only [List.length_cons, List.length_nil]
      exact Nat.mod_lt rel (Nat.zero_lt_succ 1)) := by
  intro rel
  have hN_def : I.stepN = I.n + 1 := rfl
  have hM_def : I.stepM = 2 * I.n + 2 * I.mPos := rfl
  unfold sddCircWord; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hrel_def :
      idx - (10 + 9 * (2 * I.n + 2 * I.mPos) + 3 * (I.n + 1) + 4 + 1 +
        3 * (2 * I.n + 2 * I.mPos) + 1) = rel := rfl
  simp only [hrel_def]
  have hf2 : rel % 2 = 0 ∨ rel % 2 = 1 := by omega
  rcases hf2 with h2' | h2' <;> simp only [h2', List.getElem_cons_succ, List.getElem_cons_zero]
  · rfl
  · rfl

/-- Exact equality between the closed-form `sddCircWord` table and
`Code.encode (Value := ℕ) (I.stepCircData h rGridPos rGridNeg).sections`. -/
theorem sddEmitCirc_eq (I : SDDInstance) (h : I.Valid)
    {rGridPos rGridNeg : Fin I.n → ℕ} (hr : I.ValidGridResidual rGridPos rGridNeg)
    (gList actTailList actHeadList actWList rPosList rNegList : List ℕ)
    (hgL : ∀ v : Fin I.n, gList.getD v.val 0 = I.gNum v)
    (htL : ∀ k : Fin I.mPos, actTailList.getD k.val 0 = (I.actTail k).val)
    (hhL : ∀ k : Fin I.mPos, actHeadList.getD k.val 0 = (I.actHead k).val)
    (hwL : ∀ k : Fin I.mPos, actWList.getD k.val 0 = I.actWNum k)
    (hrpL : ∀ v : Fin I.n, rPosList.getD v.val 0 = rGridPos v)
    (hrnL : ∀ v : Fin I.n, rNegList.getD v.val 0 = rGridNeg v)
    (sumPos sumNeg : ℕ)
    (hsumPos : sumPos = ∑ v : Fin I.n, rGridPos v)
    (hsumNeg : sumNeg = ∑ v : Fin I.n, rGridNeg v) :
    (List.range (sddCircLen I.n I.mPos)).map
        (sddCircWord I.n I.mPos I.stepU I.stepEps I.stepMBox I.stepUOverDM I.stepUOverQr
          sumPos sumNeg gList actTailList actHeadList actWList rPosList rNegList) =
      Formalgo.Code.encode (Value := ℕ) (I.stepCircData h rGridPos rGridNeg).sections := by
  let d := I.stepCircData h rGridPos rGridNeg
  have hN_def : I.stepN = I.n + 1 := rfl
  have hM_def : I.stepM = 2 * I.n + 2 * I.mPos := rfl
  have hU_pos : 0 < I.stepU := h.stepU_pos
  -- Break down `Code.encode d.sections` into 7 explicit flat segments.
  let sEdges := (List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)
  let sDem := (List.ofFn fun v => NetData.signed (d.demand v)).flatMap (fun r => r.length :: r)
  let sGrp := (List.ofFn fun e : Fin I.stepM => [e.val, I.stepU]).flatMap (fun r => r.length :: r)
  let sBlk := (List.ofFn fun j : Fin I.stepM => [j.val]).flatMap (fun r => r.length :: r)
  let sCirc := (List.ofFn fun B : Fin I.stepM =>
      encodeSec (circuitRows I.stepU (d.cost B).circuit)).flatMap id
  have hlenE : sEdges.length = 9 * I.stepM := by
    have := flatMap_ofFn_uniform_length (w := 8) d.edgeRow
      (fun _ => by simp [NetData.edgeRow, NetData.signed])
    change sEdges.length = I.stepM * 9 at this; omega
  have hlenD : sDem.length = 3 * I.stepN := by
    have := flatMap_ofFn_uniform_length (w := 2) (fun v => NetData.signed (d.demand v))
      (fun _ => by simp [NetData.signed])
    change sDem.length = I.stepN * 3 at this; omega
  have hlenG : sGrp.length = 3 * I.stepM := by
    have := flatMap_ofFn_uniform_length (w := 2)
      (fun e : Fin I.stepM => [e.val, I.stepU]) (fun _ => rfl)
    change sGrp.length = I.stepM * 3 at this; omega
  have hlenB : sBlk.length = 2 * I.stepM := by
    have := flatMap_ofFn_uniform_length (w := 1)
      (fun j : Fin I.stepM => [j.val]) (fun _ => rfl)
    change sBlk.length = I.stepM * 2 at this; omega
  have hlenC_each : ∀ B : Fin I.stepM,
      (encodeSec (circuitRows I.stepU (d.cost B).circuit)).length = 19 := by
    intro B
    change (encodeSec (circuitRows I.stepU (sddQuadCircuit I.stepM B (I.stepConstNum B) I.stepU))).length = 19
    rw [sddQuadCircuit_encodeSec_eq I.stepM B (I.stepConstNum B) hU_pos]
    rfl
  have hlenC : sCirc.length = 19 * I.stepM := by
    unfold sCirc
    rw [List.length_flatMap]
    have hm : (List.ofFn fun B : Fin I.stepM =>
        encodeSec (circuitRows I.stepU (d.cost B).circuit)).map (fun r => (id r).length) =
        List.replicate I.stepM 19 := by
      apply List.ext_getElem (by simp)
      intro i _ h2
      simp only [List.getElem_map, List.getElem_ofFn, id_eq, List.getElem_replicate]
      exact hlenC_each ⟨i, by simpa using h2⟩
    rw [hm, List.sum_replicate, smul_eq_mul]; omega
  have hflat : Formalgo.Code.encode (Value := ℕ) d.sections =
      [6 + I.stepM, 1, 5, I.stepN, I.stepM, I.stepU, I.stepEps, 1, I.stepM] ++
      sEdges ++ [I.stepN] ++ sDem ++
      [1, 2, I.stepM, I.stepM, I.stepM] ++ sGrp ++ [I.stepM] ++ sBlk ++ sCirc := by
    rw [code_encode_sections]
    unfold CircData.sections NetData.sections encodeSec
    simp only [List.length_cons, List.length_nil, List.length_ofFn,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append]
    have hcirc_fm : (List.ofFn fun B : Fin d.K => circuitRows d.U (d.cost B).circuit).flatMap
        (fun s => s.length :: s.flatMap (fun r => r.length :: r)) = sCirc := by
      unfold sCirc encodeSec
      exact flatMap_ofFn_eq_flatMap_id
        (fun B : Fin I.stepM => circuitRows I.stepU (d.cost B).circuit)
        (fun s => s.length :: s.flatMap (fun r => r.length :: r))
    have h6 : d.K + 1 + 1 + 1 + 1 + 1 + 1 = 6 + I.stepM := by
      change I.stepM + 1 + 1 + 1 + 1 + 1 + 1 = 6 + I.stepM; omega
    rw [h6, hcirc_fm]
    change (6 + I.stepM) :: 1 :: 5 :: I.stepN :: I.stepM :: I.stepU :: I.stepEps :: 1 :: I.stepM ::
        (sEdges ++ I.stepN :: (sDem ++ 1 :: 2 :: I.stepM :: I.stepM :: I.stepM ::
          (sGrp ++ I.stepM :: (sBlk ++ sCirc)))) = _
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have htotLen : (Formalgo.Code.encode (Value := ℕ) d.sections).length = sddCircLen I.n I.mPos := by
    rw [hflat]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB, hlenC]
    dsimp only [sddCircLen, SDDInstance.stepN, SDDInstance.stepM]
    omega
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, htotLen]
  · intro idx h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hidx : idx < sddCircLen I.n I.mPos := by simpa using h1
    change _ = (Formalgo.Code.encode (Value := ℕ) d.sections)[idx]'h2
    simp only [hflat]
    -- Split by the 7 disjoint segments of `hflat`.
    let oDem := 9 + 9 * I.stepM
    let oJK := 10 + 9 * I.stepM + 3 * I.stepN
    let oGrp := oJK + 4
    let oBlk := oGrp + 1 + 3 * I.stepM
    let oCirc := oBlk + 1 + 2 * I.stepM
    by_cases h0 : idx < 9
    · -- Header `[6+m_c, 1, 5, n_c, m_c, U, eps, 1, m_c]`
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega)]
      rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
      interval_cases idx <;> simp [sddCircWord, SDDInstance.stepN, SDDInstance.stepM]
    · by_cases hE : idx < oDem
      · -- Edge section `sEdges` at `[9, 9 + 9 * m_c)`
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega)]
        rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        simp only [List.length_cons, List.length_nil]
        set rel := idx - 9
        have hrel : rel < I.stepM * 9 := by dsimp [rel, oDem] at *; omega
        have he_lt : rel / 9 < I.stepM := Nat.div_lt_of_lt_mul (by omega)
        let e : Fin d.m := ⟨rel / 9, he_lt⟩
        have hrow := flatMap_ofFn_uniform_getElem (k := d.m) (w := 9) (by omega)
          (fun e' : Fin d.m => (d.edgeRow e').length :: d.edgeRow e')
          (fun e' => by simp [NetData.edgeRow, NetData.signed]) rel hrel
        have hEqS : sEdges[rel]'(by omega) =
            ((d.edgeRow e).length :: d.edgeRow e)[rel % 9]'(by
              simp only [NetData.edgeRow, NetData.signed, List.length_cons]
              exact Nat.mod_lt rel (Nat.zero_lt_succ 8)) := by
          have : sEdges = (List.ofFn fun e' : Fin d.m => (d.edgeRow e').length :: d.edgeRow e').flatMap id :=
            flatMap_ofFn_eq_flatMap_id d.edgeRow (fun r => r.length :: r)
          simpa [this, e] using hrow
        let eM : Fin I.stepM := ⟨rel / 9, he_lt⟩
        have hrow_simp : (d.edgeRow e).length :: d.edgeRow e =
            [8, (I.stepTail eM).val, (I.stepHead eM).val, 0, 0, I.stepMBox * I.stepU, 0,
              I.stepStartNum rGridPos rGridNeg eM, 0] := by
          change [8, (I.stepTail eM).val, (I.stepHead eM).val, (0 : ℤ).toNat, (-(0 : ℤ)).toNat,
            ((I.stepMBox * I.stepU : ℕ) : ℤ).toNat,
            (-((I.stepMBox * I.stepU : ℕ) : ℤ)).toNat,
            ((I.stepStartNum rGridPos rGridNeg eM : ℕ) : ℤ).toNat,
            (-((I.stepStartNum rGridPos rGridNeg eM : ℕ) : ℤ)).toNat] = _
          rw [Int.toNat_natCast, Int.toNat_natCast, Int.toNat_zero, neg_zero,
            Int.toNat_zero, Int.toNat_of_nonpos (by omega), Int.toNat_of_nonpos (by omega)]
        have hEqS' : sEdges[rel]'(by omega) =
            [8, (I.stepTail eM).val, (I.stepHead eM).val, 0, 0, I.stepMBox * I.stepU, 0,
              I.stepStartNum rGridPos rGridNeg eM, 0][rel % 9]'(by
                simp only [List.length_cons, List.length_nil]
                exact Nat.mod_lt rel (Nat.zero_lt_succ 8)) := by
          rw [hEqS]; simp only [hrow_simp]
        rw [hEqS']
        exact sddCircWord_edges_eq I gList actTailList actHeadList actWList rPosList rNegList
          htL hhL hrpL hrnL sumPos sumNeg idx h0 hE
      · by_cases hD0 : idx = oDem
        · -- Demand section header `[n_c]`
          subst hD0
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega)]
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, hlenE, oDem]
          have hsub : 9 + 9 * I.stepM - (9 + 9 * I.stepM) = 0 := Nat.sub_self _
          simp only [hsub, List.getElem_cons_zero]
          unfold sddCircWord; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos rfl]
        · by_cases hD : idx < oJK
          · -- Demand rows `sDem` at `[oDem + 1, oJK)`
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
            rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE]; omega)]
            simp only [List.length_append, List.length_cons, List.length_nil, hlenE]
            set rel := idx - (oDem + 1)
            have hrel : rel < I.stepN * 3 := by dsimp [rel, oDem, oJK] at *; omega
            have hv_lt : rel / 3 < I.stepN := Nat.div_lt_of_lt_mul (by omega)
            let v : Fin d.n := ⟨rel / 3, hv_lt⟩
            let vN : Fin I.stepN := ⟨rel / 3, hv_lt⟩
            have hidx_eq : idx - (9 + 9 * I.stepM + 1) = rel := rfl
            simp only [hidx_eq]
            have hrow := flatMap_ofFn_uniform_getElem (k := d.n) (w := 3) (by omega)
              (fun u : Fin d.n => (NetData.signed (d.demand u)).length :: NetData.signed (d.demand u))
              (fun _ => by simp [NetData.signed]) rel hrel
            have hEqS : sDem[rel]'(by omega) =
                ((NetData.signed (d.demand v)).length :: NetData.signed (d.demand v))[rel % 3]'(by
                  simp only [NetData.signed, List.length_cons, List.length_nil]
                  exact Nat.mod_lt rel (Nat.zero_lt_succ 2)) := by
              have : sDem = (List.ofFn fun u : Fin d.n =>
                  (NetData.signed (d.demand u)).length :: NetData.signed (d.demand u)).flatMap id :=
                flatMap_ofFn_eq_flatMap_id (fun u => NetData.signed (d.demand u)) (fun r => r.length :: r)
              simpa [this, v] using hrow
            have hrow_simp : (NetData.signed (d.demand v)).length :: NetData.signed (d.demand v) =
                [2, (I.stepDemand rGridPos rGridNeg vN).toNat,
                  (-(I.stepDemand rGridPos rGridNeg vN)).toNat] := rfl
            have hEqS' : sDem[rel]'(by omega) =
                [2, (I.stepDemand rGridPos rGridNeg vN).toNat,
                  (-(I.stepDemand rGridPos rGridNeg vN)).toNat][rel % 3]'(by
                    simp only [List.length_cons, List.length_nil]
                    exact Nat.mod_lt rel (Nat.zero_lt_succ 2)) := by
              rw [hEqS]; simp only [hrow_simp]
            rw [hEqS']
            exact sddCircWord_dem_eq I hr gList actTailList actHeadList actWList rPosList rNegList
              hrpL hrnL sumPos sumNeg idx hsumPos hsumNeg
              (by dsimp only [oDem] at hE hD0; omega) hD
          · by_cases hJK : idx < oGrp + 1
            · -- `[1, 2, m_c, m_c, m_c]` at `[oJK, oGrp + 1)`
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
              rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
              simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]
              have hr5 : idx - oJK < 5 := by dsimp [oJK, oGrp] at *; omega
              have hsub : idx - (9 + 9 * I.stepM + 1 + 3 * I.stepN) = idx - oJK := by
                dsimp [oJK]; omega
              simp only [hsub]
              have hcases : idx = oJK ∨ idx = oJK + 1 ∨ idx = oJK + 2 ∨
                  idx = oJK + 3 ∨ idx = oJK + 4 := by dsimp [oJK, oGrp] at *; omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl
              · simp only [Nat.sub_self, List.getElem_cons_zero]
                unfold sddCircWord; dsimp only
                rw [if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_pos rfl]
              · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
                unfold sddCircWord; dsimp only
                rw [if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_pos rfl]
              · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
                unfold sddCircWord; dsimp only
                rw [if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_pos rfl]
              · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
                unfold sddCircWord; dsimp only
                rw [if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_pos rfl]
              · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
                unfold sddCircWord; dsimp only
                rw [if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_neg (by dsimp [oJK]; omega), if_neg (by dsimp [oJK]; omega),
                  if_pos rfl]
            · by_cases hG : idx < oBlk
              · -- Group rows `sGrp` at `[oGrp + 1, oBlk)`
                rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
                rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
                rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
                rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]; omega)]
                simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD]
                set rel := idx - (oGrp + 1)
                have hrel : rel < I.stepM * 3 := by dsimp [rel, oJK, oGrp, oBlk] at *; omega
                have hidx_eq : idx - (9 + 9 * I.stepM + 1 + 3 * I.stepN + 5) = rel := by
                  dsimp [rel, oJK, oGrp]; omega
                simp only [hidx_eq]
                have hrow := flatMap_ofFn_uniform_getElem (k := I.stepM) (w := 3) (by omega)
                  (fun e' : Fin I.stepM => [2, e'.val, I.stepU]) (fun _ => rfl) rel hrel
                have hEqS : sGrp[rel]'(by omega) =
                    ([2, rel / 3, I.stepU])[rel % 3]'(by
                      simp only [List.length_cons, List.length_nil]
                      exact Nat.mod_lt rel (Nat.zero_lt_succ 2)) := by
                  have : sGrp = (List.ofFn fun e' : Fin I.stepM => [2, e'.val, I.stepU]).flatMap id :=
                    flatMap_ofFn_eq_flatMap_id (fun e' : Fin I.stepM => [e'.val, I.stepU])
                      (fun r => r.length :: r)
                  simpa [this] using hrow
                rw [hEqS]
                unfold sddCircWord; dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by change ¬ idx < oDem; exact hE),
                  if_neg (by change idx ≠ oDem; exact hD0), if_neg (by change ¬ idx < oJK; exact hD),
                  if_neg (by dsimp [oJK, oGrp] at *; omega),
                  if_neg (by dsimp [oJK, oGrp] at *; omega),
                  if_neg (by dsimp [oJK, oGrp] at *; omega),
                  if_neg (by dsimp [oJK, oGrp] at *; omega),
                  if_neg (by dsimp [oJK, oGrp] at *; omega),
                  if_pos (by change idx < oBlk; exact hG)]
                have hrel_def : idx - (10 + 9 * (2 * I.n + 2 * I.mPos) + 3 * (I.n + 1) + 4 + 1) = rel := rfl
                simp only [hrel_def]
                have hf3 : rel % 3 = 0 ∨ rel % 3 = 1 ∨ rel % 3 = 2 := by omega
                rcases hf3 with h3 | h3 | h3 <;> simp [h3]
              · by_cases hB0 : idx = oBlk
                · -- `[m_c]` header for blocks
                  subst hB0
                  rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
                  rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
                  rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
                  simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]
                  have hsub : oBlk - (9 + 9 * I.stepM + 1 + 3 * I.stepN + 5 + 3 * I.stepM) = 0 := by
                    dsimp [oJK, oGrp, oBlk]; omega
                  simp only [hsub, List.getElem_cons_zero]
                  exact sddCircWord_blkHdr_eq I gList actTailList actHeadList actWList
                    rPosList rNegList sumPos sumNeg
                · by_cases hB : idx < oCirc
                  · -- Block rows `sBlk` at `[oBlk + 1, oCirc)`
                    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
                    rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]; omega)]
                    simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG]
                    set rel := idx - (oBlk + 1)
                    have hrel : rel < I.stepM * 2 := by dsimp [rel, oJK, oGrp, oBlk, oCirc] at *; omega
                    have hidx_eq : idx - (9 + 9 * I.stepM + 1 + 3 * I.stepN + 5 + 3 * I.stepM + 1) = rel := by
                      dsimp [rel, oJK, oGrp, oBlk]; omega
                    simp only [hidx_eq]
                    have hrow := flatMap_ofFn_uniform_getElem (k := I.stepM) (w := 2) (by omega)
                      (fun j : Fin I.stepM => [1, j.val]) (fun _ => rfl) rel hrel
                    have hEqS : sBlk[rel]'(by omega) =
                        ([1, rel / 2])[rel % 2]'(by
                          simp only [List.length_cons, List.length_nil]
                          exact Nat.mod_lt rel (Nat.zero_lt_succ 1)) := by
                      have : sBlk = (List.ofFn fun j : Fin I.stepM => [1, j.val]).flatMap id :=
                        flatMap_ofFn_eq_flatMap_id (fun j : Fin I.stepM => [j.val])
                          (fun r => r.length :: r)
                      simpa [this] using hrow
                    rw [hEqS]
                    exact sddCircWord_blk_eq I gList actTailList actHeadList actWList
                      rPosList rNegList sumPos sumNeg idx
                      (by dsimp only [oJK, oGrp, oBlk] at hG hB0; omega) hB
                  · -- Circuit sections `sCirc` at `[oCirc, oCirc + 19 * m_c)`
                    rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]; omega)]
                    simp only [List.length_append, List.length_cons, List.length_nil, hlenE, hlenD, hlenG, hlenB]
                    set rel := idx - oCirc
                    have hrel : rel < I.stepM * 19 := by
                      dsimp only [rel, oJK, oGrp, oBlk, oCirc, sddCircLen,
                        SDDInstance.stepN, SDDInstance.stepM] at *
                      omega
                    have hidx_eq : idx - (9 + 9 * I.stepM + 1 + 3 * I.stepN + 5 + 3 * I.stepM + 1 + 2 * I.stepM) = rel := by
                      dsimp [rel, oJK, oGrp, oBlk, oCirc]; omega
                    simp only [hidx_eq]
                    have hB_lt : rel / 19 < I.stepM := Nat.div_lt_of_lt_mul (by omega)
                    let B : Fin I.stepM := ⟨rel / 19, hB_lt⟩
                    have hrow := flatMap_ofFn_uniform_getElem (k := I.stepM) (w := 19) (by omega)
                      (fun B' : Fin I.stepM => encodeSec (circuitRows I.stepU (d.cost B').circuit))
                      hlenC_each rel hrel
                    have hEqS : sCirc[rel]'(by omega) =
                        (encodeSec (circuitRows I.stepU (d.cost B).circuit))[rel % 19]'(by
                          rw [hlenC_each]; exact Nat.mod_lt rel (Nat.zero_lt_succ 18)) := by
                      simpa [sCirc, B] using hrow
                    have hsecB : encodeSec (circuitRows I.stepU (d.cost B).circuit) =
                        [5, 1, 3, 3, 0, B.val, 0, 3, 3, 0, 0, 3, 1, I.stepConstNum B, 0, 3, 4, 1, 2] :=
                      sddQuadCircuit_encodeSec_eq I.stepM B (I.stepConstNum B) hU_pos
                    have hEqS' : sCirc[rel]'(by omega) =
                        [5, 1, 3, 3, 0, B.val, 0, 3, 3, 0, 0, 3, 1, I.stepConstNum B, 0, 3, 4, 1, 2][rel % 19]'(by
                          simp only [List.length_cons, List.length_nil]
                          exact Nat.mod_lt rel (Nat.zero_lt_succ 18)) := by
                      rw [hEqS]; simp only [hsecB]
                    rw [hEqS']
                    have hge_circ :
                        10 + 9 * I.stepM + 3 * I.stepN + 4 + 1 + 3 * I.stepM + 1 + 2 * I.stepM ≤ idx := by
                      dsimp only [oJK, oGrp, oBlk, oCirc] at hB; omega
                    exact sddCircWord_circ_eq I gList actTailList actHeadList actWList rPosList rNegList
                      hgL hwL sumPos sumNeg idx hge_circ hidx

/-! ## 5. Exact Bridge from `AcceptsDual` to `SDDRefinement` and Multi-Step Convergence -/

/-- Elementary completing-the-square lower bound for any bidirected grounded flow:
`(1/2) ‖M⁻¹ r‖_M² ≤ bidirCost f`. -/
theorem bidirCost_ge_half_energySq {n m : ℕ}
    {g : Fin n → ℝ} (hg : ∀ v, 0 < g v)
    (tail head : Fin m → Fin n) {w : Fin m → ℝ} (hw : ∀ e, 0 < w e)
    {r : Fin n → ℝ} {M_box : ℝ} (f : BidirFlow tail head r M_box) :
    (1 / 2 : ℝ) * energySq (groundedLaplacian g tail head w)
        ((groundedLaplacian g tail head w)⁻¹ *ᵥ r) ≤
      bidirCost g tail head w f := by
  let M := groundedLaplacian g tail head w
  let Δ : Fin n → ℝ := M⁻¹ *ᵥ r
  have hM_pd : M.PosDef := groundedLaplacian_posDef hg tail head (fun e => le_of_lt (hw e))
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hMΔ : M *ᵥ Δ = r := by
    simp only [Δ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  have hdot : Δ ⬝ᵥ r = energySq M Δ := by
    unfold energySq; rw [hMΔ]
  -- Expand Δ ⬝ᵥ r using flow conservation of f.
  have hsum_r : Δ ⬝ᵥ r =
      (∑ v : Fin n, Δ v * (f.gIn v - f.gOut v)) +
      (∑ e : Fin m, (Δ (head e) - Δ (tail e)) * (f.eFwd e - f.eBwd e)) := by
    have hdem : Δ ⬝ᵥ r =
        ∑ v : Fin n, Δ v *
          ((f.gIn v - f.gOut v) +
            (∑ e : Fin m, if head e = v then f.eFwd e else 0) -
            (∑ e : Fin m, if tail e = v then f.eFwd e else 0) +
            (∑ e : Fin m, if tail e = v then f.eBwd e else 0) -
            (∑ e : Fin m, if head e = v then f.eBwd e else 0)) := by
      unfold dotProduct
      exact Finset.sum_congr rfl fun v _ => by rw [f.demand v]
    rw [hdem]
    have hswap : ∀ (idx : Fin m → Fin n) (val : Fin m → ℝ),
        ∑ v : Fin n, Δ v * (∑ e : Fin m, if idx e = v then val e else 0) =
          ∑ e : Fin m, Δ (idx e) * val e := by
      intro idx val
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      rw [Finset.sum_eq_single (idx e)]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hE : (∑ e : Fin m, Δ (head e) * f.eFwd e) - (∑ e : Fin m, Δ (tail e) * f.eFwd e) +
        (∑ e : Fin m, Δ (tail e) * f.eBwd e) - (∑ e : Fin m, Δ (head e) * f.eBwd e) =
        ∑ e : Fin m, (Δ (head e) - Δ (tail e)) * (f.eFwd e - f.eBwd e) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [← hE]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hswap head f.eFwd, hswap tail f.eFwd, hswap tail f.eBwd, hswap head f.eBwd]
    ring
  -- Single-pair inequality: x, y ≥ 0, c > 0 ⟹ δ(x - y) - (1/2) c δ² ≤ x²/(2c) + y²/(2c).
  have hpair : ∀ {c x y δ : ℝ}, 0 < c → 0 ≤ x → 0 ≤ y →
      δ * (x - y) - (1 / 2 : ℝ) * c * δ ^ 2 ≤ x ^ 2 / (2 * c) + y ^ 2 / (2 * c) := by
    intro c x y δ hc hx hy
    have h1 : 0 ≤ (x - y - c * δ) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ 2 * x * y / (2 * c) := div_nonneg (by positivity) (by linarith)
    have hident : (x ^ 2 / (2 * c) + y ^ 2 / (2 * c)) - (δ * (x - y) - (1 / 2 : ℝ) * c * δ ^ 2) =
        (x - y - c * δ) ^ 2 / (2 * c) + 2 * x * y / (2 * c) := by
      field_simp [ne_of_gt hc]; ring
    linarith
  have hG : (∑ v : Fin n, Δ v * (f.gIn v - f.gOut v)) -
      (1 / 2 : ℝ) * ∑ v : Fin n, g v * (Δ v) ^ 2 ≤
      ∑ v : Fin n, ((f.gIn v) ^ 2 / (2 * g v) + (f.gOut v) ^ 2 / (2 * g v)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ => by
      have := hpair (hg v) (f.gIn_nonneg v) (f.gOut_nonneg v) (δ := Δ v)
      linarith
  have hE : (∑ e : Fin m, (Δ (head e) - Δ (tail e)) * (f.eFwd e - f.eBwd e)) -
      (1 / 2 : ℝ) * ∑ e : Fin m, w e * (Δ (tail e) - Δ (head e)) ^ 2 ≤
      ∑ e : Fin m, ((f.eFwd e) ^ 2 / (2 * w e) + (f.eBwd e) ^ 2 / (2 * w e)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ => by
      have := hpair (hw e) (f.eFwd_nonneg e) (f.eBwd_nonneg e) (δ := Δ (head e) - Δ (tail e))
      have hsq : (Δ (head e) - Δ (tail e)) ^ 2 = (Δ (tail e) - Δ (head e)) ^ 2 := by ring
      linarith
  have hquad : energySq M Δ =
      (∑ v : Fin n, g v * (Δ v) ^ 2) + ∑ e : Fin m, w e * (Δ (tail e) - Δ (head e)) ^ 2 :=
    groundedLaplacian_quadForm g tail head w Δ
  unfold bidirCost
  linarith

/-- Convert `p : Fin (n + 1) → ℝ` (`n` is `⋆`) to `Option (Fin n) → ℝ` (`none` is `⋆`). -/
def priceToOpt {n : ℕ} (p : Fin (n + 1) → ℝ) : Option (Fin n) → ℝ
  | some v => p ⟨v.val, by omega⟩
  | none => p ⟨n, by omega⟩

/-- Exact identity between `Certificate.dual` of `stepCircData` and `SDDRefinement.bidirDual`. -/
theorem stepCircData_dual_eq (I : SDDInstance) (h : I.Valid)
    {rGridPos rGridNeg : Fin I.n → ℕ} (hr : I.ValidGridResidual rGridPos rGridNeg)
    (p : Fin I.stepN → ℝ) :
    Certificate.dual ((I.stepCircData h rGridPos rGridNeg).problem
        (I.stepCircData_valid h hr).toShape) p =
      bidirDual I.gReal I.actTail I.actHead I.actWReal
        (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ) (priceToOpt p) := by
  let d := I.stepCircData h rGridPos rGridNeg
  let I_b := d.problem (I.stepCircData_valid h hr).toShape
  have hU_pos : (0 : ℝ) < I.stepU := by exact_mod_cast h.stepU_pos
  have hU_ne : (I.stepU : ℝ) ≠ 0 := ne_of_gt hU_pos
  have hQr_pos : (0 : ℝ) < I.Q_r := by exact_mod_cast h.Q_r_pos
  have hMbox_nn : (0 : ℝ) ≤ (I.stepMBox : ℝ) := Nat.cast_nonneg _
  have hq_ne : (I.stepUOverQr : ℝ) ≠ 0 := by
    have hq_pos : 0 < I.stepUOverQr := by
      unfold SDDInstance.stepUOverQr
      exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 16) h.D_M_pos) h.stepUMult_pos
    exact_mod_cast Nat.ne_of_gt hq_pos
  -- Rewrite objective and priceTerm for any flow g.
  have hobj_eq : ∀ g : Fin I.stepM → ℝ,
      I_b.objective g = ∑ e : Fin I.stepM, (g e) ^ 2 / (2 * I.stepCondReal e) := by
    intro g
    unfold BlockInstance.objective BlockInstance.totalCost
    change ∑ e : Fin I.stepM, I_b.cost e (I_b.load g) = _
    apply Finset.sum_congr rfl; intro e _
    change (sddQuadCircuit I.stepM e (I.stepConstNum e) I.stepU).cost (I_b.load g) = _
    rw [sddQuadCircuit_cost_eq, h.stepConstReal_eq e]
    congr 2
    unfold BlockInstance.load
    have hfilt : (Finset.univ.filter fun e' : Fin I.stepM => id e' = e) = {e} := by
      ext e'; simp [eq_comm]
    change ∑ e' ∈ Finset.univ.filter (fun e' : Fin I.stepM => id e' = e),
      ((I.stepU : ℝ) / I.stepU) * (g e' - ((0 : ℤ) : ℝ) / I.stepU) = g e
    rw [hfilt, Finset.sum_singleton]
    simp [div_self hU_ne]
  have hdem_sum : ∑ u : Fin I.stepN, p u * I_b.demand u =
      ∑ v : Fin I.n, (priceToOpt p (some v) - priceToOpt p none) * I.rGridReal rGridPos rGridNeg v := by
    have hsplit : ∑ u : Fin I.stepN, p u * I_b.demand u =
        (∑ v : Fin I.n, p ⟨v.val, by dsimp only [SDDInstance.stepN]; omega⟩ *
          I_b.demand ⟨v.val, by
            dsimp only [I_b, d, CircData.problem, NetData.problem, SDDInstance.stepCircData,
              SDDInstance.stepN]; omega⟩) +
        p ⟨I.n, by dsimp only [SDDInstance.stepN]; omega⟩ *
          I_b.demand ⟨I.n, by
            dsimp only [I_b, d, CircData.problem, NetData.problem, SDDInstance.stepCircData,
              SDDInstance.stepN]; omega⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [hsplit]
    have hv_dem : ∀ v : Fin I.n,
        I_b.demand ⟨v.val, by
          dsimp only [I_b, d, CircData.problem, NetData.problem, SDDInstance.stepCircData,
            SDDInstance.stepN]; omega⟩ =
          I.rGridReal rGridPos rGridNeg v := by
      intro v
      change (I.stepDemand rGridPos rGridNeg ⟨v.val, by dsimp only [SDDInstance.stepN]; omega⟩ : ℝ) / I.stepU = _
      dsimp only [SDDInstance.stepDemand, SDDInstance.rGridReal]
      rw [dif_pos v.isLt, SDDInstance.stepU_eq_Qr_mul]
      push_cast
      field_simp [ne_of_gt hQr_pos, hq_ne]
    have hstar_dem : I_b.demand ⟨I.n, by
          dsimp only [I_b, d, CircData.problem, NetData.problem, SDDInstance.stepCircData,
            SDDInstance.stepN]; omega⟩ =
        -(∑ v : Fin I.n, I.rGridReal rGridPos rGridNeg v) := by
      change (I.stepDemand rGridPos rGridNeg ⟨I.n, by dsimp only [SDDInstance.stepN]; omega⟩ : ℝ) / I.stepU = _
      dsimp only [SDDInstance.stepDemand, SDDInstance.rGridReal]
      rw [dif_neg (Nat.lt_irrefl _)]
      push_cast
      rw [neg_div, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl; intro v _
      rw [SDDInstance.stepU_eq_Qr_mul]
      push_cast
      field_simp [ne_of_gt hQr_pos, hq_ne]
    simp_rw [hv_dem, hstar_dem]
    rw [mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _
    simp only [priceToOpt]; ring
  have hflow_sum : ∀ g : Fin I.stepM → ℝ,
      ∑ u : Fin I.stepN, p u * I_b.G.inflow g u =
        ∑ e : Fin I.stepM, (p (I.stepHead e) - p (I.stepTail e)) * g e := by
    intro g
    change ∑ u : Fin I.stepN, p u *
        ∑ e : Fin I.stepM, ((if I.stepHead e = u then g e else 0) -
          (if I.stepTail e = u then g e else 0)) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ u : Fin I.stepN, p u * (if I.stepHead e = u then g e else 0) = p (I.stepHead e) * g e := by
      rw [Finset.sum_eq_single (I.stepHead e)]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ u : Fin I.stepN, p u * (if I.stepTail e = u then g e else 0) = p (I.stepTail e) * g e := by
      rw [Finset.sum_eq_single (I.stepTail e)]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; ring
  have hlag_eq : ∀ g : Fin I.stepM → ℝ,
      I_b.objective g + priceTerm I_b p g =
        (∑ v : Fin I.n, (priceToOpt p (some v) - priceToOpt p none) * I.rGridReal rGridPos rGridNeg v) +
        ∑ e : Fin I.stepM, ((g e) ^ 2 / (2 * I.stepCondReal e) -
          (p (I.stepHead e) - p (I.stepTail e)) * g e) := by
    intro g
    unfold priceTerm
    change I_b.objective g + ∑ u : Fin I.stepN, p u * (I_b.demand u - I_b.G.inflow g u) = _
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hobj_eq g, hdem_sum, hflow_sum g]
    rw [show (∑ e : Fin I.stepM, (g e) ^ 2 / (2 * I.stepCondReal e)) +
        ((∑ v : Fin I.n, (priceToOpt p (some v) - priceToOpt p none) * I.rGridReal rGridPos rGridNeg v) -
          ∑ e : Fin I.stepM, (p (I.stepHead e) - p (I.stepTail e)) * g e) =
        (∑ v : Fin I.n, (priceToOpt p (some v) - priceToOpt p none) * I.rGridReal rGridPos rGridNeg v) +
        ((∑ e : Fin I.stepM, (g e) ^ 2 / (2 * I.stepCondReal e)) -
          ∑ e : Fin I.stepM, (p (I.stepHead e) - p (I.stepTail e)) * g e) by ring,
      ← Finset.sum_sub_distrib]
  have hbidir_sum :
      bidirDual I.gReal I.actTail I.actHead I.actWReal
          (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ) (priceToOpt p) =
        (∑ v : Fin I.n, (priceToOpt p (some v) - priceToOpt p none) * I.rGridReal rGridPos rGridNeg v) +
        ∑ e : Fin I.stepM, arcDual (I.stepCondReal e) (I.stepMBox : ℝ) (p (I.stepHead e) - p (I.stepTail e)) := by
    unfold bidirDual
    rw [I.sum_stepM]
    have hG : (∑ v : Fin I.n,
        arcDual (I.stepCondReal ⟨v.val, by unfold SDDInstance.stepM; omega⟩) (I.stepMBox : ℝ)
          (p (I.stepHead ⟨v.val, by unfold SDDInstance.stepM; omega⟩) -
            p (I.stepTail ⟨v.val, by unfold SDDInstance.stepM; omega⟩))) +
      (∑ v : Fin I.n,
        arcDual (I.stepCondReal ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩) (I.stepMBox : ℝ)
          (p (I.stepHead ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩) -
            p (I.stepTail ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩))) =
      ∑ v : Fin I.n,
        (arcDual (I.gReal v) (I.stepMBox : ℝ) (priceToOpt p (some v) - priceToOpt p none) +
         arcDual (I.gReal v) (I.stepMBox : ℝ) (priceToOpt p none - priceToOpt p (some v))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      have hc1 : I.stepCondReal ⟨v.val, by unfold SDDInstance.stepM; omega⟩ = I.gReal v := by
        dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.gReal]
        rw [dif_pos v.isLt]
      have hc2 : I.stepCondReal ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩ = I.gReal v := by
        dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.gReal]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hv : (⟨I.n + v.val - I.n, by omega⟩ : Fin I.n) = v :=
          Fin.ext (Nat.add_sub_cancel_left I.n v.val)
        rw [hv]
      have hh1 : I.stepHead ⟨v.val, by unfold SDDInstance.stepM; omega⟩ = ⟨v.val, by unfold SDDInstance.stepN; omega⟩ := by
        dsimp only [SDDInstance.stepHead]; rw [dif_pos v.isLt]
      have ht1 : I.stepTail ⟨v.val, by unfold SDDInstance.stepM; omega⟩ = ⟨I.n, by unfold SDDInstance.stepN; omega⟩ := by
        dsimp only [SDDInstance.stepTail]; rw [dif_pos v.isLt]
      have hh2 : I.stepHead ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩ = ⟨I.n, by unfold SDDInstance.stepN; omega⟩ := by
        dsimp only [SDDInstance.stepHead]; rw [dif_neg (by omega), dif_pos (by omega)]
      have ht2 : I.stepTail ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩ = ⟨v.val, by unfold SDDInstance.stepN; omega⟩ := by
        dsimp only [SDDInstance.stepTail]; rw [dif_neg (by omega), dif_pos (by omega)]
        exact Fin.ext (by dsimp; omega)
      rw [hc1, hc2, hh1, ht1, hh2, ht2]; rfl
    have hE : (∑ k : Fin I.mPos,
        arcDual (I.stepCondReal ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩) (I.stepMBox : ℝ)
          (p (I.stepHead ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩) -
            p (I.stepTail ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩))) +
      (∑ k : Fin I.mPos,
        arcDual (I.stepCondReal ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩) (I.stepMBox : ℝ)
          (p (I.stepHead ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩) -
            p (I.stepTail ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩))) =
      ∑ k : Fin I.mPos,
        (arcDual (I.actWReal k) (I.stepMBox : ℝ) (priceToOpt p (some (I.actHead k)) - priceToOpt p (some (I.actTail k))) +
         arcDual (I.actWReal k) (I.stepMBox : ℝ) (priceToOpt p (some (I.actTail k)) - priceToOpt p (some (I.actHead k)))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      have hk1 : (⟨2 * I.n + k.val - 2 * I.n, by omega⟩ : Fin I.mPos) = k := Fin.ext (by dsimp; omega)
      have hk2 : (⟨2 * I.n + I.mPos + k.val - (2 * I.n + I.mPos), by omega⟩ : Fin I.mPos) = k :=
        Fin.ext (by dsimp; omega)
      have hc1 : I.stepCondReal ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩ = I.actWReal k := by
        dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.actWReal]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), hk1]
      have hc2 : I.stepCondReal ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩ = I.actWReal k := by
        dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.actWReal]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), hk2]
      have hh1 : I.stepHead ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩ =
          ⟨(I.actHead k).val, by unfold SDDInstance.stepN; exact lt_trans (I.actHead k).isLt (by omega)⟩ := by
        dsimp only [SDDInstance.stepHead]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; simp only [hk1]
      have ht1 : I.stepTail ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩ =
          ⟨(I.actTail k).val, by unfold SDDInstance.stepN; exact lt_trans (I.actTail k).isLt (by omega)⟩ := by
        dsimp only [SDDInstance.stepTail]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; simp only [hk1]
      have hh2 : I.stepHead ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩ =
          ⟨(I.actTail k).val, by unfold SDDInstance.stepN; exact lt_trans (I.actTail k).isLt (by omega)⟩ := by
        dsimp only [SDDInstance.stepHead]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; simp only [hk2]
      have ht2 : I.stepTail ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩ =
          ⟨(I.actHead k).val, by unfold SDDInstance.stepN; exact lt_trans (I.actHead k).isLt (by omega)⟩ := by
        dsimp only [SDDInstance.stepTail]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; simp only [hk2]
      rw [hc1, hc2, hh1, ht1, hh2, ht2]; rfl
    linarith
  -- Bounds equivalence for `InBounds I_b g`.
  have hbounds_iff : ∀ g : Fin I.stepM → ℝ,
      InBounds I_b g ↔ ∀ e, 0 ≤ g e ∧ g e ≤ (I.stepMBox : ℝ) := by
    intro g
    refine forall_congr' fun e => ?_
    change ((0 : ℤ) : ℝ) / I.stepU ≤ g e ∧ g e ≤ (((I.stepMBox * I.stepU : ℕ) : ℤ) : ℝ) / I.stepU ↔ _
    rw [Int.cast_zero, zero_div, Int.cast_natCast, Nat.cast_mul, mul_div_cancel_right₀ _ hU_ne]
  have hcond_pos : ∀ e : Fin I.stepM, 0 < I.stepCondReal e := fun e => by
    unfold SDDInstance.stepCondReal
    exact div_pos (by exact_mod_cast h.stepCondNum_pos e) (by exact_mod_cast h.D_M_pos)
  -- Minimizer gStar achieves `bidirDual`.
  let gStar : Fin I.stepM → ℝ := fun e =>
    min (I.stepMBox : ℝ) (max 0 (I.stepCondReal e * (p (I.stepHead e) - p (I.stepTail e))))
  have hgStar_in : InBounds I_b gStar := (hbounds_iff gStar).mpr fun e =>
    ⟨le_min hMbox_nn (le_max_left _ _), min_le_left _ _⟩
  have hgStar_eq : I_b.objective gStar + priceTerm I_b p gStar =
      bidirDual I.gReal I.actTail I.actHead I.actWReal
        (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ) (priceToOpt p) := by
    rw [hlag_eq gStar, hbidir_sum]
    rfl
  change Certificate.dual I_b p = _
  unfold Certificate.dual
  apply le_antisymm
  · apply csInf_le
    · refine ⟨bidirDual I.gReal I.actTail I.actHead I.actWReal
        (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ) (priceToOpt p), ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      change bidirDual I.gReal I.actTail I.actHead I.actWReal
        (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ) (priceToOpt p) ≤
        I_b.objective g + priceTerm I_b p g
      rw [hlag_eq g, hbidir_sum]
      have hgb := (hbounds_iff g).mp hg
      linarith [Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
        arcDual_le (hcond_pos e) (hgb e).1 (hgb e).2 (δ := p (I.stepHead e) - p (I.stepTail e))]
    · exact ⟨gStar, hgStar_in, hgStar_eq⟩
  · refine le_csInf ⟨_, ⟨gStar, hgStar_in, rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    change bidirDual I.gReal I.actTail I.actHead I.actWReal
      (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ) (priceToOpt p) ≤
      I_b.objective g + priceTerm I_b p g
    rw [hlag_eq g, hbidir_sum]
    have hgb := (hbounds_iff g).mp hg
    linarith [Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
      arcDual_le (hcond_pos e) (hgb e).1 (hgb e).2 (δ := p (I.stepHead e) - p (I.stepTail e))]

/-- Extract a `BidirFlow` with identical cost from any feasible flow of `stepCircData`. -/
theorem stepCircData_feasible_to_bidirFlow (I : SDDInstance) (h : I.Valid)
    {rGridPos rGridNeg : Fin I.n → ℕ} (hr : I.ValidGridResidual rGridPos rGridNeg)
    {f : Fin I.stepM → ℝ}
    (hf : ((I.stepCircData h rGridPos rGridNeg).problem
      (I.stepCircData_valid h hr).toShape).Feasible f) :
    ∃ fb : BidirFlow I.actTail I.actHead (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ),
      ((I.stepCircData h rGridPos rGridNeg).problem
        (I.stepCircData_valid h hr).toShape).objective f =
      bidirCost I.gReal I.actTail I.actHead I.actWReal fb := by
  have hU_pos : (0 : ℝ) < I.stepU := by exact_mod_cast h.stepU_pos
  have hU_ne : (I.stepU : ℝ) ≠ 0 := ne_of_gt hU_pos
  have hQr_pos : (0 : ℝ) < I.Q_r := by exact_mod_cast h.Q_r_pos
  have hfb : ∀ e : Fin I.stepM, 0 ≤ f e ∧ f e ≤ (I.stepMBox : ℝ) := fun e => by
    have h1 := hf.1 e
    change ((0 : ℤ) : ℝ) / I.stepU ≤ f e ∧ f e ≤ (((I.stepMBox * I.stepU : ℕ) : ℤ) : ℝ) / I.stepU at h1
    simpa [mul_div_cancel_right₀ _ hU_ne] using h1
  let fb : BidirFlow I.actTail I.actHead (I.rGridReal rGridPos rGridNeg) (I.stepMBox : ℝ) :=
    { gIn := fun v => f ⟨v.val, by unfold SDDInstance.stepM; omega⟩
      gOut := fun v => f ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩
      eFwd := fun k => f ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩
      eBwd := fun k => f ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩
      gIn_nonneg := fun v => (hfb _).1
      gIn_le := fun v => (hfb _).2
      gOut_nonneg := fun v => (hfb _).1
      gOut_le := fun v => (hfb _).2
      eFwd_nonneg := fun k => (hfb _).1
      eFwd_le := fun k => (hfb _).2
      eBwd_nonneg := fun k => (hfb _).1
      eBwd_le := fun k => (hfb _).2
      demand := fun v => by
        have hbal := hf.2 ⟨v.val, by
          dsimp only [CircData.problem, NetData.problem, SDDInstance.stepCircData,
            SDDInstance.stepN]; omega⟩
        change (⟨I.stepTail, I.stepHead⟩ : Digraph I.stepN I.stepM).inflow f
          ⟨v.val, by dsimp only [SDDInstance.stepN]; omega⟩ =
          (I.stepDemand rGridPos rGridNeg ⟨v.val, by dsimp only [SDDInstance.stepN]; omega⟩ : ℝ) / I.stepU at hbal
        rw [I.stepGraph_inflow_eq, dif_pos v.isLt] at hbal
        rw [hbal]
        dsimp only [SDDInstance.stepDemand, SDDInstance.rGridReal]
        rw [dif_pos v.isLt, SDDInstance.stepU_eq_Qr_mul]
        push_cast
        have hq_ne : (I.stepUOverQr : ℝ) ≠ 0 := by
          have hq_pos : 0 < I.stepUOverQr := by
            unfold SDDInstance.stepUOverQr
            exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 16) h.D_M_pos) h.stepUMult_pos
          exact_mod_cast Nat.ne_of_gt hq_pos
        field_simp [ne_of_gt hQr_pos, hq_ne] }
  refine ⟨fb, ?_⟩
  unfold BlockInstance.objective BlockInstance.totalCost bidirCost
  have hterm : ∀ e : Fin I.stepM,
      ((I.stepCircData h rGridPos rGridNeg).problem
        (I.stepCircData_valid h hr).toShape).cost e
        (((I.stepCircData h rGridPos rGridNeg).problem
          (I.stepCircData_valid h hr).toShape).load f) =
      (f e) ^ 2 / (2 * I.stepCondReal e) := by
    intro e
    change (sddQuadCircuit I.stepM e (I.stepConstNum e) I.stepU).cost _ = _
    rw [sddQuadCircuit_cost_eq, h.stepConstReal_eq e]
    congr 2
    unfold BlockInstance.load
    have hfilt : (Finset.univ.filter fun e' : Fin I.stepM => id e' = e) = {e} := by
      ext e'; simp [eq_comm]
    change ∑ e' ∈ Finset.univ.filter (fun e' : Fin I.stepM => id e' = e),
      ((I.stepU : ℝ) / I.stepU) * (f e' - ((0 : ℤ) : ℝ) / I.stepU) = f e
    rw [hfilt, Finset.sum_singleton]
    simp [div_self hU_ne]
  simp_rw [hterm]
  change ∑ e : Fin I.stepM, (f e) ^ 2 / (2 * I.stepCondReal e) = _
  rw [I.sum_stepM]
  have hG : (∑ v : Fin I.n,
        (f ⟨v.val, by unfold SDDInstance.stepM; omega⟩) ^ 2 /
          (2 * I.stepCondReal ⟨v.val, by unfold SDDInstance.stepM; omega⟩)) +
      (∑ v : Fin I.n,
        (f ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩) ^ 2 /
          (2 * I.stepCondReal ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩)) =
      ∑ v : Fin I.n, ((fb.gIn v) ^ 2 / (2 * I.gReal v) + (fb.gOut v) ^ 2 / (2 * I.gReal v)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    have hc1 : I.stepCondReal ⟨v.val, by unfold SDDInstance.stepM; omega⟩ = I.gReal v := by
      dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.gReal]
      rw [dif_pos v.isLt]
    have hc2 : I.stepCondReal ⟨I.n + v.val, by unfold SDDInstance.stepM; omega⟩ = I.gReal v := by
      dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.gReal]
      rw [dif_neg (by omega), dif_pos (by omega)]
      have hv : (⟨I.n + v.val - I.n, by omega⟩ : Fin I.n) = v :=
        Fin.ext (Nat.add_sub_cancel_left I.n v.val)
      rw [hv]
    rw [hc1, hc2]
  have hE : (∑ k : Fin I.mPos,
        (f ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩) ^ 2 /
          (2 * I.stepCondReal ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩)) +
      (∑ k : Fin I.mPos,
        (f ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩) ^ 2 /
          (2 * I.stepCondReal ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩)) =
      ∑ k : Fin I.mPos, ((fb.eFwd k) ^ 2 / (2 * I.actWReal k) + (fb.eBwd k) ^ 2 / (2 * I.actWReal k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hk1 : (⟨2 * I.n + k.val - 2 * I.n, by omega⟩ : Fin I.mPos) = k := Fin.ext (by dsimp; omega)
    have hk2 : (⟨2 * I.n + I.mPos + k.val - (2 * I.n + I.mPos), by omega⟩ : Fin I.mPos) = k :=
      Fin.ext (by dsimp; omega)
    have hc1 : I.stepCondReal ⟨2 * I.n + k.val, by unfold SDDInstance.stepM; omega⟩ = I.actWReal k := by
      dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.actWReal]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), hk1]
    have hc2 : I.stepCondReal ⟨2 * I.n + I.mPos + k.val, by unfold SDDInstance.stepM; omega⟩ = I.actWReal k := by
      dsimp only [SDDInstance.stepCondReal, SDDInstance.stepCondNum, SDDInstance.actWReal]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), hk2]
    rw [hc1, hc2]
  linarith

private theorem stepBidir_nonbinding_quad (I : SDDInstance) (h : I.Valid)
    (rG : Fin I.n → ℝ) (hr1 : ∀ v, |rG v| ≤ 1)
    (p : Fin I.stepN → ℝ)
    (hdual_pos : 0 < bidirDual I.gReal I.actTail I.actHead I.actWReal rG (I.stepMBox : ℝ)
      (priceToOpt p)) :
    let pTilde : Fin I.n → ℝ := fun v =>
      p ⟨v.val, by unfold SDDInstance.stepN; omega⟩ -
      p ⟨I.n, by unfold SDDInstance.stepN; omega⟩
    bidirDual I.gReal I.actTail I.actHead I.actWReal rG (I.stepMBox : ℝ) (priceToOpt p) =
      (1 / 2 : ℝ) * energySq I.matrix (I.matrix⁻¹ *ᵥ rG) -
      (1 / 2 : ℝ) * energySq I.matrix (pTilde - I.matrix⁻¹ *ᵥ rG) := by
  intro pTilde
  have hDM_pos : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  have hr2 : ∀ v : Fin I.n, |rG v| ≤ 2 := fun v => (hr1 v).trans (by norm_num)
  have hM3 : (3 : ℝ) ≤ (I.stepMBox : ℝ) := by
    have : 12 ≤ I.stepMBox := le_max_left _ _
    exact_mod_cast (by omega : 3 ≤ I.stepMBox)
  let f₀ := bidirStartFlow I.actTail I.actHead hr2 hM3
  have hf₀_le3 := bidirStartFlow_le_three I.actTail I.actHead hr2 hM3
  let K₀ : ℝ := ((5 * (I.n : ℝ) + (I.mPos : ℝ)) * (I.D_M : ℝ))
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hf₀_cost : bidirCost I.gReal I.actTail I.actHead I.actWReal f₀ ≤ K₀ := by
    have hc := bidirStartFlow_cost_le (g := I.gReal) (g_min := (1 : ℝ) / I.D_M) (by positivity)
      (fun v => div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (h.gNum_pos v)) (le_of_lt hDM_pos))
      I.actTail I.actHead (w := I.actWReal) (w_min := (1 : ℝ) / I.D_M) (by positivity)
      (fun k => div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (I.actWNum_pos k)) (le_of_lt hDM_pos))
      hr2 hM3
    have hrew : 5 * (I.n : ℝ) / ((1 : ℝ) / I.D_M) + (I.mPos : ℝ) / ((1 : ℝ) / I.D_M) = K₀ := by
      dsimp only [K₀]; field_simp [ne_of_gt hDM_pos]
    linarith only [hc, hrew]
  have hMbox_ge : max 12 (Real.sqrt (4 * (K₀ + 1) * ((I.W_max : ℝ) / I.D_M))) ≤ (I.stepMBox : ℝ) := by
    apply max_le
    · exact Nat.cast_le.mpr (le_max_left 12 (2 * (5 * I.n + I.mPos + 1) * I.W_max + 2))
    · rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have hmb_nat : 2 * (5 * I.n + I.mPos + 1) * I.W_max + 2 ≤ I.stepMBox :=
        le_max_right 12 (2 * (5 * I.n + I.mPos + 1) * I.W_max + 2)
      have hmb : (2 * (5 * (I.n : ℝ) + (I.mPos : ℝ) + 1) * (I.W_max : ℝ) + 2) ≤ (I.stepMBox : ℝ) := by
        have hmb' : ((2 * (5 * I.n + I.mPos + 1) * I.W_max + 2 : ℕ) : ℝ) ≤ (I.stepMBox : ℝ) :=
          Nat.cast_le.mpr hmb_nat
        push_cast at hmb'; exact hmb'
      have hDM1 : (1 : ℝ) ≤ (I.D_M : ℝ) := Nat.one_le_cast.mpr h.D_M_pos
      have hW_nn : (0 : ℝ) ≤ (I.W_max : ℝ) := Nat.cast_nonneg _
      have h1 : 4 * (K₀ + 1) * ((I.W_max : ℝ) / I.D_M) ≤
          4 * ((5 * (I.n : ℝ) + (I.mPos : ℝ) + 1) * (I.W_max : ℝ)) := by
        have hrew : 4 * (K₀ + 1) * ((I.W_max : ℝ) / I.D_M) =
            4 * (5 * (I.n : ℝ) + (I.mPos : ℝ)) * (I.W_max : ℝ) + 4 * ((I.W_max : ℝ) / I.D_M) := by
          dsimp only [K₀]; field_simp [ne_of_gt hDM_pos]
        rw [hrew]
        have hdiv : (I.W_max : ℝ) / I.D_M ≤ (I.W_max : ℝ) := div_le_self hW_nn hDM1
        linarith only [hdiv]
      have hW1 : (1 : ℝ) ≤ (I.W_max : ℝ) := Nat.one_le_cast.mpr h.W_max_pos
      have h2 : 4 * ((5 * (I.n : ℝ) + (I.mPos : ℝ) + 1) * (I.W_max : ℝ)) ≤
          (2 * (5 * (I.n : ℝ) + (I.mPos : ℝ) + 1) * (I.W_max : ℝ) + 2) ^ 2 := by
        have hn_nn : (0 : ℝ) ≤ I.n := Nat.cast_nonneg _
        have hm_nn : (0 : ℝ) ≤ I.mPos := Nat.cast_nonneg _
        nlinarith only [hW1, hn_nn, hm_nn]
      have h3 : (2 * (5 * (I.n : ℝ) + (I.mPos : ℝ) + 1) * (I.W_max : ℝ) + 2) ^ 2 ≤ (I.stepMBox : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmb 2
      linarith only [h1, h2, h3]
  have hdual_gt_neg1 : (-1 : ℝ) <
      bidirDual I.gReal I.actTail I.actHead I.actWReal rG (I.stepMBox : ℝ) (priceToOpt p) := by
    linarith only [hdual_pos]
  have hnb := bidirDual_nonbinding_and_exact h.gReal_pos I.actTail I.actHead h.actWReal_pos
    (K₀ := K₀) (w_max := (I.W_max : ℝ) / I.D_M)
    hK₀_nn (div_pos (Nat.cast_pos.mpr h.W_max_pos) hDM_pos)
    (fun v => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (((I.gNum_le_gMaxNum v).trans (le_max_left _ _)).trans (le_max_right _ _)))
      (le_of_lt hDM_pos))
    (fun k => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (((I.actWNum_le_wMaxNum k).trans (le_max_right _ _)).trans (le_max_right _ _)))
      (le_of_lt hDM_pos))
    hMbox_ge f₀ hf₀_le3.1 hf₀_le3.2.1 hf₀_le3.2.2.1 hf₀_le3.2.2.2 hf₀_cost hdual_gt_neg1
  rw [I.matrix_eq_active]
  exact hnb.2.2.2

/-- Bridge from `CircInput.accepts` (`AcceptsDual`) to one-step energy contraction
`‖p̃ - M⁻¹ r_grid‖_M ≤ (1/2) ‖M⁻¹ r_grid‖_M` whenever `∃ v, 3 / 4 ≤ |r_grid v|`. -/
theorem stepCircInput_accepts_contraction (I : SDDInstance) (h : I.Valid)
    {rGridPos rGridNeg : Fin I.n → ℕ} (hr : I.ValidGridResidual rGridPos rGridNeg)
    (hr_big : ∃ v : Fin I.n, (3 / 4 : ℝ) ≤ |I.rGridReal rGridPos rGridNeg v|)
    {y : Output} (hacc : (I.stepCircInput h hr).accepts y) :
    let pTilde : Fin I.n → ℝ := fun v =>
      y.price (n := I.stepN) ⟨v.val, by unfold SDDInstance.stepN; omega⟩ -
      y.price (n := I.stepN) ⟨I.n, by unfold SDDInstance.stepN; omega⟩
    energyNorm I.matrix (pTilde - I.matrix⁻¹ *ᵥ I.rGridReal rGridPos rGridNeg) ≤
      (1 / 2 : ℝ) * energyNorm I.matrix (I.matrix⁻¹ *ᵥ I.rGridReal rGridPos rGridNeg) := by
  intro pTilde
  set rG := I.rGridReal rGridPos rGridNeg
  set Λ_max : ℝ := (I.Λ_num : ℝ) / I.D_M
  have hDM_pos : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  have hΛ_pos : 0 < Λ_max := div_pos (by exact_mod_cast h.Λ_num_pos) hDM_pos
  have hU_pos : (0 : ℝ) < I.stepU := by exact_mod_cast h.stepU_pos
  -- 1. Lower bound 9 / (16 * Λ_max) ≤ ‖M⁻¹ rG‖_M².
  have hl2_rG : (9 / 16 : ℝ) ≤ l2Sq rG := by
    obtain ⟨v, hv⟩ := hr_big
    have h1 : (9 / 16 : ℝ) ≤ (rG v) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (rG v)]
    exact h1.trans (Finset.single_le_sum (fun u _ => sq_nonneg (rG u)) (Finset.mem_univ v))
  have hD_lo : 9 / (16 * Λ_max) ≤ energySq I.matrix (I.matrix⁻¹ *ᵥ rG) := by
    have h1 := energySq_inv_mulVec_ge h.matrix_posDef hΛ_pos (fun z => (h.spectral_bounds z).2) rG
    have h2 : (9 / 16 : ℝ) / Λ_max ≤ l2Sq rG / Λ_max :=
      div_le_div_of_nonneg_right hl2_rG (le_of_lt hΛ_pos)
    have hrew : (9 / 16 : ℝ) / Λ_max = 9 / (16 * Λ_max) := by ring
    linarith
  -- 2. Primal-dual bound from `AcceptsDual`.
  obtain ⟨_, _, _, hfeas, hobj_le⟩ := hacc
  dsimp only [SDDInstance.stepCircInput] at hfeas hobj_le
  obtain ⟨fb, hobj_eq⟩ := stepCircData_feasible_to_bidirFlow I h hr hfeas
  have hdual_eq := stepCircData_dual_eq I h hr (y.price (n := I.stepN))
  have hprim_lo : (1 / 2 : ℝ) * energySq I.matrix (I.matrix⁻¹ *ᵥ rG) ≤
      bidirCost I.gReal I.actTail I.actHead I.actWReal fb := by
    rw [I.matrix_eq_active]
    exact bidirCost_ge_half_energySq h.gReal_pos I.actTail I.actHead h.actWReal_pos fb
  have heps_eq : (I.stepCircData h rGridPos rGridNeg).ε = (1 / 16 : ℝ) := by
    unfold NetData.ε
    change (I.stepEps : ℝ) / (I.stepU : ℝ) = 1 / 16
    rw [SDDInstance.stepU_eq_16_eps]
    push_cast
    have he : (I.stepEps : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.stepEps_pos
    field_simp [he]
  have hdelta_le : (I.stepCircData h rGridPos rGridNeg).δ ≤ 1 / (32 * Λ_max) := by
    unfold NetData.δ
    dsimp only [SDDInstance.stepCircData, Λ_max]
    rw [Nat.cast_one]
    have h32 : 32 * ((I.Λ_num : ℝ) / I.D_M) ≤ (I.stepU : ℝ) := by
      have h1 : (32 * I.Λ_num : ℝ) ≤ (I.stepU : ℝ) := by exact_mod_cast h.step_32Λ_le_U
      have h2 : (1 : ℝ) ≤ (I.D_M : ℝ) := by exact_mod_cast h.D_M_pos
      have h3 : (I.Λ_num : ℝ) / I.D_M ≤ (I.Λ_num : ℝ) := div_le_self (Nat.cast_nonneg _) h2
      push_cast at h1; linarith only [h1, h3]
    exact one_div_le_one_div_of_le (by positivity) h32
  have happrox : (1 / 2 : ℝ) * energySq I.matrix (I.matrix⁻¹ *ᵥ rG) ≤
      (1 + 1 / 16 : ℝ) *
        bidirDual I.gReal I.actTail I.actHead I.actWReal rG (I.stepMBox : ℝ)
          (priceToOpt (y.price (n := I.stepN))) +
      1 / (32 * Λ_max) := by
    have hobj_eq' : ((I.stepCircData h rGridPos rGridNeg).problem
        (I.stepCircData_valid h hr).toShape).objective y.flow =
        bidirCost I.gReal I.actTail I.actHead I.actWReal fb := hobj_eq
    have hdual_eq' : Certificate.dual ((I.stepCircData h rGridPos rGridNeg).problem
        (I.stepCircData_valid h hr).toShape) y.price =
        bidirDual I.gReal I.actTail I.actHead I.actWReal (I.rGridReal rGridPos rGridNeg)
          (I.stepMBox : ℝ) (priceToOpt (y.price (n := I.stepN))) := hdual_eq
    rw [hobj_eq', hdual_eq', heps_eq] at hobj_le
    linarith only [hprim_lo, hobj_le, hdelta_le]
  -- 3. `dual > 0 > -1` ⇒ box constraints non-binding ⇒ exact quadratic dual.
  have hdual_pos : 0 < bidirDual I.gReal I.actTail I.actHead I.actWReal rG (I.stepMBox : ℝ)
      (priceToOpt (y.price (n := I.stepN))) :=
    sdd_dual_pos_of_approx hΛ_pos hD_lo happrox
  have hdual_quad := stepBidir_nonbinding_quad I h rG (I.rGridReal_abs_le_one h hr)
    (y.price (n := I.stepN)) hdual_pos
  -- 4. Apply `sdd_step_contraction`.
  exact sdd_step_contraction h.matrix_posDef.posSemidef hΛ_pos hD_lo hdual_quad happrox

/-- Upper bound on initial energy error `‖0 - z*‖_M ≤ n * (bMaxNum + 1) * D_M`. -/
theorem initial_energyNorm_le (I : SDDInstance) (h : I.Valid) :
    energyNorm I.matrix (0 - I.zStar) ≤ (I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ) := by
  have hDM : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  have hDb : (1 : ℝ) ≤ (I.D_b : ℝ) := by exact_mod_cast h.D_b_pos
  have hsq : energySq I.matrix (0 - I.zStar) ≤ l2Sq I.bReal / ((1 : ℝ) / I.D_M) := by
    have h1 : 0 - I.zStar = (-1 : ℝ) • I.zStar := by ext v; simp
    have h2 : energySq I.matrix (0 - I.zStar) = energySq I.matrix I.zStar := by
      rw [h1, energySq_smul]; norm_num
    rw [h2]
    exact energySq_inv_mulVec_le h.matrix_posDef (by positivity)
      (fun z => (h.spectral_bounds z).1) I.bReal
  have hl2 : l2Sq I.bReal ≤ (I.n : ℝ) * (I.bMaxNum : ℝ) ^ 2 := by
    unfold l2Sq
    calc
      ∑ v : Fin I.n, (I.bReal v) ^ 2 ≤ ∑ _v : Fin I.n, (I.bMaxNum : ℝ) ^ 2 := by
        apply Finset.sum_le_sum; intro v _
        have habs : |I.bReal v| ≤ (I.bMaxNum : ℝ) := by
          unfold SDDInstance.bReal
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < I.D_b)]
          have h1 : |(I.bPos v : ℝ) - I.bNeg v| ≤ (I.bMaxNum : ℝ) := by
            have hp : (I.bPos v : ℝ) ≤ I.bMaxNum := by exact_mod_cast I.bPos_le_bMaxNum v
            have hn : (I.bNeg v : ℝ) ≤ I.bMaxNum := by exact_mod_cast I.bNeg_le_bMaxNum v
            rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (I.bPos v),
              Nat.cast_nonneg (α := ℝ) (I.bNeg v)]
          exact (div_le_self (abs_nonneg _) hDb).trans h1
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (I.bReal v)]) habs
      _ = (I.n : ℝ) * (I.bMaxNum : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsq2 : energySq I.matrix (0 - I.zStar) ≤
      ((I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ)) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast h.n_pos
    have hDM1 : (1 : ℝ) ≤ (I.D_M : ℝ) := by exact_mod_cast h.D_M_pos
    have hrew : l2Sq I.bReal / ((1 : ℝ) / I.D_M) = l2Sq I.bReal * (I.D_M : ℝ) := by
      field_simp [ne_of_gt hDM]
    rw [hrew] at hsq
    have hmul : l2Sq I.bReal * (I.D_M : ℝ) ≤ (I.n : ℝ) * (I.bMaxNum : ℝ) ^ 2 * (I.D_M : ℝ) :=
      mul_le_mul_of_nonneg_right hl2 (le_of_lt hDM)
    have hnn : (0 : ℝ) ≤ (I.bMaxNum : ℝ) := Nat.cast_nonneg _
    have hcmp : (I.n : ℝ) * (I.bMaxNum : ℝ) ^ 2 * (I.D_M : ℝ) ≤
        ((I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ)) ^ 2 := by
      have h1 : (I.n : ℝ) ≤ (I.n : ℝ) ^ 2 := by nlinarith
      have h2 : (I.D_M : ℝ) ≤ (I.D_M : ℝ) ^ 2 := by nlinarith
      have h3 : (I.bMaxNum : ℝ) ^ 2 ≤ ((I.bMaxNum : ℝ) + 1) ^ 2 := by nlinarith
      calc (I.n : ℝ) * (I.bMaxNum : ℝ) ^ 2 * (I.D_M : ℝ)
          ≤ (I.n : ℝ) ^ 2 * ((I.bMaxNum : ℝ) + 1) ^ 2 * (I.D_M : ℝ) ^ 2 :=
            mul_le_mul (mul_le_mul h1 h3 (sq_nonneg _) (by positivity)) h2
              (le_of_lt hDM) (by positivity)
        _ = ((I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ)) ^ 2 := by ring
    linarith
  calc energyNorm I.matrix (0 - I.zStar) = Real.sqrt (energySq I.matrix (0 - I.zStar)) := rfl
    _ ≤ Real.sqrt (((I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq2
    _ = (I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ) := Real.sqrt_sq (by positivity)

/-- Exact integer snapping + `zCap` clamp update for one coordinate `v`:
given `zInt = zPos - zNeg`, residual scale `rMax`, `pTildeInt = posDiff - negDiff`,
denominator `den = D_M * D_p`, and clamp `zCap`, returns `(newPos, newNeg)`. -/
def snapCoordUpdate (zPos zNeg rMax posDiff negDiff den zCap : ℕ) : ℕ × ℕ :=
  let dPos := if negDiff ≤ posDiff then (rMax * (posDiff - negDiff)) / den else 0
  let dNeg := if posDiff < negDiff then (rMax * (negDiff - posDiff)) / den else 0
  let rawPos := zPos + dPos
  let rawNeg := zNeg + dNeg
  let cancel := min rawPos rawNeg
  (min zCap (rawPos - cancel), min zCap (rawNeg - cancel))

theorem snapCoordUpdate_le_cap (zPos zNeg rMax posDiff negDiff den zCap : ℕ) :
    (snapCoordUpdate zPos zNeg rMax posDiff negDiff den zCap).1 ≤ zCap ∧
    (snapCoordUpdate zPos zNeg rMax posDiff negDiff den zCap).2 ≤ zCap :=
  ⟨min_le_left _ _, min_le_left _ _⟩

/-- One-step refinement theorem connecting exact integer residual, `Q_r`-grid snapping,
`AcceptsDual`, and `snapCoordUpdate` (proving the `zCap` clamp is non-binding and
`‖z_next - z*‖_M ≤ (3/5) ‖z - z*‖_M + δ_vec / 5`). -/
theorem sddStep_one_step_refinement (I : SDDInstance) (h : I.Valid)
    (zPos zNeg : Fin I.n → ℕ)
    (hE_prev : energyNorm I.matrix
        ((fun v => ((zPos v : ℝ) - zNeg v) / I.D_z) - I.zStar) ≤
        energyNorm I.matrix (0 - I.zStar) + I.deltaVec / 2)
    (rPos rNeg : Fin I.n → ℕ) (rMax : ℕ) (hrMax_pos : 0 < rMax)
    (hr_exact : ∀ v : Fin I.n,
      ((rPos v : ℝ) - rNeg v) / I.D_res =
        (I.bReal - I.matrix *ᵥ (fun u => ((zPos u : ℝ) - zNeg u) / I.D_z)) v)
    (hr_disj : ∀ v : Fin I.n, rPos v = 0 ∨ rNeg v = 0)
    (hr_le : ∀ v : Fin I.n, rPos v + rNeg v ≤ rMax)
    (hr_att : ∃ v : Fin I.n, rPos v + rNeg v = rMax)
    (y : Output)
    (hacc : (I.stepCircInput h (rGridPos := fun v => (rPos v * I.Q_r) / rMax)
        (rGridNeg := fun v => (rNeg v * I.Q_r) / rMax)
        ⟨fun v => Nat.div_le_of_le_mul (by
            have := hr_le v; exact Nat.mul_le_mul_right I.Q_r (by omega)),
         fun v => Nat.div_le_of_le_mul (by
            have := hr_le v; exact Nat.mul_le_mul_right I.Q_r (by omega)),
         fun v => by rcases hr_disj v with h0 | h0 <;> simp [h0]⟩).accepts y) :
    let pStar := y.2.2.2.getD I.n (0, 0)
    let zNextPair : Fin I.n → ℕ × ℕ := fun v =>
      let pv := y.2.2.2.getD v.val (0, 0)
      snapCoordUpdate (zPos v) (zNeg v) rMax (pv.1 + pStar.2) (pv.2 + pStar.1)
        (I.D_M * y.2.1) I.zCap
    let zNext : Fin I.n → ℝ := fun v => ((zNextPair v).1 - (zNextPair v).2 : ℝ) / I.D_z
    energyNorm I.matrix (zNext - I.zStar) ≤
      (3 / 5 : ℝ) * energyNorm I.matrix
        ((fun v => ((zPos v : ℝ) - zNeg v) / I.D_z) - I.zStar) + I.deltaVec / 5 := by
  intro pStar zNextPair zNext
  let z : Fin I.n → ℝ := fun v => ((zPos v : ℝ) - zNeg v) / I.D_z
  let rGridPos : Fin I.n → ℕ := fun v => (rPos v * I.Q_r) / rMax
  let rGridNeg : Fin I.n → ℕ := fun v => (rNeg v * I.Q_r) / rMax
  have hr_valid : I.ValidGridResidual rGridPos rGridNeg :=
    ⟨fun v => Nat.div_le_of_le_mul (by
        have := hr_le v; exact Nat.mul_le_mul_right I.Q_r (by omega)),
     fun v => Nat.div_le_of_le_mul (by
        have := hr_le v; exact Nat.mul_le_mul_right I.Q_r (by omega)),
     fun v => by rcases hr_disj v with h0 | h0 <;> simp [rGridPos, rGridNeg, h0]⟩
  let rG : Fin I.n → ℝ := I.rGridReal rGridPos rGridNeg
  let S_r : ℝ := (rMax : ℝ) / I.D_res
  have hDM_pos : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  have hDz_pos : (0 : ℝ) < I.D_z := by exact_mod_cast h.D_z_pos
  have hDres_pos : (0 : ℝ) < I.D_res := by exact_mod_cast h.D_res_pos
  have hrMax_rpos : (0 : ℝ) < rMax := by exact_mod_cast hrMax_pos
  have hS_pos : 0 < S_r := div_pos hrMax_rpos hDres_pos
  have hQr_pos : (0 : ℝ) < I.Q_r := by exact_mod_cast h.Q_r_pos
  have hDp_pos : 0 < y.2.1 := hacc.1
  have hDp_rpos : (0 : ℝ) < y.2.1 := by exact_mod_cast hDp_pos
  -- Normalized residual `(b - M z) v / S_r = (rPos v - rNeg v) / rMax`.
  have hnorm_eq : ∀ v : Fin I.n, (I.bReal - I.matrix *ᵥ z) v / S_r = ((rPos v : ℝ) - rNeg v) / rMax := by
    intro v
    rw [← hr_exact v]
    dsimp only [S_r]
    field_simp [ne_of_gt hDres_pos, ne_of_gt hrMax_rpos]
  -- Existence of unit coordinate.
  have hr_norm : ∃ v : Fin I.n, 1 ≤ |(I.bReal - I.matrix *ᵥ z) v / S_r| := by
    obtain ⟨v, hv⟩ := hr_att
    refine ⟨v, ?_⟩
    rw [hnorm_eq v, abs_div, abs_of_pos hrMax_rpos, le_div_iff₀ hrMax_rpos, one_mul]
    rcases hr_disj v with h0 | h0
    · rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : rMax ≤ rNeg v)
    · rw [h0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : rMax ≤ rPos v)
  -- Grid snapping accuracy: `|rG v - (b - M z) v / S_r| ≤ 1 / Q_r`.
  have hr_snap_Qr : ∀ v : Fin I.n, |rG v - (I.bReal - I.matrix *ᵥ z) v / S_r| ≤ 1 / (I.Q_r : ℝ) := by
    intro v
    rw [hnorm_eq v]
    have hdiv_err : ∀ a : ℕ, |(((a * I.Q_r) / rMax : ℕ) : ℝ) / I.Q_r - (a : ℝ) / rMax| ≤ 1 / (I.Q_r : ℝ) := by
      intro a
      have h1 : (((a * I.Q_r) / rMax : ℕ) : ℝ) * rMax ≤ (a * I.Q_r : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (a * I.Q_r) rMax
      have h2 : (a * I.Q_r : ℝ) < ((((a * I.Q_r) / rMax : ℕ) : ℝ) + 1) * rMax := by
        have hlt := Nat.lt_mul_div_succ (a * I.Q_r) hrMax_pos
        rw [Nat.mul_comm rMax _] at hlt
        exact_mod_cast hlt
      have hle1 : (((a * I.Q_r) / rMax : ℕ) : ℝ) / I.Q_r ≤ (a : ℝ) / rMax := by
        rw [div_le_div_iff₀ hQr_pos hrMax_rpos]; linarith
      have hle2 : (a : ℝ) / rMax ≤ (((a * I.Q_r) / rMax : ℕ) : ℝ) / I.Q_r + 1 / (I.Q_r : ℝ) := by
        rw [← add_div, div_le_div_iff₀ hrMax_rpos hQr_pos]; linarith
      rw [abs_le]; constructor <;> linarith
    rcases hr_disj v with h0 | h0
    · have h0' : rGridPos v = 0 := by simp [rGridPos, h0]
      simp only [rG, SDDInstance.rGridReal, h0, h0', Nat.cast_zero, zero_sub]
      rw [show -(rGridNeg v : ℝ) / I.Q_r - -(rNeg v : ℝ) / rMax =
        -(((rGridNeg v : ℝ) / I.Q_r) - (rNeg v : ℝ) / rMax) by ring, abs_neg]
      exact hdiv_err (rNeg v)
    · have h0' : rGridNeg v = 0 := by simp [rGridNeg, h0]
      simp only [rG, SDDInstance.rGridReal, h0, h0', Nat.cast_zero, sub_zero]
      exact hdiv_err (rPos v)
  have hΛ_pos : 0 < (I.Λ_num : ℝ) / I.D_M := div_pos (by exact_mod_cast h.Λ_num_pos) hDM_pos
  have hg_pos : 0 < (1 : ℝ) / I.D_M := div_pos one_pos hDM_pos
  have hr_grid : ∀ v : Fin I.n,
      |rG v - (I.bReal - I.matrix *ᵥ z) v / S_r| ≤
        1 / (100 * Real.sqrt ((I.n : ℝ) * ((I.Λ_num : ℝ) / I.D_M) / ((1 : ℝ) / I.D_M))) := by
    intro v
    refine (hr_snap_Qr v).trans ?_
    have hratio : (I.n : ℝ) * ((I.Λ_num : ℝ) / I.D_M) / ((1 : ℝ) / I.D_M) = (I.n : ℝ) * (I.Λ_num : ℝ) := by
      field_simp [ne_of_gt hDM_pos]
    rw [hratio]
    have hn_rpos : (0 : ℝ) < I.n := by exact_mod_cast h.n_pos
    have hΛn_rpos : (0 : ℝ) < I.Λ_num := by exact_mod_cast h.Λ_num_pos
    apply one_div_le_one_div_of_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (I.n : ℝ) * (I.Λ_num : ℝ) := by
      have h1 : (1 : ℝ) ≤ I.n := by exact_mod_cast h.n_pos
      have h2 : (1 : ℝ) ≤ I.Λ_num := by exact_mod_cast h.Λ_num_pos
      nlinarith
    have hsqrt : Real.sqrt ((I.n : ℝ) * (I.Λ_num : ℝ)) ≤ (I.n : ℝ) * (I.Λ_num : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    unfold SDDInstance.Q_r
    push_cast
    linarith
  -- Coordinate with `|rG v*| ≥ 3/4` for contraction.
  have hr_big : ∃ v : Fin I.n, (3 / 4 : ℝ) ≤ |rG v| := by
    obtain ⟨v, hv⟩ := hr_norm
    refine ⟨v, ?_⟩
    have hsnap := hr_snap_Qr v
    have hQr100 : (100 : ℝ) ≤ I.Q_r := by
      unfold SDDInstance.Q_r
      have := h.n_pos; have := h.Λ_num_pos
      exact_mod_cast (by nlinarith : 100 ≤ 100 * I.n * I.Λ_num)
    have h100 : 1 / (I.Q_r : ℝ) ≤ (1 / 100 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hQr100
    have htri := abs_sub_abs_le_abs_sub ((I.bReal - I.matrix *ᵥ z) v / S_r) (rG v)
    rw [abs_sub_comm] at htri
    linarith
  let pTilde : Fin I.n → ℝ := fun v =>
    y.price (n := I.stepN) ⟨v.val, by unfold SDDInstance.stepN; omega⟩ -
    y.price (n := I.stepN) ⟨I.n, by unfold SDDInstance.stepN; omega⟩
  have hstep_c : energyNorm I.matrix (pTilde - I.matrix⁻¹ *ᵥ rG) ≤
      (1 / 2 : ℝ) * energyNorm I.matrix (I.matrix⁻¹ *ᵥ rG) :=
    stepCircInput_accepts_contraction I h hr_valid hr_big hacc
  -- First apply `sdd_one_step_refinement` to the exact unrounded update `zCand = z + S_r • pTilde`.
  let zCand : Fin I.n → ℝ := z + S_r • pTilde
  have hcand_err : energyNorm I.matrix (zCand - I.zStar) ≤
      (3 / 5 : ℝ) * energyNorm I.matrix (z - I.zStar) := by
    have h0 := sdd_one_step_refinement h.matrix_posDef hg_pos hΛ_pos
      (fun u => (h.spectral_bounds u).1) (fun u => (h.spectral_bounds u).2)
      hS_pos hr_norm hr_grid hstep_c (z_next := zCand) (δ_round := 0)
      (by simp [zCand, energyNorm, energySq])
    simpa [SDDInstance.zStar] using h0
  -- Bound `|zCand v|` to prove the `zCap` clamp never triggers!
  have hcand_norm : energyNorm I.matrix zCand ≤
      2 * (I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ) + 1 := by
    have hE0_le := initial_energyNorm_le I h
    have hE0_eq : energyNorm I.matrix I.zStar = energyNorm I.matrix (0 - I.zStar) := by
      have : 0 - I.zStar = (-1 : ℝ) • I.zStar := by ext u; simp
      rw [this, energyNorm_smul]; norm_num
    have hδ_le1 : I.deltaVec ≤ 1 := by
      unfold SDDInstance.deltaVec
      exact div_le_one_of_le₀ (by exact_mod_cast h.D_acc_pos) (Nat.cast_nonneg _)
    have htri : energyNorm I.matrix zCand ≤
        energyNorm I.matrix (zCand - I.zStar) + energyNorm I.matrix I.zStar := by
      have heq : zCand = (zCand - I.zStar) + I.zStar := by abel
      nth_rw 1 [heq]
      exact energyNorm_add_le h.matrix_posDef.posSemidef _ _
    have hE0_nn : 0 ≤ energyNorm I.matrix (0 - I.zStar) := energyNorm_nonneg _ _
    linarith
  have hcand_abs : ∀ v : Fin I.n,
      |zCand v| ≤ (I.D_M : ℝ) * (2 * (I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ) + 1) := by
    intro v
    have hlo := (h.spectral_bounds zCand).1
    have hv_sq : (zCand v) ^ 2 ≤ l2Sq zCand :=
      Finset.single_le_sum (fun u _ => sq_nonneg (zCand u)) (Finset.mem_univ v)
    have h1 : (zCand v) ^ 2 ≤ (I.D_M : ℝ) * energySq I.matrix zCand := by
      have hmul : (1 / (I.D_M : ℝ)) * (zCand v) ^ 2 ≤ energySq I.matrix zCand :=
        (mul_le_mul_of_nonneg_left hv_sq (le_of_lt hg_pos)).trans hlo
      have := mul_le_mul_of_nonneg_left hmul (le_of_lt hDM_pos)
      field_simp [ne_of_gt hDM_pos] at this
      linarith
    have hDM1 : (1 : ℝ) ≤ I.D_M := by exact_mod_cast h.D_M_pos
    have hsq_eq : energySq I.matrix zCand = (energyNorm I.matrix zCand) ^ 2 :=
      (Real.sq_sqrt (energySq_nonneg h.matrix_posDef.posSemidef zCand)).symm
    have h2 : (zCand v) ^ 2 ≤ ((I.D_M : ℝ) * energyNorm I.matrix zCand) ^ 2 := by
      rw [mul_pow, ← hsq_eq]
      have : (I.D_M : ℝ) ≤ (I.D_M : ℝ) ^ 2 := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right this (energySq_nonneg h.matrix_posDef.posSemidef _))
    have h3 : |zCand v| ≤ (I.D_M : ℝ) * energyNorm I.matrix zCand := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((zCand v) ^ 2)
          ≤ Real.sqrt (((I.D_M : ℝ) * energyNorm I.matrix zCand) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (I.D_M : ℝ) * energyNorm I.matrix zCand :=
            Real.sqrt_sq (mul_nonneg (le_of_lt hDM_pos) (energyNorm_nonneg _ _))
    exact h3.trans (mul_le_mul_of_nonneg_left hcand_norm (le_of_lt hDM_pos))
  -- Now prove `|zNext v - zCand v| ≤ 1 / D_z` for every `v`.
  have hcoord_err : ∀ v : Fin I.n, |zNext v - zCand v| ≤ 1 / (I.D_z : ℝ) := by
    intro v
    set pv := y.2.2.2.getD v.val (0, 0)
    set posD := pv.1 + pStar.2
    set negD := pv.2 + pStar.1
    set den := I.D_M * y.2.1
    have hden_pos : 0 < den := Nat.mul_pos h.D_M_pos hDp_pos
    have hden_rpos : (0 : ℝ) < den := by exact_mod_cast hden_pos
    have hpT_eq : pTilde v = ((posD : ℝ) - negD) / y.2.1 := by
      simp only [pTilde, Output.price, readNumber, posD, negD, pv, pStar]
      push_cast; ring
    have hcand_Dz : zCand v * I.D_z =
        ((zPos v : ℝ) - zNeg v) + (rMax : ℝ) * ((posD : ℝ) - negD) / den := by
      simp only [zCand, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, S_r, hpT_eq,
        SDDInstance.D_res, den]
      push_cast
      field_simp [ne_of_gt hDz_pos, ne_of_gt hDM_pos, ne_of_gt hDp_rpos]
    let dPos := if negD ≤ posD then (rMax * (posD - negD)) / den else 0
    let dNeg := if posD < negD then (rMax * (negD - posD)) / den else 0
    have hdelta_err : |((dPos : ℝ) - dNeg) - (rMax : ℝ) * ((posD : ℝ) - negD) / den| ≤ 1 := by
      have hdiv1 : ∀ a : ℕ, |((a / den : ℕ) : ℝ) - (a : ℝ) / den| ≤ 1 := by
        intro a
        have h1 : ((a / den : ℕ) : ℝ) * den ≤ (a : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self a den
        have h2 : (a : ℝ) < (((a / den : ℕ) : ℝ) + 1) * den := by
          have hlt := Nat.lt_mul_div_succ a hden_pos
          rw [Nat.mul_comm] at hlt
          exact_mod_cast hlt
        have hle1 : ((a / den : ℕ) : ℝ) ≤ (a : ℝ) / den := (le_div_iff₀ hden_rpos).mpr h1
        have hle2 : (a : ℝ) / den ≤ ((a / den : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ hden_rpos).mpr (by linarith)
        rw [abs_le]; constructor <;> linarith
      by_cases hle : negD ≤ posD
      · have hnot : ¬ posD < negD := by omega
        simp only [dPos, dNeg, if_pos hle, if_neg hnot, Nat.cast_zero, sub_zero]
        have hcast : (rMax : ℝ) * ((posD : ℝ) - negD) / den = ((rMax * (posD - negD) : ℕ) : ℝ) / den := by
          rw [Nat.cast_mul rMax, Nat.cast_sub hle]
        rw [hcast]
        exact hdiv1 (rMax * (posD - negD))
      · have hlt : posD < negD := by omega
        simp only [dPos, dNeg, if_neg hle, if_pos hlt, Nat.cast_zero, zero_sub]
        have hcast : (rMax : ℝ) * ((posD : ℝ) - negD) / den = -(((rMax * (negD - posD) : ℕ) : ℝ) / den) := by
          rw [Nat.cast_mul rMax, Nat.cast_sub (le_of_lt hlt)]; ring
        rw [hcast, show -(((rMax * (negD - posD)) / den : ℕ) : ℝ) -
          -(((rMax * (negD - posD) : ℕ) : ℝ) / den) =
          -((((rMax * (negD - posD)) / den : ℕ) : ℝ) - ((rMax * (negD - posD) : ℕ) : ℝ) / den) by ring,
          abs_neg]
        exact hdiv1 (rMax * (negD - posD))
    let rawPos := zPos v + dPos
    let rawNeg := zNeg v + dNeg
    let cancel := min rawPos rawNeg
    have hraw_diff : ((rawPos - cancel : ℕ) : ℝ) - ((rawNeg - cancel : ℕ) : ℝ) =
        ((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg) := by
      have h1 : cancel ≤ rawPos := min_le_left _ _
      have h2 : cancel ≤ rawNeg := min_le_right _ _
      rw [Nat.cast_sub h1, Nat.cast_sub h2]
      dsimp only [rawPos, rawNeg]; push_cast; ring
    have hraw_abs : |((rawPos - cancel : ℕ) : ℝ) - ((rawNeg - cancel : ℕ) : ℝ)| ≤ (I.zCap : ℝ) := by
      have htri : |(((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)) - zCand v * I.D_z| ≤ 1 := by
        rw [hcand_Dz]
        have heq : (((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)) -
            (((zPos v : ℝ) - zNeg v) + (rMax : ℝ) * ((posD : ℝ) - negD) / den) =
            ((dPos : ℝ) - dNeg) - (rMax : ℝ) * ((posD : ℝ) - negD) / den := by ring
        rw [heq]; exact hdelta_err
      have h1 : |((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)| ≤ |zCand v| * I.D_z + 1 := by
        have hsub := abs_sub_abs_le_abs_sub (((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)) (zCand v * I.D_z)
        rw [abs_mul, abs_of_pos hDz_pos] at hsub
        linarith
      have h2 := mul_le_mul_of_nonneg_right (hcand_abs v) (le_of_lt hDz_pos)
      rw [hraw_diff]
      unfold SDDInstance.zCap
      push_cast
      linarith
    have hpos_le_cap : rawPos - cancel ≤ I.zCap := by
      by_cases hle : rawPos ≤ rawNeg
      · have : cancel = rawPos := min_eq_left hle
        rw [this, Nat.sub_self]; exact Nat.zero_le _
      · have hgt : rawNeg < rawPos := by omega
        have : cancel = rawNeg := min_eq_right (le_of_lt hgt)
        rw [this] at hraw_abs ⊢
        rw [Nat.sub_self, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hraw_abs
        exact_mod_cast hraw_abs
    have hneg_le_cap : rawNeg - cancel ≤ I.zCap := by
      by_cases hle : rawNeg ≤ rawPos
      · have : cancel = rawNeg := min_eq_right hle
        rw [this, Nat.sub_self]; exact Nat.zero_le _
      · have hgt : rawPos < rawNeg := by omega
        have : cancel = rawPos := min_eq_left (le_of_lt hgt)
        rw [this] at hraw_abs ⊢
        rw [Nat.sub_self, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hraw_abs
        exact_mod_cast hraw_abs
    have hpair_eq : zNextPair v = (rawPos - cancel, rawNeg - cancel) := by
      dsimp only [zNextPair, snapCoordUpdate]
      rw [min_eq_right hpos_le_cap, min_eq_right hneg_le_cap]
    have hzNext_eq : zNext v = (((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)) / I.D_z := by
      dsimp only [zNext]
      rw [hpair_eq, hraw_diff]
    rw [hzNext_eq]
    have hrew : (((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)) / I.D_z - zCand v =
        ((((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)) - zCand v * I.D_z) / I.D_z := by
      field_simp [ne_of_gt hDz_pos]
    rw [hrew, abs_div, abs_of_pos hDz_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hDz_pos)
    rw [hcand_Dz]
    have heq : (((zPos v : ℝ) - zNeg v) + ((dPos : ℝ) - dNeg)) -
        (((zPos v : ℝ) - zNeg v) + (rMax : ℝ) * ((posD : ℝ) - negD) / den) =
        ((dPos : ℝ) - dNeg) - (rMax : ℝ) * ((posD : ℝ) - negD) / den := by ring
    rw [heq]; exact hdelta_err
  -- Deduce `energyNorm I.matrix (zNext - zCand) ≤ I.deltaVec / 5`.
  have hround_err : energyNorm I.matrix (zNext - zCand) ≤ I.deltaVec / 5 := by
    have hl2 : l2Sq (zNext - zCand) ≤ (I.n : ℝ) * (1 / (I.D_z : ℝ)) ^ 2 := by
      unfold l2Sq
      calc
        ∑ v : Fin I.n, ((zNext - zCand) v) ^ 2 ≤ ∑ _v : Fin I.n, (1 / (I.D_z : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro v _
          have h1 := hcoord_err v
          rw [Pi.sub_apply, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (zNext v - zCand v)]) h1
        _ = (I.n : ℝ) * (1 / (I.D_z : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsq : energySq I.matrix (zNext - zCand) ≤ (I.deltaVec / 5) ^ 2 := by
      have hup := (h.spectral_bounds (zNext - zCand)).2
      have hDM1 : (1 : ℝ) ≤ I.D_M := by exact_mod_cast h.D_M_pos
      have hΛ_le : (I.Λ_num : ℝ) / I.D_M ≤ (I.Λ_num : ℝ) := div_le_self (Nat.cast_nonneg _) hDM1
      have h1 : energySq I.matrix (zNext - zCand) ≤ (I.Λ_num : ℝ) * (I.n : ℝ) / (I.D_z : ℝ) ^ 2 := by
        have h2 := mul_le_mul hΛ_le hl2 (l2Sq_nonneg _) (Nat.cast_nonneg _)
        have hrew : (I.Λ_num : ℝ) * ((I.n : ℝ) * (1 / (I.D_z : ℝ)) ^ 2) =
            (I.Λ_num : ℝ) * (I.n : ℝ) / (I.D_z : ℝ) ^ 2 := by ring
        linarith only [hup, h2, hrew]
      have hnΛ1 : (1 : ℝ) ≤ (I.n : ℝ) * (I.Λ_num : ℝ) := by
        have h1' : (1 : ℝ) ≤ I.n := by exact_mod_cast h.n_pos
        have h2' : (1 : ℝ) ≤ I.Λ_num := by exact_mod_cast h.Λ_num_pos
        nlinarith only [h1', h2']
      have hDb1 : (1 : ℝ) ≤ I.D_b := by exact_mod_cast h.D_b_pos
      have hDa_pos : (0 : ℝ) < I.D_acc := by exact_mod_cast h.D_acc_pos
      have hDz_ge : 5 * (I.D_acc : ℝ) * ((I.n : ℝ) * (I.Λ_num : ℝ)) ≤ (I.D_z : ℝ) := by
        unfold SDDInstance.D_z SDDInstance.q_z
        push_cast
        have hpos : 0 ≤ 5 * (I.D_acc : ℝ) * (I.n : ℝ) * (I.Λ_num : ℝ) := by positivity
        nlinarith only [hpos, hDb1]
      have h2 : (I.Λ_num : ℝ) * (I.n : ℝ) / (I.D_z : ℝ) ^ 2 ≤ (I.deltaVec / 5) ^ 2 := by
        unfold SDDInstance.deltaVec
        have hsq_num : (I.Λ_num : ℝ) * (I.n : ℝ) ≤ ((I.n : ℝ) * (I.Λ_num : ℝ)) ^ 2 := by
          nlinarith only [hnΛ1]
        have hsq_den : (5 * (I.D_acc : ℝ) * ((I.n : ℝ) * (I.Λ_num : ℝ))) ^ 2 ≤ (I.D_z : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hDz_ge 2
        calc (I.Λ_num : ℝ) * (I.n : ℝ) / (I.D_z : ℝ) ^ 2
            ≤ ((I.n : ℝ) * (I.Λ_num : ℝ)) ^ 2 / (I.D_z : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hsq_num (sq_nonneg _)
          _ ≤ ((I.n : ℝ) * (I.Λ_num : ℝ)) ^ 2 /
              (5 * (I.D_acc : ℝ) * ((I.n : ℝ) * (I.Λ_num : ℝ))) ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_den
          _ = (1 / (I.D_acc : ℝ) / 5) ^ 2 := by
              have hne : (I.n : ℝ) * (I.Λ_num : ℝ) ≠ 0 := by linarith only [hnΛ1]
              field_simp [hne, ne_of_gt hDa_pos]
              exact div_self hne
      exact h1.trans h2
    calc energyNorm I.matrix (zNext - zCand) = Real.sqrt (energySq I.matrix (zNext - zCand)) := rfl
      _ ≤ Real.sqrt ((I.deltaVec / 5) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = I.deltaVec / 5 := Real.sqrt_sq (by unfold SDDInstance.deltaVec; positivity)
  -- Final triangle inequality!
  have htri := energyNorm_sub_le h.matrix_posDef.posSemidef zNext zCand I.zStar
  linarith only [hcand_err, hround_err, htri]

/-- Multi-step convergence wrapper (`sddIterLoop_spec`) from
`SDDRefinement.sdd_refinement_converges`: any sequence `z : ℕ → Fin I.n → ℝ` starting at
`z 0 = 0` that contracts by `‖z (t + 1) - z*‖_M ≤ (3/5) ‖z t - z*‖_M + δ_vec / 5` for every
`t < I.iters` satisfies `‖z I.iters - z*‖_M ≤ δ_vec`. -/
theorem sddIterLoop_spec (I : SDDInstance) (h : I.Valid)
    (z : ℕ → Fin I.n → ℝ) (hz0 : z 0 = 0)
    (hstep : ∀ t < I.iters,
      energyNorm I.matrix (z (t + 1) - I.zStar) ≤
        (3 / 5 : ℝ) * energyNorm I.matrix (z t - I.zStar) + I.deltaVec / 5) :
    energyNorm I.matrix (z I.iters - I.zStar) ≤ I.deltaVec := by
  -- Extend `z` past `I.iters` by repeating `I.zStar` so `sdd_refinement_converges` applies.
  let zExt : ℕ → Fin I.n → ℝ := fun t => if t ≤ I.iters then z t else I.zStar
  have hδ_pos : 0 < I.deltaVec := by
    unfold SDDInstance.deltaVec
    exact div_pos one_pos (by exact_mod_cast h.D_acc_pos)
  have hstep_all : ∀ t : ℕ,
      energyNorm I.matrix (zExt (t + 1) - I.zStar) ≤
        (3 / 5 : ℝ) * energyNorm I.matrix (zExt t - I.zStar) + I.deltaVec / 5 := by
    intro t
    by_cases ht : t < I.iters
    · have h1 : t ≤ I.iters := le_of_lt ht
      have h2 : t + 1 ≤ I.iters := ht
      simp only [zExt, if_pos h1, if_pos h2]
      exact hstep t ht
    · have h2 : ¬ t + 1 ≤ I.iters := by omega
      simp only [zExt, if_neg h2, sub_self]
      have h0 : energyNorm I.matrix (0 : Fin I.n → ℝ) = 0 := by
        simp [energyNorm, energySq]
      rw [h0]
      have hnn := energyNorm_nonneg I.matrix (zExt t - I.zStar)
      linarith
  have hT_cond : energyNorm I.matrix (zExt 0 - I.zStar) = 0 ∨
      2 * Real.log (2 * energyNorm I.matrix (zExt 0 - I.zStar) / I.deltaVec) ≤ (I.iters : ℝ) := by
    have hz0' : zExt 0 = 0 := by simp [zExt, hz0]
    rw [hz0']
    by_cases hE0 : energyNorm I.matrix (0 - I.zStar) = 0
    · exact Or.inl hE0
    · right
      have hE0_pos : 0 < energyNorm I.matrix (0 - I.zStar) :=
        lt_of_le_of_ne (energyNorm_nonneg _ _) (Ne.symm hE0)
      have hE0_le := initial_energyNorm_le I h
      set B : ℕ := 2 * I.n * (I.bMaxNum + 1) * I.D_M * I.D_acc + 2
      have harg_le : 2 * energyNorm I.matrix (0 - I.zStar) / I.deltaVec ≤ (B : ℝ) := by
        unfold SDDInstance.deltaVec
        rw [div_div_eq_mul_div, div_one]
        have hDa_nn : (0 : ℝ) ≤ (I.D_acc : ℝ) := Nat.cast_nonneg _
        have h1 : 2 * energyNorm I.matrix (0 - I.zStar) * (I.D_acc : ℝ) ≤
            2 * ((I.n : ℝ) * ((I.bMaxNum : ℝ) + 1) * (I.D_M : ℝ)) * (I.D_acc : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0_le (by norm_num)) hDa_nn
        dsimp only [B]; push_cast; linarith
      have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 B := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) B
      have hlog2_le : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      have hlog_le : Real.log (2 * energyNorm I.matrix (0 - I.zStar) / I.deltaVec) ≤
          (Nat.clog 2 B : ℝ) := by
        calc Real.log (2 * energyNorm I.matrix (0 - I.zStar) / I.deltaVec)
            ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 B) :=
              Real.log_le_log (by positivity) (harg_le.trans hB_le)
          _ = (Nat.clog 2 B : ℝ) * Real.log 2 := Real.log_pow 2 _
          _ ≤ (Nat.clog 2 B : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
          _ = (Nat.clog 2 B : ℝ) := mul_one _
      have hit : ((I.sddReqIters : ℕ) : ℝ) ≤ (I.iters : ℝ) := by exact_mod_cast h.iters_ge
      unfold SDDInstance.sddReqIters at hit
      push_cast at hit
      dsimp only [B] at hlog_le
      linarith
  have hconv := sdd_refinement_converges (by linarith : (0 : ℝ) ≤ I.deltaVec / 5)
    hδ_pos le_rfl hstep_all hT_cond
  simpa [zExt] using hconv

/-- Upper bound `D_z ≤ 20 * R ^ 5` confirming `O(log R)`-bit output denominator. -/
theorem SDDInstance.Valid.D_z_le_poly {I : SDDInstance} (h : I.Valid) :
    I.D_z ≤ 20 * I.R ^ 5 := by
  have hR2 : 2 ≤ I.R := h.R_ge_two
  have hn : I.n ≤ I.R := by unfold R; omega
  have hm : I.m ≤ I.R := by unfold R; omega
  have hDa : I.D_acc ≤ I.R := by unfold R; omega
  have hDb : I.D_b ≤ I.R := by unfold R; omega
  have hg : I.gMaxNum ≤ I.R := by unfold R; omega
  have hw : I.wMaxNum ≤ I.R := by unfold R; omega
  have hΛ : I.Λ_num ≤ 4 * I.R ^ 2 := by unfold Λ_num; nlinarith
  unfold D_z q_z
  calc 5 * I.D_acc * I.n * I.Λ_num * I.D_b
      ≤ 5 * I.R * I.R * (4 * I.R ^ 2) * I.R :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 hDa) hn) hΛ) hDb
    _ = 20 * I.R ^ 5 := by ring

/-! ## 6. Adaptive Disjoint-Slice `tapeFraction` Union Bound -/

/-- Conditioning on the prefix `bs.take off`, if for every length-`off` prefix `pre` the
conditional bad-slice fraction on `bs.drop off |>.take len` is `≤ p`, then the total
`tapeFraction N` of the combined event is `≤ p`. -/
theorem tapeFraction_cond_slice_le (off len N : ℕ) (h : off + len ≤ N)
    (bad : List Bool → List Bool → Prop) (p : ℝ)
    (hbad : ∀ pre : List Bool, pre.length = off →
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction len (bad pre) : ℝ) ≤ p) :
    (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
      (fun bs => bad (bs.take off) ((bs.drop off).take len)) : ℝ) ≤ p := by
  classical
  let rem := N - (off + len)
  have hN : N = off + len + rem := by omega
  let e : (Fin N → Fin 2) ≃ (Fin off → Fin 2) × (Fin len → Fin 2) × (Fin rem → Fin 2) :=
    { toFun := fun b =>
        (fun i => b ⟨i.val, by omega⟩,
         fun j => b ⟨off + j.val, by omega⟩,
         fun k => b ⟨off + len + k.val, by omega⟩)
      invFun := fun q i =>
        if h1 : i.val < off then q.1 ⟨i.val, h1⟩
        else if h2 : i.val < off + len then q.2.1 ⟨i.val - off, by omega⟩
        else q.2.2 ⟨i.val - (off + len), by omega⟩
      left_inv := fun b => by
        funext i; dsimp only
        split_ifs with h1 h2
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨q1, q2, q3⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_))
        · simp [i.isLt]
        · have h1 : ¬ off + j.val < off := by omega
          have h2 : off + j.val < off + len := by omega
          simp [h1, h2]
        · have h1 : ¬ off + len + k.val < off := by omega
          have h2 : ¬ off + len + k.val < off + len := by omega
          simp [h1, h2] }
  have htake : ∀ b : Fin N → Fin 2,
      ((List.ofFn b).map finTwoEquiv).take off = (List.ofFn (e b).1).map finTwoEquiv := by
    intro b
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    simp [e, List.getElem_take]
  have hslice : ∀ b : Fin N → Fin 2,
      (((List.ofFn b).map finTwoEquiv).drop off).take len =
        (List.ofFn (e b).2.1).map finTwoEquiv := by
    intro b
    apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp [e, List.getElem_take, List.getElem_drop]
  let SN := Finset.univ.filter fun b : Fin N → Fin 2 =>
    bad (((List.ofFn b).map finTwoEquiv).take off)
        ((((List.ofFn b).map finTwoEquiv).drop off).take len)
  let Sprod :=
    (Finset.univ :
      Finset ((Fin off → Fin 2) × (Fin len → Fin 2) × (Fin rem → Fin 2))).filter
      fun q => bad ((List.ofFn q.1).map finTwoEquiv) ((List.ofFn q.2.1).map finTwoEquiv)
  have hcard_eq : SN.card = Sprod.card := by
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [htake b, hslice b] at hb
      simpa [Sprod] using hb
    · intro b1 _ b2 _ hab; exact e.injective hab
    · intro q hq
      simp only [Sprod, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htake (e.symm q), hslice (e.symm q), e.apply_symm_apply]
      exact hq
  have hSprod_card : Sprod.card =
      ∑ q1 : Fin off → Fin 2,
        ((Finset.univ.filter fun q2 : Fin len → Fin 2 =>
          bad ((List.ofFn q1).map finTwoEquiv)
            ((List.ofFn q2).map finTwoEquiv)).card) * 2 ^ rem := by
    have hbi : Sprod = Finset.univ.biUnion fun q1 : Fin off → Fin 2 =>
        ({q1} : Finset (Fin off → Fin 2)) ×ˢ
        ((Finset.univ.filter fun q2 : Fin len → Fin 2 =>
          bad ((List.ofFn q1).map finTwoEquiv) ((List.ofFn q2).map finTwoEquiv)) ×ˢ
          (Finset.univ : Finset (Fin rem → Fin 2))) := by
      ext ⟨q1, q2, q3⟩
      simp [Sprod]
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro q1 _
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨q1, q2, q3⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hab (h1.1.symm.trans h2.1)
  unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction
  change (((SN.card : ℚ) / (2 : ℚ) ^ N : ℚ) : ℝ) ≤ p
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, hcard_eq, hSprod_card,
    hN, pow_add, pow_add]
  push_cast
  have h2off : (0 : ℝ) < (2 : ℝ) ^ off := by positivity
  have h2len : (0 : ℝ) < (2 : ℝ) ^ len := by positivity
  have h2rem : (0 : ℝ) < (2 : ℝ) ^ rem := by positivity
  have hrew : (∑ q1 : Fin off → Fin 2,
      ((Finset.univ.filter fun q2 : Fin len → Fin 2 =>
        bad ((List.ofFn q1).map finTwoEquiv) ((List.ofFn q2).map finTwoEquiv)).card : ℝ) *
      (2 : ℝ) ^ rem) / ((2 : ℝ) ^ off * (2 : ℝ) ^ len * (2 : ℝ) ^ rem) =
      (∑ q1 : Fin off → Fin 2,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction len
          (bad ((List.ofFn q1).map finTwoEquiv)) : ℝ)) / (2 : ℝ) ^ off := by
    rw [← Finset.sum_mul, mul_div_mul_right _ _ (ne_of_gt h2rem),
      mul_comm ((2 : ℝ) ^ off), ← div_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl; intro q1 _
    unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [hrew]
  calc
    (∑ q1 : Fin off → Fin 2,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction len
          (bad ((List.ofFn q1).map finTwoEquiv)) : ℝ)) / (2 : ℝ) ^ off
        ≤ (∑ _q1 : Fin off → Fin 2, p) / (2 : ℝ) ^ off := by
          apply div_le_div_of_nonneg_right _ (le_of_lt h2off)
          exact Finset.sum_le_sum fun q1 _ => hbad _ (by simp)
    _ = p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            mul_div_cancel_left₀ _ (ne_of_gt h2off)]

/-- Finite union bound for `tapeFraction` over `Finset.range k`. -/
theorem tapeFraction_exists_range_le (N k : ℕ) (P : ℕ → List Bool → Prop) :
    (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
      (fun bs => ∃ t < k, P t bs) : ℝ) ≤
      ∑ t ∈ Finset.range k, (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (P t) : ℝ) := by
  classical
  unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter fun b : Fin N → Fin 2 =>
        ∃ t < k, P t ((List.ofFn b).map finTwoEquiv)) ⊆
      (Finset.range k).biUnion fun t =>
        Finset.univ.filter fun b : Fin N → Fin 2 => P t ((List.ofFn b).map finTwoEquiv) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨t, ht, hPt⟩ := hb
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPt⟩⟩
  have hcard : (Finset.univ.filter fun b : Fin N → Fin 2 =>
        ∃ t < k, P t ((List.ofFn b).map finTwoEquiv)).card ≤
      ∑ t ∈ Finset.range k,
        (Finset.univ.filter fun b : Fin N → Fin 2 => P t ((List.ofFn b).map finTwoEquiv)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

end BlockFlow.Word.DirectedSpectral
