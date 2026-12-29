import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts
import BlockFlow.Word.BlockStep.Rhs
import BlockFlow.Word.BlockStep.Sizes.Words

/-! Word lengths of the packets. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver
open BlockFlow.Word.BlockStep.Sizes

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- The rational with a given real cast, `0` if there is none. -/
private noncomputable def ratOf (a : ℝ) : ℚ := by
  classical exact if h : ∃ q : ℚ, (q : ℝ) = a then h.choose else 0

private theorem ratOf_spec {a : ℝ} {w : ℕ}
    (h : ∃ q : ℚ, (q : ℝ) = a ∧ SignedRatio.Fits (encode q) w) :
    (ratOf a : ℝ) = a ∧ SignedRatio.Fits (encode (ratOf a)) w := by
  obtain ⟨q, hq, hf⟩ := h
  have he : ∃ q : ℚ, (q : ℝ) = a := ⟨q, hq⟩
  have h1 : ratOf a = he.choose := dif_pos he
  have h2 : ratOf a = q := by
    rw [h1]
    exact_mod_cast he.choose_spec.trans hq.symm
  rw [h2]
  exact ⟨hq, hf⟩

private theorem getD_ofFn {A : Type} {m : ℕ} (f : Fin m → A) (i : Fin m) (a : A) :
    (List.ofFn f).getD i.val a = f i := by
  simp [List.getD_eq_getElem?_getD]

private theorem slice_ofFn {A : Type} {m : ℕ} (f : Fin m → List A) (i : Fin m) :
    Segments.slice (Segments.encode (List.ofFn f)) i.val = f i := by
  rw [Segments.slice_encode (by simp)]
  simp

private theorem mapIdx_ofFn {A B : Type} {m : ℕ} (f : Fin m → A) (g : ℕ → A → B) :
    (List.ofFn f).mapIdx g = List.ofFn fun j => g j.val (f j) := by
  refine List.ext_getElem (by simp) fun a h₁ h₂ => ?_
  simp

/-- The size unit `(j+1)·(w + log R + a + 1)` of the packet words. -/
noncomputable def sizeUnit (R : ℝ) (j w a : ℕ) : ℕ := (j + 1) * (w + scaleBits R + a + 1)

/-- Lower thresholds on the scale words of a context. Larger values are
allowed. `U` is `sizeUnit d.R j w a`. -/
structure WordsFine {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (k : ℕ) {S : Type} (W₀ j w a n : ℕ)
    (size : Fin c.saddle.q → ℕ) (ctx : Ctx S) : Prop where
  bits_pos : 1 ≤ ctx.2.1.1.1
  bits : a + (166 * j + 4669) * scaleBits d.R ≤ ctx.2.1.1.1
  scale : ctx.2.1.1.2.1 = Precision.scale ctx.2.1.1.1
  widthBase : W₀ ≤ ctx.2.1.1.2.2
  width : 2 * ctx.2.1.2.1.1 + 120 * sizeUnit d.R j w a ≤ ctx.2.1.1.2.2
  radiusBits : (166 * j + 4669) * scaleBits d.R + 1 ≤ ctx.2.1.2.1.1
  fuel : 40 * sizeUnit d.R j w a ≤ 2 ^ ctx.2.1.2.1.2.1
  clamp : frameBound ctx.2.1.2.1.1 ≤ ctx.2.1.2.1.2.2
  reply : 2 ^ (5000 * sizeUnit d.R j w a) ≤ ctx.2.1.2.2.1.1
  cap : 2 ^ (5000 * sizeUnit d.R j w a) ≤ ctx.2.1.2.2.1.2
  solverGrid : ∀ i : Fin c.saddle.q,
    (ctx.2.2.1.getD i.val default).2.2.1 = grid (size i + 2) ctx.2.1.2.1.1
  radius : (decode ctx.2.1.2.2.2.2.1 : ℝ) = R c
  omega : (decode ctx.2.1.2.2.2.2.2.1 : ℝ) = storedTolerance c k
  guard : (decode ctx.2.1.2.2.2.2.2.2 : ℝ) = margin c k
  emptyMass : ∀ i : Fin c.saddle.q, size i = 0 → (ctx.2.2.1.getD i.val default).2.2.2 ≤ n

/-- Every stored context word of `q` saddle blocks has at most `V` bits. -/
structure WordsSmall {S : Type} (q V : ℕ) (ctx : Ctx S) : Prop where
  heads : ∀ i : Fin q, (ctx.2.2.1.getD i.val default).1 ≤ 2 ^ V ∧
    (ctx.2.2.1.getD i.val default).2.1 ≤ 2 ^ V ∧
    (ctx.2.2.1.getD i.val default).2.2.1 ≤ 2 ^ V
  words : ∀ t ∈ [ctx.2.1.1.1, ctx.2.1.1.2.1, ctx.2.1.1.2.2, ctx.2.1.2.1.1,
    ctx.2.1.2.1.2.1, ctx.2.1.2.1.2.2, ctx.2.1.2.2.1.1, ctx.2.1.2.2.1.2], t ≤ 2 ^ V
  ratios : ∀ t ∈ [ctx.2.1.2.2.2.1.1, ctx.2.1.2.2.2.1.2.1, ctx.2.1.2.2.2.1.2.2,
    ctx.2.1.2.2.2.2.1, ctx.2.1.2.2.2.2.2.1, ctx.2.1.2.2.2.2.2.2], SignedRatio.Fits t V
  members : ∀ m ∈ ctx.2.2.2.2, SignedRatio.Fits m.2.1 V ∧ SignedRatio.Fits m.2.2.1 V ∧
    SignedRatio.Fits m.2.2.2.1 V ∧ SignedRatio.Fits m.2.2.2.2 V

private theorem eq_ofFn_getD {A : Type} [Inhabited A] {m : ℕ} (l : List A) (h : l.length = m) :
    l = List.ofFn fun j : Fin m => l.getD j.val default := by
  refine List.ext_getElem (by simp [h]) fun a h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD, h₁]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- the contracts of `packet_sizes` on an arbitrary context
/-- **Good words.** Any context with the call's rows, the head masses on
occupied blocks and fine enough scale words meets `CtxGood`; if all its stored
words have `V` bits then so does every gathered packet. -/
theorem ctxGood_of_words : ∃ C : ℕ, ∀ (I : BlockInstance) (d : Problem I) (q : ℝ)
    (overlap k : ℕ) (c : Call d q overlap) (S : Type) [Layout S] [Formalgo.Code S ℕ]
    (F : Family) (κ : ℝ) (W₀ : ℕ),
    BlockWidth I k → k ≤ I.m →
    ∀ (j a w n : ℕ), BlockFlow.Ipm.Nonlinear.Size.ParameterEnvelope c j → κ ≤ 2 ^ a →
    ∀ (size : Fin c.saddle.q → ℕ) (order : ∀ i, Fiber c.saddle i ≃ Fin (size i)),
      DataWidths c k size order w →
      (∀ i, (src c i (order i)).loads = true → 0 < size i →
        ∃ L₀, CurvatureBound L₀ (localC c i (order i))) →
      n ≤ 2 ^ w → 2 ^ (C * (j + 1) * scaleBits d.R) ≤ n →
      ∀ primal : Fin c.saddle.N → ℕ,
        (∀ b, (primal b : ℝ) / n ≤ |c.saddle.F 0 b| ∧
          |c.saddle.F 0 b| - (primal b : ℝ) / n ≤ 1 / 2 ^ (C * (j + 1) * scaleBits d.R)) →
      ∀ ctx : Ctx S, CtxRows c F size order ctx →
        (∀ i : Fin c.saddle.q, 0 < size i → (ctx.2.2.1.getD i.val default).2.2.2 =
          ∑ b with c.saddle.blk b = i, primal b) →
        WordsFine c k W₀ j w a n size ctx →
        CtxGood c k F κ W₀ size order n ctx ∧
          ∀ V : ℕ, C * sizeUnit d.R j w a ≤ V → WordsSmall c.saddle.q V ctx →
          ∀ (offset : Fin c.saddle.N → Parts) (z : Mutable), LiveState c n z →
            ∀ i : Fin c.saddle.q,
            (gather ctx.2 (staticOf c n (slotsBy c.saddle size order) offset) z i.val).Bounded
              V := by
  obtain ⟨A, hA⟩ := rhs_of_cache
  refine ⟨3000000 + 200 * A, ?_⟩
  intro I d q overlap k c S _ _ F κ W₀ hw hk j a w n e hκ size order hdata hcurv hn hgrid
    primal hprimal ctx hrows hhead_eq hfine
  classical
  set C := 3000000 + 200 * A with hC
  set σ := scaleBits d.R with hσ
  set U := (j + 1) * (w + σ + a + 1) with hU
  have hσ1 : 1 ≤ σ := scaleBits_pos d.data.two_le
  have hsum1 : w + σ + a + 1 ≤ U := by rw [hU]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
  have hwU : w ≤ U := by omega
  have haU : a ≤ U := by omega
  have hU1 : 1 ≤ U := by omega
  have hJU : (j + 1) * σ ≤ U := by rw [hU]; exact Nat.mul_le_mul_left _ (by omega)
  have hjU : j + 1 ≤ U := (Nat.le_mul_of_pos_right _ hσ1).trans hJU
  set x := dyadicScale d.R with hxd
  have hxσ : x = 2 ^ σ := rfl
  have hx : (2 : ℝ) ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have xmono : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  set Z : ℝ := 2 ^ U with hZ
  have hZ2 : (2 : ℝ) ≤ Z := by
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hU1
    simpa using this
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have zmono : ∀ {a b : ℕ}, a ≤ b → Z ^ a ≤ Z ^ b := fun h => pow_le_pow_right₀ hZ1 h
  have zpow : ∀ t : ℕ, Z ^ t = (2 : ℝ) ^ (t * U) := fun t => by
    rw [hZ, ← pow_mul, Nat.mul_comm]
  have xZ : ∀ m t : ℕ, m ≤ t * (j + 1) → x ^ m ≤ Z ^ t := by
    intro m t h
    rw [zpow, hxσ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ?_
    calc σ * m ≤ σ * (t * (j + 1)) := Nat.mul_le_mul_left _ h
      _ = t * ((j + 1) * σ) := by ring
      _ ≤ t * U := Nat.mul_le_mul_left _ hJU
  have wZ : ∀ t : ℕ, (2 : ℝ) ^ (t * w) ≤ Z ^ t := fun t => by
    rw [zpow]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hwU)
  have wZ1 : (2 : ℝ) ^ w ≤ Z := by simpa using wZ 1
  -- sizes of the call
  obtain ⟨rs, vs, -, hu⟩ := call_initial c
  have hNp : (c.saddle.N : ℝ) + c.saddle.p ≤ x ^ (j + 20) := hu.dim.trans e.U_upper
  have hN : (c.saddle.N : ℝ) ≤ x ^ (j + 20) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hNp
  have hp : (c.saddle.p : ℝ) ≤ x ^ (j + 20) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hNp
  have hU0 : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hcut : cutoff (initialBound c) ≤ x ^ (j + 29) := by
    unfold cutoff
    rw [show j + 29 = 9 + (j + 20) by omega]
    exact mul_le_power hx0.le (constant_le_power hx (by norm_num)) e.U_upper hU0
  have hcut0 : 0 ≤ cutoff (initialBound c) := by unfold cutoff; positivity
  have hRv : 0 < R c := radius_pos c
  have hRx : R c ≤ x ^ (j + 31) := Size.response_power c e
  have hRZ : R c ≤ Z ^ 31 := hRx.trans (xZ _ _ (by omega))
  have hcutR : cutoff (initialBound c) ≤ R c := by
    change _ ≤ 7 * (initialBound c + cutoff (initialBound c))
    linarith
  have hR1 : 1 ≤ R c := by
    change 1 ≤ 7 * (initialBound c + cutoff (initialBound c))
    linarith [initialBound_one c]
  have hsizeN : ∀ i, size i ≤ c.saddle.N := fun i => by
    have h1 := Fintype.card_congr (order i)
    rw [Fintype.card_fin] at h1
    exact h1 ▸ (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hsizex : ∀ i, (size i : ℝ) ≤ x ^ (j + 20) := fun i =>
    (Nat.cast_le.2 (hsizeN i)).trans hN
  have hsizeZ : ∀ i, (size i : ℝ) ≤ Z ^ 20 := fun i => (hsizex i).trans (xZ _ _ (by omega))
  have hsizeU : ∀ i, size i ≤ 2 ^ (20 * U) := fun i => by
    have h1 := hsizeZ i
    rw [zpow] at h1
    exact_mod_cast h1
  -- the rational data
  obtain ⟨hdm, hdr⟩ := id hdata
  have hRq := ratOf_spec (hdr (R c) (by simp))
  have hρq := ratOf_spec (hdr (margin c k) (by simp))
  have hωq := ratOf_spec (hdr (storedTolerance c k) (by simp))
  have hNpos : 0 < c.saddle.N := by
    have h1 : 1 ≤ I.m := hw.1.trans hk
    change 0 < Fintype.card I.Coord
    exact Fintype.card_pos_iff.2 ⟨.inl ⟨0, h1⟩⟩
  obtain ⟨i0, j0⟩ : ∃ i0, Nonempty (Fin (size i0)) :=
    ⟨c.saddle.blk ⟨0, hNpos⟩, ⟨order _ ⟨⟨0, hNpos⟩, rfl⟩⟩⟩
  obtain ⟨j0⟩ := j0
  have hhq : (ratOf c.params.h : ℝ) = c.params.h ∧
      SignedRatio.Fits (encode (ratOf c.params.h)) w :=
    ratOf_spec (hdm i0 j0 (src c i0 (order i0)).h (by simp))
  have hαq : (ratOf c.params.alpha : ℝ) = c.params.alpha ∧
      SignedRatio.Fits (encode (ratOf c.params.alpha)) w :=
    ratOf_spec (hdm i0 j0 (src c i0 (order i0)).alpha (by simp))
  have hτq : (ratOf (src c i0 (order i0)).tau : ℝ) = (src c i0 (order i0)).tau ∧
      SignedRatio.Fits (encode (ratOf (src c i0 (order i0)).tau)) w :=
    ratOf_spec (hdm i0 j0 _ (by simp))
  set τ := (src c i0 (order i0)).tau with hτ
  have hbq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).base jj) (by simp))
  have hlq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).linear jj) (by simp))
  have hpq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).price jj) (by simp))
  have hmq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).mult jj) (by simp))
  -- the words of the context
  obtain ⟨hb1, hbκ, hscale, hW0, hWB, hBbits, hfle, hKle, hPle, hMle, hGword, hRw, hωw, hρw,
    hempty⟩ := hfine
  change 2 * ctx.2.1.2.1.1 + 120 * U ≤ ctx.2.1.1.2.2 at hWB
  change 40 * U ≤ 2 ^ ctx.2.1.2.1.2.1 at hfle
  change 2 ^ (5000 * U) ≤ ctx.2.1.2.2.1.1 at hPle
  change 2 ^ (5000 * U) ≤ ctx.2.1.2.2.1.2 at hMle
  set f := ctx.2.1.2.1.2.1 with hf
  set B := ctx.2.1.2.1.1 with hB
  set K := ctx.2.1.2.1.2.2 with hK
  set P := ctx.2.1.2.2.1.1 with hP
  set M := ctx.2.1.2.2.1.2 with hM
  set b := ctx.2.1.1.1 with hb
  set W := ctx.2.1.1.2.2 with hWd
  have hfuel : ∀ y : ℝ, |y| ≤ R c → |y| + 1 ≤ (2 : ℝ) ^ (31 * U + 1) ∧
      |y| + 1 ≤ (2 : ℝ) ^ exponentCap f := by
    intro y hy
    have h1 : |y| + 1 ≤ (2 : ℝ) ^ (31 * U + 1) := by
      rw [pow_succ, ← zpow]
      have := hy.trans hRZ
      have h2 : (1 : ℝ) ≤ Z ^ 31 := one_le_pow₀ hZ1
      linarith
    refine ⟨h1, h1.trans (pow_le_pow_right₀ one_le_two ?_)⟩
    unfold exponentCap
    omega
  have hRfuel : R c + 1 ≤ (2 : ℝ) ^ exponentCap f := by
    have := (hfuel (R c) (by rw [abs_of_pos hRv])).2
    rwa [abs_of_pos hRv] at this
  have hGB : ∀ i, gridBits (size i + 2) B ≤ 2 * B + 72 * U := by
    intro i
    have h1 : Nat.clog 2 (size i + 2 + 1) ≤ 20 * U + 2 := by
      refine Nat.clog_le_of_le_pow ?_
      have h2 := hsizeU i
      have h3 : 1 ≤ 2 ^ (20 * U) := Nat.one_le_two_pow
      rw [pow_add]
      omega
    unfold gridBits
    omega
  set head : Fin c.saddle.q → BlockHead := fun i => ctx.2.2.1.getD i.val default with hhead
  set G : Fin c.saddle.q → ℕ := fun i => (head i).2.2.1 with hG
  set f0 : Fin c.saddle.q → ℕ := fun i => (head i).2.2.2 with hf0
  set mem : ∀ i, Fin (size i) → CtxMember := fun i jj =>
    (Segments.slice ctx.2.2.2 i.val).getD jj.val default with hmem
  have hm1 : ∀ i (jj : Fin (size i)), (mem i jj).1 = ((order i).symm jj).val.val :=
    fun i jj => (hrows.member i jj).1
  have hslice : ∀ i : Fin c.saddle.q, Segments.slice ctx.2.2.2 i.val = List.ofFn (mem i) :=
    fun i => eq_ofFn_getD _ (hrows.count i)
  have dec : ∀ a : ℚ, decode (encode a) = a := Engine.RationalWords.domain.left
  set slot := slotsBy c.saddle size order with hslot
  have hslotj : ∀ i (jj : Fin (size i)), slot i ((order i).symm jj).val = jj.val := by
    intro i jj
    change slotsBy c.saddle size order i ((order i).symm jj).val = jj.val
    unfold slotsBy
    rw [dif_pos ((order i).symm jj).property]
    simp
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hgrid
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hninv : 1 / (n : ℝ) ≤ 1 / x ^ (C * (j + 1)) := by
    refine one_div_le_one_div_of_le (pow_pos hx0 _) ?_
    rw [hxσ, ← pow_mul, Nat.mul_comm]
    exact_mod_cast hgrid
  have herr : (1 : ℝ) / 2 ^ (C * (j + 1) * σ) = 1 / x ^ (C * (j + 1)) := by
    rw [hxσ, ← pow_mul, Nat.mul_comm σ]
  set E0 := 170 * j + 4800 with hE0
  set rateq : Fin c.saddle.q → Mutable → ℚ := fun i z =>
    rateQ n (f0 i) (List.ofFn (mem i)) (Incident.columns c.saddle n i (slot i)) z with hrateq
  set nq : Fin c.saddle.q → Mutable → (Fin c.saddle.N → Parts) → (jj : ℕ) → ℕ → ℚ :=
    fun i z offset jj m => numerQ f n (priceTableOf c n)
      (columnsAt (staticOf c n slot offset) i.val) z jj m with hnq
  set rhsq : ∀ i : Fin c.saddle.q, Mutable → (Fin c.saddle.N → Parts) → Fin (size i) → ℚ :=
    fun i z offset jj => qH f (gridVal n (Storage.read z.1.1 (mem i jj).1)) +
      nq i z offset jj.val (mem i jj).1 / rateq i z with hrhsq
  set row : ∀ i : Fin c.saddle.q, Mutable → (Fin c.saddle.N → Parts) → Fin (size i) → Member :=
    fun i z offset jj => ((mem i jj).2.1, (mem i jj).2.2.1, (mem i jj).2.2.2.1,
      (mem i jj).2.2.2.2, encode (rhsq i z offset jj)) with hrow
  set header : Fin c.saddle.q → Mutable → Header := fun i z =>
    (((head i).1, (head i).2.1), ctx.2.1.1, (B, f, G i, K), (P, M, n),
      (ctx.2.1.2.2.2.1.1, ctx.2.1.2.2.2.1.2.1, ctx.2.1.2.2.2.1.2.2, encode (rateq i z)),
      ctx.2.1.2.2.2.2) with hheader
  have hgather : ∀ offset z (i : Fin c.saddle.q),
      gather ctx.2 (staticOf c n slot offset) z i.val =
        (header i z, List.ofFn (row i z offset)) := by
    intro offset z i
    have h2 := hslice i
    have h3 := columnsAt_static c n slot offset i
    unfold gather
    simp only [h2]
    rw [show (staticOf c n slot offset).2.2 = n from rfl, mapIdx_ofFn]
    simp only [header, row, rhsq, nq, rateq, f0, G, head, h3]
    rfl
  have gridcast : ∀ p : Parts, (gridVal n p : ℝ) = FixedGrid.value n p := fun p => by
    unfold gridVal FixedGrid.value raw
    push_cast
    rfl
  -- facts on a live state
  have live : ∀ z, LiveState c n z →
      (∀ a, |(observe c.saddle n z).1 a| ≤ R c) ∧
      (∑ a, |(observe c.saddle n z).1 a|) ≤ cutoff (initialBound c) ∧
      (∑ j, |(observe c.saddle n z).2 j|) ≤ cutoff (initialBound c) := by
    intro z hz
    have h1 : 0 ≤ ∑ a, |(observe c.saddle n z).1 a| := sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |(observe c.saddle n z).2 j| := sum_nonneg fun _ _ => abs_nonneg _
    have hr : (∑ a, |(observe c.saddle n z).1 a|) ≤ cutoff (initialBound c) := by
      linarith [hz.norm]
    refine ⟨fun a => ?_, hr, by linarith [hz.norm]⟩
    exact ((single_le_sum (f := fun a => |(observe c.saddle n z).1 a|)
      (fun _ _ => abs_nonneg _) (mem_univ a)).trans hr).trans hcutR
  have hqH : ∀ z, LiveState c n z → ∀ a : Fin c.saddle.N,
      (qH f (gridVal n (Storage.read z.1.1 a.val)) : ℝ) = H ((observe c.saddle n z).1 a) ∧
      OnGrid (n * 2 ^ (31 * U + 1)) (qH f (gridVal n (Storage.read z.1.1 a.val))) := by
    intro z hz a
    have hg : (gridVal n (Storage.read z.1.1 a.val) : ℝ) = (observe c.saddle n z).1 a := by
      rw [gridcast]
      rfl
    have h1 := hfuel _ (hg ▸ (live z hz).1 a)
    refine ⟨?_, onGrid_qH hn0 (onGrid_gridVal _ _) h1.2 h1.1⟩
    rw [qH_cast _ _ h1.2, hg]
  have hrate : ∀ z, LiveState c n z → ∀ i, 0 < size i →
      (rateq i z : ℝ) = 200 * ((size i : ℝ) +
        (∑ a with c.saddle.blk a = i, |(observe c.saddle n z).1 a|) +
        (∑ a with c.saddle.blk a = i, (primal a : ℝ) / n) +
        ∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n *
          (1 + |(observe c.saddle n z).2 j|)) := fun z _ i hi => by
    have h1 := rateQ_eq c hn0 primal slot z i (order i) (mem i) (hm1 i)
    rw [← hhead_eq i hi] at h1
    exact h1
  have hrateZ : ∀ z, LiveState c n z → ∀ i, 0 ≤ (rateq i z : ℝ) ∧ (rateq i z : ℝ) ≤ Z ^ 40 := by
    intro z hz i
    rcases Nat.eq_zero_or_pos (size i) with h0 | hi
    · have h1 : (rateq i z : ℝ) = 200 * ((f0 i : ℝ) / n) := by
        have h2 : rateq i z = 200 * ((f0 i : ℚ) / n) :=
          rateQ_empty c n i (order i) h0 (mem i) (slot i) (f0 i) z
        rw [h2]
        push_cast
        rfl
      have h3 : (f0 i : ℝ) / n ≤ 1 := by
        rw [div_le_one hnr]
        exact_mod_cast hempty i h0
      have h4 : (200 : ℝ) ≤ Z ^ 40 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hZ2 40)
      rw [h1]
      exact ⟨mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hnr.le),
        le_trans (by linarith) h4⟩
    have hm := (sum_mass_le (fun j => (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n)
      (observe c.saddle n z).2
      (fun j => (mass_le_mBlock c hn0 i j).1.trans (mBlock_le_one c i j))).trans
      (add_le_add_right (live z hz).2.2 _)
    have h1 : (∑ a with c.saddle.blk a = i, |(observe c.saddle n z).1 a|) ≤
        cutoff (initialBound c) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans
        (live z hz).2.1
    have h2 : (∑ a with c.saddle.blk a = i, (primal a : ℝ) / n) ≤ initialBound c :=
      ((sum_le_sum fun a _ => (hprimal a).1).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)).trans
        hu.primal
    rw [hrate z hz i hi]
    refine ⟨le_trans (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (rate_lower (size i) n _ _ primal _ _), ?_⟩
    have h3 : (size i : ℝ) ≤ x ^ (j + 29) := (hsizex i).trans (xmono (by omega))
    have h4 : (c.saddle.p : ℝ) ≤ x ^ (j + 29) := hp.trans (xmono (by omega))
    have h5 : initialBound c ≤ x ^ (j + 29) := e.U_upper.trans (xmono (by omega))
    refine le_trans ?_ (xZ (10 + (j + 29)) 40 (by omega))
    rw [pow_add]
    have h8 : (0 : ℝ) ≤ x ^ (j + 29) := pow_nonneg hx0.le _
    have h10 : (1024 : ℝ) ≤ x ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 10)
    refine (mul_le_mul_of_nonneg_left (show _ ≤ 5 * x ^ (j + 29) by linarith)
      (by norm_num : (0 : ℝ) ≤ 200)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h10) h8
  have hrate200 : ∀ z, LiveState c n z → ∀ i, 0 < size i →
      200 * (size i : ℝ) ≤ (rateq i z : ℝ) ∧ 200 ≤ (rateq i z : ℝ) := by
    intro z hz i hi
    have h1 : (1 : ℝ) ≤ size i := by exact_mod_cast hi
    have h2 : 200 * (size i : ℝ) ≤ (rateq i z : ℝ) := by
      rw [hrate z hz i hi]
      exact rate_lower (size i) n _ _ primal _ _
    exact ⟨h2, le_trans (by linarith) h2⟩
  -- the right side
  have hrhsb : ∀ offset z, LiveState c n z → ∀ i (jj : Fin (size i)),
      |(nq i z offset jj.val (mem i jj).1 : ℝ) - numer c (observe c.saddle n z).1
          (observe c.saddle n z).2 ((order i).symm jj).val| ≤ 1 / x ^ E0 ∧
      |numer c (observe c.saddle n z).1 (observe c.saddle n z).2 ((order i).symm jj).val| ≤
        Z ^ 52 := by
    intro offset z hz i jj
    set a := ((order i).symm jj).val with ha
    have hblk : c.saddle.blk a = i := ((order i).symm jj).property
    have hinj : ∀ b, c.saddle.blk b = i → slot i b = slot i a → b = a := by
      intro b hb' h
      change slotsBy c.saddle size order i b = slotsBy c.saddle size order i a at h
      unfold slotsBy at h
      rw [dif_pos hb', dif_pos hblk] at h
      exact congrArg Subtype.val ((order i).injective (Fin.val_injective h))
    have h1 := hA I d q overlap c n f hn0 hRfuel slot offset z hz i a hblk hinj
    rw [hslotj i jj, ← hm1 i jj] at h1
    constructor
    · refine h1.trans ?_
      have h2 : (c.saddle.N : ℝ) + c.saddle.p + 1 ≤ x ^ (j + 21) :=
        add_le_power_succ hx hNp (one_le_pow₀ hx1)
      have h3 : cutoff (initialBound c) + 1 ≤ x ^ (j + 30) :=
        add_le_power_succ hx hcut (one_le_pow₀ hx1)
      have h4 : ((c.saddle.N : ℝ) + c.saddle.p + 1) * (cutoff (initialBound c) + 1) ≤
          x ^ (2 * j + 51) := by
        rw [show 2 * j + 51 = (j + 21) + (j + 30) by omega]
        exact mul_le_power hx0.le h2 h3 (add_nonneg hcut0 zero_le_one)
      have h5 := pow_le_pow_left₀ (mul_nonneg
        (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
        (add_nonneg hcut0 zero_le_one)) h4 A
      rw [← pow_mul] at h5
      rw [div_eq_mul_one_div]
      refine (mul_le_mul h5 hninv (one_div_nonneg.2 (Nat.cast_nonneg _))
        (pow_nonneg hx0.le _)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (pow_pos hx0 _) (pow_pos hx0 _), one_mul, ← pow_add]
      refine xmono ?_
      have h6 : (2 * j + 51) * A ≤ 200 * A * (j + 1) := by
        rw [Nat.mul_right_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [hC, Nat.add_mul 3000000]
      omega
    · have hpred (l : Fin c.saddle.p) :
          |c.saddle.predict (observe c.saddle n z).1 (observe c.saddle n z).2 l| ≤ R c := by
        have h2 := single_le_sum (f := fun l => |(observe c.saddle n z).2 l|)
          (fun _ _ => abs_nonneg _) (mem_univ l)
        have h3 : 0 ≤ ∑ a, |(observe c.saddle n z).1 a| := sum_nonneg fun _ _ => abs_nonneg _
        have h4 := (c.saddle.predict_close (observe c.saddle n z).1
          (observe c.saddle n z).2 l).2
        unfold aCoef at h4
        have h5 := hz.norm
        change _ ≤ 7 * (initialBound c + cutoff (initialBound c))
        have h6 := initialBound_one c
        unfold cutoff at h5 ⊢
        linarith
      have h2 : |c.saddle.Mv (c.saddle.predict (observe c.saddle n z).1
          (observe c.saddle n z).2) a| ≤ c.saddle.p * R c := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans (sum_le_sum fun l _ => ?_) (show (∑ _l : Fin c.saddle.p, R c) ≤ _ by simp)
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_M_le c a l)).trans (hpred l)
      have h3 : |c.saddle.mu * H ((observe c.saddle n z).1 a)| ≤ R c := by
        rw [abs_mul, abs_of_pos c.saddle.mu_pos]
        exact (mul_le_of_le_one_left (abs_nonneg _) c.saddle.mu_le_one).trans
          ((abs_H_le_abs _).trans ((live z hz).1 a))
      have h4 : (c.saddle.p : ℝ) + 1 ≤ x ^ (j + 21) :=
        add_le_power_succ hx hp (one_le_pow₀ hx1)
      have h5 : ((c.saddle.p : ℝ) + 1) * R c ≤ x ^ (2 * j + 52) := by
        rw [show 2 * j + 52 = (j + 21) + (j + 31) by omega]
        exact mul_le_power hx0.le h4 hRx hRv.le
      refine le_trans ?_ (h5.trans (xZ _ 52 (by omega)))
      unfold numer
      exact (abs_sub _ _).trans ((add_le_add h2 h3).trans_eq (by ring))
  have hratefits : ∀ z, LiveState c n z → ∀ i, SignedRatio.Fits (encode (rateq i z)) (C * U) := by
    intro z hz i
    have h1 := hrateZ z hz i
    refine fits_of_grid (D := n * n) (g := 2 * U) (h := 40 * U)
      (onGrid_rateQ hn0 _ _ _ _) (Nat.mul_pos hn0 hn0) ?_ ?_ ?_
    · rw [two_mul, pow_add]
      have h2 := hn.trans (Nat.pow_le_pow_right two_pos hwU)
      exact Nat.mul_le_mul h2 h2
    · rw [abs_of_nonneg h1.1, ← zpow]
      exact h1.2
    · rw [show 2 * U + 40 * U = 42 * U by ring]
      exact Nat.mul_le_mul_right _ (by omega)
  have hrhsfits : ∀ offset z, LiveState c n z → ∀ i (jj : Fin (size i)),
      SignedRatio.Fits (encode (rhsq i z offset jj)) (C * U) := by
    intro offset z hz i jj
    have hi : 0 < size i := Fin.pos jj
    have hr200 := (hrate200 z hz i hi).2
    obtain ⟨zr, hzr⟩ : OnGrid (n * n) (rateq i z) := onGrid_rateQ hn0 _ _ _ _
    have hrq : (0 : ℚ) < rateq i z := by
      have : (0 : ℝ) < rateq i z := by linarith
      exact_mod_cast this
    have hzr0 : 0 < zr := by
      rw [hzr] at hrq
      have := (div_pos_iff_of_pos_right
        (show (0 : ℚ) < ((n * n : ℕ) : ℚ) from Nat.cast_pos.2 (Nat.mul_pos hn0 hn0))).1 hrq
      exact_mod_cast this
    obtain ⟨Rn, rfl⟩ := Int.eq_ofNat_of_zero_le hzr0.le
    have hRn : 0 < Rn := by exact_mod_cast hzr0
    have h1 := hqH z hz ((order i).symm jj).val
    rw [← hm1 i jj] at h1
    have h2 : OnGrid (n * n * 2 ^ (31 * U + 1)) (nq i z offset jj.val (mem i jj).1) :=
      onGrid_numerQ hn0 _ _ _ _ _ h1.2
    set D := n * 2 ^ (31 * U + 1) * Rn with hD
    have hD0 : 0 < D := Nat.mul_pos (Nat.mul_pos hn0 (Nat.two_pow_pos _)) hRn
    have h3 : OnGrid (2 ^ (31 * U + 1) * Rn) (nq i z offset jj.val (mem i jj).1 / rateq i z) := by
      obtain ⟨y, hy⟩ := h2
      refine ⟨y, ?_⟩
      rw [hy, hzr]
      have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
      have : (Rn : ℚ) ≠ 0 := by exact_mod_cast hRn.ne'
      push_cast
      field_simp
    have hgrid' : OnGrid D (rhsq i z offset jj) :=
      (h1.2.mono (dvd_mul_right _ _) hD0).add
        (h3.mono (by rw [Nat.mul_assoc]; exact dvd_mul_left _ _) hD0)
    have hRnU : Rn ≤ 2 ^ (42 * U) := by
      have h4 : (Rn : ℝ) = rateq i z * ((n : ℝ) * n) := by
        have : (n : ℝ) ≠ 0 := hnr.ne'
        rw [hzr]
        push_cast
        field_simp
      have h5 : (n : ℝ) ≤ 2 ^ U := by exact_mod_cast hn.trans (Nat.pow_le_pow_right two_pos hwU)
      have h6 : (Rn : ℝ) ≤ 2 ^ (42 * U) := by
        rw [h4, show 42 * U = 40 * U + (U + U) by ring, pow_add, pow_add, ← zpow]
        have h7 : (0 : ℝ) ≤ 2 ^ U := pow_nonneg zero_le_two _
        exact mul_le_mul (hrateZ z hz i).2 (mul_le_mul h5 h5 hnr.le h7)
          (mul_nonneg hnr.le hnr.le) (pow_nonneg hZ0.le _)
      exact_mod_cast h6
    have hDU : D ≤ 2 ^ (75 * U) := by
      have h4 := hn.trans (Nat.pow_le_pow_right two_pos hwU)
      refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) hRnU).trans ?_
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have habs : |(rhsq i z offset jj : ℝ)| ≤ 2 ^ (54 * U) := by
      have hn' := hrhsb offset z hz i jj
      have h4 : |(nq i z offset jj.val (mem i jj).1 : ℝ)| ≤ Z ^ 53 := by
        have h5 : |(nq i z offset jj.val (mem i jj).1 : ℝ)| ≤ Z ^ 52 + 1 := by
          have h6 : 1 / x ^ E0 ≤ 1 := by
            rw [div_le_one (pow_pos hx0 _)]
            exact one_le_pow₀ hx1
          have := abs_sub_abs_le_abs_sub (nq i z offset jj.val (mem i jj).1 : ℝ)
            (numer c (observe c.saddle n z).1 (observe c.saddle n z).2 ((order i).symm jj).val)
          linarith [hn'.1, hn'.2]
        exact h5.trans (add_le_power_succ hZ2 le_rfl (one_le_pow₀ hZ1))
      have h7 : |(rhsq i z offset jj : ℝ)| ≤ R c + Z ^ 53 := by
        simp only [rhsq]
        rw [Rat.cast_add, Rat.cast_div]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · change |(qH f (gridVal n (Storage.read z.1.1 (mem i jj).1)) : ℝ)| ≤ _
          rw [h1.1]
          exact (abs_H_le_abs _).trans ((live z hz).1 _)
        · rw [abs_div, abs_of_nonneg (hrateZ z hz i).1]
          exact (div_le_self (abs_nonneg _) (by linarith)).trans h4
      rw [← zpow]
      exact h7.trans (add_le_power_succ hZ2 (hRZ.trans (zmono (by omega))) le_rfl)
    refine fits_of_grid hgrid' hD0 hDU habs ?_
    rw [show 75 * U + 54 * U = 129 * U by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨hrows.count, hRw, ?_⟩, ?_⟩
  rotate_left
  · intro V hV hsmall offset z hz i
    obtain ⟨hheads, hwords, hratios, hmembers⟩ := hsmall
    rw [hgather]
    have hUV : ∀ {m : ℕ}, m ≤ C * U → m ≤ V := fun h => h.trans hV
    have pow2V : ∀ {m : ℕ}, m ≤ C * U → 2 ^ m ≤ 2 ^ V := fun h =>
      Nat.pow_le_pow_right two_pos (hUV h)
    have hwV : 2 ^ w ≤ 2 ^ V := pow2V (hwU.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have word : ∀ t ∈ [b, ctx.2.1.1.2.1, W, B, f, K, P, M], t ≤ 2 ^ V := hwords
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (List.ofFn (row i z offset)).length ≤ _
      rw [List.length_ofFn]
      exact (hsizeU i).trans (pow2V (Nat.mul_le_mul_right _ (by omega)))
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨(hheads i).1, (hheads i).2.1, word b (by simp), word ctx.2.1.1.2.1 (by simp),
        word W (by simp), word B (by simp), word f (by simp), (hheads i).2.2,
        word K (by simp), word P (by simp), word M (by simp), hn.trans hwV⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨hratios ctx.2.1.2.2.2.1.1 (by simp), hratios ctx.2.1.2.2.2.1.2.1 (by simp),
        hratios ctx.2.1.2.2.2.1.2.2 (by simp), (hratefits z hz i).mono hV,
        hratios ctx.2.1.2.2.2.2.1 (by simp), hratios ctx.2.1.2.2.2.2.2.1 (by simp),
        hratios ctx.2.1.2.2.2.2.2.2 (by simp)⟩
    · intro m hm
      obtain ⟨jj, rfl⟩ := List.mem_ofFn.1 hm
      have hmm : mem i jj ∈ ctx.2.2.2.2 := by
        have h1 : mem i jj ∈ Segments.slice ctx.2.2.2 i.val := by
          rw [hslice]
          exact List.mem_ofFn.2 ⟨jj, rfl⟩
        exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      have h2 := hmembers _ hmm
      exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, (hrhsfits offset z hz i jj).mono hV⟩
  · intro offset z hz i hi
    change Gathered c k i (order i) (observe c.saddle n z).1 (observe c.saddle n z).2
        (gather ctx.2 (staticOf c n slot offset) z i.val) ∧
      Slack c k i (order i) (observe c.saddle n z).1 (observe c.saddle n z).2
        (gather ctx.2 (staticOf c n slot offset) z i.val) ∧
      ((src c i (order i)).loads = true → 0 < size i →
        ∃ (B₀ : Fin F.K) (hw₀ : F.width B₀ = size i),
          Calls (S := S) (F := F) c k κ W₀ i B₀ ((order i).trans (finCongr hw₀.symm))
            (observe c.saddle n z).1 (observe c.saddle n z).2
            (gather ctx.2 (staticOf c n slot offset) z i.val))
    rw [hgather]
    set X : Packet := (header i z, List.ofFn (row i z offset)) with hX
    have hsz : X.size = size i := List.length_ofFn
    have get : ∀ m : Fin X.size, X.2.get m = row i z offset (Fin.cast hsz m) := fun m => by
      exact List.get_ofFn _ _
    have hr200 := (hrate200 z hz i hi).2
    have hrq : (0 : ℚ) < rateq i z := by
      have : (0 : ℝ) < rateq i z := by linarith
      exact_mod_cast this
    have hXrate : X.rate = rateq i z := dec _
    have hXR : (X.R : ℝ) = R c := by
      exact hRw
    have hXρ : (X.rho : ℝ) = margin c k := by
      exact hρw
    have hXω : (X.omega : ℝ) = storedTolerance c k := by
      exact hωw
    have hZword : ∀ {m : ℕ}, 2 ^ (5000 * U) ≤ m → Z ^ 5000 ≤ (m : ℝ) := fun h => by
      rw [zpow]
      exact_mod_cast h
    have hXM : Z ^ 5000 ≤ (X.M : ℝ) := hZword hMle
    have hXP : Z ^ 5000 ≤ (X.P : ℝ) := hZword hPle
    -- the tolerance and the probe accuracy
    set ω := storedTolerance c k with hωd
    have hω0 : 0 < ω := storedTolerance_pos c k hw
    have hω1 : ω ≤ 1 := storedTolerance_le_one c k e hw
    have hωlow : 1 / x ^ (56 * j + 1492) ≤ ω := storedTolerance_lower c k e hw hk
    set r := (observe c.saddle n z).1 with hrd
    set v := (observe c.saddle n z).2 with hvd
    set η := probeAccuracyAt c k i (order i) ω r v with hηd
    have hηlow : 1 / x ^ (166 * j + 4669) ≤ η :=
      probeAccuracyAt_stored_lower c k e hw hk i (order i) r v
    have hη0 : 0 < η := lt_of_lt_of_le (one_div_pos.2 (pow_pos hx0 _)) hηlow
    obtain ⟨-, hA0', hC0', -, -⟩ := probeAccuracyAt_bounds c k i (order i) ω hω0 r v
    have hA0 : 0 ≤ absCoeff c k i (order i) r v := (mul_nonneg_iff_of_pos_right hη0).mp hA0'
    have hC0 : 0 ≤ relCoeff c k i (order i) := (mul_nonneg_iff_of_pos_right hη0).mp hC0'
    have hD1 : 1 ≤ 1 + absCoeff c k i (order i) r v + relCoeff c k i (order i) * (ω / 3) := by
      have := mul_nonneg hC0 (show 0 ≤ ω / 3 by linarith)
      linarith
    set T := BlockSolver.retained c.saddle i (R c) (ω / 3) (margin c k) (blockLip c k) with hT
    have hηmin : η ≤ min (ω / 6) (T * ω / (12 * R c)) := by
      have h1 : η = min (ω / 6) (T * ω / (12 * R c)) /
          (1 + absCoeff c k i (order i) r v + relCoeff c k i (order i) * (ω / 3)) := rfl
      have h2 : 0 ≤ min (ω / 6) (T * ω / (12 * R c)) := by
        have := h1 ▸ hη0
        exact ((div_pos_iff_of_pos_right (zero_lt_one.trans_le hD1)).1 this).le
      exact h1.le.trans (div_le_self h2 hD1)
    have hη6 : η ≤ ω / 6 := hηmin.trans (min_le_left _ _)
    have hηT : η ≤ T := by
      have h1 : η ≤ T * ω / (12 * R c) := hηmin.trans (min_le_right _ _)
      have h2 : 0 < T * ω := by
        have := lt_of_lt_of_le hη0 h1
        exact (div_pos_iff_of_pos_right (by linarith)).1 this
      have h3 : 0 < T := (pos_iff_pos_of_mul_pos h2).2 hω0
      refine h1.trans ?_
      rw [div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) h3.le
    have hbitsB : bitsAt c k i ω ≤ B := by
      have h1 : max (R c) T⁻¹ ≤ dyadicScale d.R ^ (166 * j + 4669) := by
        refine max_le (hRx.trans (xmono (by omega))) ?_
        rw [inv_eq_one_div]
        exact (one_div_le (lt_of_lt_of_le hη0 hηT) (pow_pos hx0 _)).2 (hηlow.trans hηT)
      have h2 := scaleBits_le_mul_of_le_power h1
      change scaleBits (max (R c) T⁻¹) + 1 ≤ B
      exact (Nat.add_le_add_right h2 1).trans hBbits
    have hgridbits : 2 ^ storedBits c k ≤ n := by
      set dc := BlockSolver.GridResponse.distanceCap (blockRadius c k) (blockLip c k)
        (tolerance c k) with hdc
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hw.1
      have hden : (2 : ℝ) ≤ 2 * (1 + R c) * k := by
        have : (1 : ℝ) * 1 ≤ (1 + R c) * k := mul_le_mul (by linarith) hk1 zero_le_one
          (by linarith)
        linarith
      have h1 : ω = dc / (2 * (1 + R c) * k) := rfl
      have h2 : dc = ω * (2 * (1 + R c) * k) := by
        rw [h1, div_mul_cancel₀]
        linarith
      have h3 : 2 / dc ≤ dyadicScale d.R ^ (56 * j + 1492) := by
        have h4 : 2 / dc ≤ 1 / ω := by
          rw [h2, div_le_div_iff₀ (mul_pos hω0 (by linarith)) hω0, one_mul]
          exact (mul_le_mul_of_nonneg_right hden hω0.le).trans_eq (mul_comm _ _)
        exact h4.trans ((one_div_le hω0 (pow_pos hx0 _)).2 hωlow)
      have h5 := scaleBits_le_mul_of_le_power h3
      refine le_trans (Nat.pow_le_pow_right two_pos (h5.trans ?_)) hgrid
      refine Nat.mul_le_mul_right _ ?_
      have : 3000000 * (j + 1) ≤ C * (j + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hXR, hXρ, hXω, hbitsB, ?_, hKle,
        hRfuel, hgridbits⟩
      · intro m
        unfold Packet.base
        rw [get]
        exact (hrows.member i (Fin.cast hsz m)).2.1
      · intro m
        unfold Packet.linear
        rw [get]
        exact (hrows.member i (Fin.cast hsz m)).2.2.1
      · intro m
        unfold Packet.price
        rw [get]
        exact (hrows.member i (Fin.cast hsz m)).2.2.2.1
      · intro m
        unfold Packet.mult
        rw [get]
        exact (hrows.member i (Fin.cast hsz m)).2.2.2.2
      · rw [hXrate]
        exact hrq
      · exact (hrows.scalar i).1
      · exact (hrows.scalar i).2.1
      · exact (hrows.scalar i).2.2
      · exact hrows.loads i
      · exact hGword i
    · refine ⟨Nat.one_le_two_pow.trans hPle, Nat.one_le_two_pow.trans hMle, 1 / x ^ E0, 1 / x ^ E0, (Z ^ 44)⁻¹,
        Z ^ 80, one_div_nonneg.2 (pow_nonneg hx0.le _), one_div_nonneg.2 (pow_nonneg hx0.le _),
        inv_pos.2 (pow_pos hZ0 _), ?_⟩
      have hrate1 : (1 : ℝ) ≤ rateq i z := by linarith
      have hhs : 0 < (src c i (order i)).h := c.hyp.h_pos
      have hαs : 0 < (src c i (order i)).alpha := c.hyp.α_pos
      have hτs : 0 < (src c i (order i)).tau := c.active.ipm.1.tau_pos
      have hρ0 : 0 < margin c k := by
        unfold margin blockRadius Local.radius
        have := blockProgress_nonneg c k
        have := c.hyp.h_pos
        have : 0 < d.L := zero_lt_one.trans_le d.curvature.1
        positivity
      have hbase : ∀ jj, 0 < (src c i (order i)).base jj :=
        Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i (order i)
      -- two-sided bounds on the local data
      have up : ∀ {a : ℝ} {q₀ : ℚ}, (q₀ : ℝ) = a → SignedRatio.Fits (encode q₀) w →
          |a| ≤ Z := fun h hf => h ▸ (abs_le_of_fits hf).trans wZ1
      have low : ∀ {a : ℝ} {q₀ : ℚ}, (q₀ : ℝ) = a → SignedRatio.Fits (encode q₀) w →
          0 < a → 1 / Z ≤ a := fun h hf ha => by
        subst h
        exact (one_div_le_one_div_of_le (pow_pos two_pos _) wZ1).trans (le_of_fits_pos hf ha)
      have hbU' := fun jj => up (hbq i jj).1 (hbq i jj).2
      have hbL := fun jj => low (hbq i jj).1 (hbq i jj).2 (hbase jj)
      have hτU : (src c i (order i)).tau ≤ Z := (le_abs_self _).trans (up hτq.1 hτq.2)
      have hτL : 1 / Z ≤ (src c i (order i)).tau := low hτq.1 hτq.2 hτs
      have hhU : (src c i (order i)).h ≤ Z := (le_abs_self _).trans (up hhq.1 hhq.2)
      have hhL : 1 / Z ≤ (src c i (order i)).h := low hhq.1 hhq.2 hhs
      have hαU : (src c i (order i)).alpha ≤ Z := (le_abs_self _).trans (up hαq.1 hαq.2)
      have hαL : 1 / Z ≤ (src c i (order i)).alpha := low hαq.1 hαq.2 hαs
      have hρL : 1 / Z ≤ margin c k := low hρq.1 hρq.2 hρ0
      have inv2 : ∀ {a b : ℝ}, 1 / Z ≤ a → 1 / Z ≤ b → 1 / (a * b) ≤ Z ^ 2 := by
        intro a b ha hb
        have hZi : 0 < 1 / Z := one_div_pos.2 hZ0
        have h1 := mul_le_mul ha hb hZi.le (hZi.le.trans ha)
        refine (one_div_le_one_div_of_le (mul_pos hZi hZi) h1).trans_eq ?_
        rw [one_div_mul_one_div, one_div_one_div, sq]
      have hcl : ∀ jj, 0 ≤ costCoeff c i (order i) (rateq i z) jj ∧
          (Z ^ 44)⁻¹ ≤ costCoeff c i (order i) (rateq i z) jj ∧
          costCoeff c i (order i) (rateq i z) jj ≤ Z ^ 4 := by
        intro jj
        have hden : 0 < (src c i (order i)).alpha * (src c i (order i)).h * (rateq i z : ℝ) :=
          mul_pos (mul_pos hαs hhs) (by linarith)
        have hnum : 0 < (src c i (order i)).base jj * (src c i (order i)).tau :=
          mul_pos (hbase jj) hτs
        have h1 : 0 ≤ costCoeff c i (order i) (rateq i z) jj := (div_pos hnum hden).le
        refine ⟨h1, ?_, ?_⟩
        · have hZi : 0 ≤ 1 / Z := one_div_nonneg.2 hZ0.le
          have h2 : 1 / Z * (1 / Z) ≤
              (src c i (order i)).base jj * (src c i (order i)).tau :=
            mul_le_mul (hbL jj) hτL hZi (hbase jj).le
          have h3 : (src c i (order i)).alpha * (src c i (order i)).h * (rateq i z : ℝ) ≤
              Z * Z * Z ^ 40 :=
            mul_le_mul (mul_le_mul hαU hhU hhs.le hZ0.le) (hrateZ z hz i).2
              (by linarith) (mul_nonneg hZ0.le hZ0.le)
          have h4 := div_le_div₀ hnum.le h2 hden h3
          refine le_trans (le_of_eq ?_) h4
          rw [show (44 : ℕ) = 2 + (2 + 40) by norm_num, pow_add, pow_add]
          field_simp
        · have h2 : (src c i (order i)).base jj * (src c i (order i)).tau ≤ Z * Z :=
            mul_le_mul ((le_abs_self _).trans (hbU' jj)) hτU hτs.le hZ0.le
          have h3 : 1 / Z * (1 / Z) * 1 ≤
              (src c i (order i)).alpha * (src c i (order i)).h * (rateq i z : ℝ) := by
            have hZi : 0 ≤ 1 / Z := one_div_nonneg.2 hZ0.le
            exact mul_le_mul (mul_le_mul hαL hhL hZi hαs.le) hrate1 zero_le_one
              (mul_nonneg hαs.le hhs.le)
          have h4 := div_le_div₀ (mul_nonneg hZ0.le hZ0.le) h2
            (mul_pos (mul_pos (one_div_pos.2 hZ0) (one_div_pos.2 hZ0)) one_pos) h3
          refine h4.trans_eq ?_
          field_simp
      have hrhsAt : ∀ jj : Fin (size i),
          |rhsAt c i (order i) r v (rateq i z) jj| ≤ Z ^ 53 := by
        intro jj
        unfold rhsAt
        have h1 : |H (r ((order i).symm jj).val)| ≤ Z ^ 31 :=
          (abs_H_le_abs _).trans (((live z hz).1 _).trans hRZ)
        have h2 : |numer c r v ((order i).symm jj).val / (rateq i z : ℝ)| ≤ Z ^ 52 := by
          rw [abs_div, abs_of_nonneg (hrateZ z hz i).1]
          exact (div_le_self (abs_nonneg _) hrate1).trans (hrhsb offset z hz i jj).2
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans
          (add_le_power_succ hZ2 (zmono (by omega)) le_rfl))
      have hrates : ∀ _ : Fiber c.saddle i,
          |c.saddle.blockRate r v i - (rateq i z : ℝ)| ≤ 1 / x ^ E0 * (rateq i z : ℝ) := by
        intro _
        set F₀ := univ.filter fun a => c.saddle.blk a = i with hF₀
        have hcard : F₀.card = size i := by
          have h1 := Fintype.card_congr (order i)
          rw [Fintype.card_fin, Fintype.card_subtype] at h1
          exact h1
        set er := (1 : ℝ) / 2 ^ (C * (j + 1) * σ) with her
        have her' : er = 1 / x ^ (C * (j + 1)) := herr
        have her0 : 0 ≤ er := one_div_nonneg.2 (pow_nonneg zero_le_two _)
        have ha : ∀ l, 0 ≤ c.saddle.aCoef v l := fun l =>
          add_nonneg zero_le_one (abs_nonneg _)
        have hp0 : ∑ a ∈ F₀, (primal a : ℝ) / n ≤ ∑ a ∈ F₀, |c.saddle.F 0 a| :=
          sum_le_sum fun a _ => (hprimal a).1
        have hp1 : ∑ a ∈ F₀, |c.saddle.F 0 a| ≤
            (∑ a ∈ F₀, (primal a : ℝ) / n) + (size i : ℝ) * er := by
          rw [← hcard, show (F₀.card : ℝ) * er = ∑ _a ∈ F₀, er by
            rw [sum_const, nsmul_eq_mul], ← sum_add_distrib]
          exact sum_le_sum fun a _ => by linarith [(hprimal a).2]
        have hm0 : ∑ l, (Words.Sampler.blockGridMass c.saddle n i l : ℝ) / n *
              c.saddle.aCoef v l ≤ ∑ l, c.saddle.mBlock i l * c.saddle.aCoef v l :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (mass_le_mBlock c hn0 i l).1 (ha l)
        have hsum : ∑ l, c.saddle.aCoef v l = c.saddle.p + ∑ l, |v l| := by
          unfold SaddleSystem.aCoef
          rw [sum_add_distrib]
          simp
        have hm1 : ∑ l, c.saddle.mBlock i l * c.saddle.aCoef v l ≤
            (∑ l, (Words.Sampler.blockGridMass c.saddle n i l : ℝ) / n * c.saddle.aCoef v l) +
              (size i : ℝ) / n * (c.saddle.p + ∑ l, |v l|) := by
          rw [← hsum, mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun l _ => ?_
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (ha l)
          rw [← hcard]
          exact (mass_le_mBlock c hn0 i l).2
        have hrate_eq : (rateq i z : ℝ) =
            200 * (((size i : ℝ) + ∑ a ∈ F₀, |r a|) + (∑ a ∈ F₀, (primal a : ℝ) / n) +
              ∑ l, (Words.Sampler.blockGridMass c.saddle n i l : ℝ) / n *
                c.saddle.aCoef v l) := hrate z hz i hi
        have hblock : c.saddle.blockRate r v i =
            200 * (((size i : ℝ) + ∑ a ∈ F₀, |r a|) + (∑ a ∈ F₀, |c.saddle.F 0 a|) +
              ∑ l, c.saddle.mBlock i l * c.saddle.aCoef v l) := by
          rw [← hcard]
          rfl
        set tail := (c.saddle.p : ℝ) + ∑ l, |v l| with htail
        have htail0 : 0 ≤ tail :=
          add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
        have htailx : tail ≤ x ^ (j + 30) :=
          add_le_power_succ hx (hp.trans (xmono (by omega))) ((live z hz).2.2.trans hcut)
        have hdiff : |c.saddle.blockRate r v i - (rateq i z : ℝ)| ≤
            200 * (size i : ℝ) * (er + tail / n) := by
          rw [abs_of_nonneg (by rw [hblock, hrate_eq]; linarith)]
          rw [hblock, hrate_eq]
          have h1 : (size i : ℝ) / n * tail = (size i : ℝ) * (tail / n) := by ring
          rw [h1] at hm1
          linarith
        have h2 : 200 * (size i : ℝ) ≤ (rateq i z : ℝ) := (hrate200 z hz i hi).1
        have h3 : er + tail / n ≤ 1 / x ^ E0 := by
          have h4 : tail / n ≤ x ^ (j + 30) * (1 / x ^ (C * (j + 1))) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul htailx hninv (one_div_nonneg.2 (Nat.cast_nonneg _))
              (pow_nonneg hx0.le _)
          have h5 : (1 + x ^ (j + 30)) ≤ x ^ (j + 31) :=
            add_le_power_succ hx (one_le_pow₀ hx1) le_rfl
          have h6 : er + tail / n ≤ x ^ (j + 31) * (1 / x ^ (C * (j + 1))) := by
            refine le_trans ?_ (mul_le_mul_of_nonneg_right h5
              (one_div_nonneg.2 (pow_nonneg hx0.le _)))
            rw [her', show ∀ X Y : ℝ, (1 + X) * Y = Y + X * Y from fun X Y => by ring]
            exact add_le_add le_rfl h4
          refine h6.trans ?_
          rw [mul_one_div, div_le_div_iff₀ (pow_pos hx0 _) (pow_pos hx0 _), one_mul, ← pow_add]
          refine xmono ?_
          have : 3000000 * (j + 1) ≤ C * (j + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        refine hdiff.trans ?_
        rw [mul_comm (1 / x ^ E0)]
        exact mul_le_mul h2 h3 (add_nonneg her0 (div_nonneg htail0 (Nat.cast_nonneg _)))
          (hrateZ z hz i).1
      have hO : ∀ y : BlockSolver.Space c.saddle i, ‖y‖ ≤ R c →
          Inexact.Inside (margin c k) y →
          ∑ a, |probeResidual c i (order i) (rateq i z)
            (rhsAt c i (order i) r v (rateq i z)) (fun _ _ => 0) y a| ≤ Z ^ 80 := by
        intro y hy hin
        have prod : ∀ {a b : ℝ}, |a| ≤ Z → |b| ≤ Z → |a * b| ≤ Z ^ 2 := fun ha hb => by
          rw [abs_mul, sq]
          exact mul_le_mul ha hb (abs_nonneg _) hZ0.le
        have h1 := residual_sum_le c k i (order i) (rateq i z)
          (rhsAt c i (order i) r v (rateq i z)) (M1 := Z ^ 2) (M2 := Z ^ 2) (M3 := Z ^ 2)
          (H1 := Z ^ 53) hrate1 hρ0
          (fun jj => prod (hbU' jj) (up (hlq i jj).1 (hlq i jj).2))
          (fun jj => prod (hbU' jj) (up (hpq i jj).1 (hpq i jj).2))
          (fun jj => (up (hmq i jj).1 (hmq i jj).2).trans (le_self_pow₀ hZ1 two_ne_zero))
          (inv2 hhL hρL) (inv2 hαL hhL) hrhsAt (pow_nonneg hZ0.le _) (pow_nonneg hZ0.le _)
          y hy hin
        refine h1.trans ?_
        have hax : (Fintype.card (BlockSolver.Axis c.saddle i) : ℝ) ≤ Z ^ 21 := by
          have h2 : Fintype.card (BlockSolver.Axis c.saddle i) = 2 + size i := by
            unfold BlockSolver.Axis
            rw [Fintype.card_sum, Fintype.card_bool]
            have := Fintype.card_congr (order i)
            rw [Fintype.card_fin] at this
            exact congrArg (2 + ·) this
          rw [h2, Nat.cast_add, Nat.cast_two]
          exact add_le_power_succ hZ2 (hZ2.trans (le_self_pow₀ hZ1 (by norm_num))) (hsizeZ i)
        have hbnd : R c + Z ^ 53 + (Z ^ 2 + Z ^ 2 + Z ^ 2 * Z ^ 2) * Z ^ 2 ≤ Z ^ 55 := by
          have h3 : Z ^ 2 + Z ^ 2 + Z ^ 2 * Z ^ 2 ≤ Z ^ 6 := by
            rw [← pow_add]
            have a1 : Z ^ 2 + Z ^ 2 ≤ Z ^ 3 := add_le_power_succ hZ2 le_rfl le_rfl
            exact (add_le_power_succ hZ2 (a1.trans (zmono (by norm_num)))
              (zmono (show 2 + 2 ≤ 4 by norm_num))).trans (zmono (by norm_num))
          have h4 : (Z ^ 2 + Z ^ 2 + Z ^ 2 * Z ^ 2) * Z ^ 2 ≤ Z ^ 8 := by
            refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg hZ0.le _)).trans_eq ?_
            rw [← pow_add]
          have h5 : R c + Z ^ 53 ≤ Z ^ 54 :=
            add_le_power_succ hZ2 (hRZ.trans (zmono (by omega))) le_rfl
          exact add_le_power_succ hZ2 h5 (h4.trans (zmono (by norm_num)))
        have hbnd0 : 0 ≤ R c + Z ^ 53 + (Z ^ 2 + Z ^ 2 + Z ^ 2 * Z ^ 2) * Z ^ 2 := by
          have a1 : 0 ≤ Z ^ 2 := pow_nonneg hZ0.le _
          have a2 : 0 ≤ Z ^ 53 := pow_nonneg hZ0.le _
          exact add_nonneg (add_nonneg hRv.le a2)
            (mul_nonneg (add_nonneg (add_nonneg a1 a1) (mul_nonneg a1 a1)) a1)
        refine (mul_le_mul hax hbnd hbnd0 (pow_nonneg hZ0.le _)).trans ?_
        rw [← pow_add]
        exact zmono (by norm_num)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m hm
        have h1 : (X.rhs m : ℝ) = H (r ((order i).symm (Fin.cast hm m)).val) +
            (nq i z offset m.val (mem i (Fin.cast hm m)).1 : ℝ) / (rateq i z : ℝ) := by
          unfold Packet.rhs
          rw [get]
          change (decode (encode (rhsq i z offset (Fin.cast hm m))) : ℝ) = _
          rw [dec]
          simp only [rhsq]
          rw [Rat.cast_add, Rat.cast_div, hm1, (hqH z hz _).1]
          rfl
        have h2 := (hrhsb offset z hz i (Fin.cast hm m)).1
        rw [h1, hXrate]
        unfold rhsAt
        rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_nonneg (hrateZ z hz i).1]
        exact (div_le_self (abs_nonneg _) hrate1).trans h2
      · rw [hXrate]
        exact hrates
      · rw [hXrate]
        exact fun jj => (hcl jj).2.1
      · rw [hXrate]
        exact hO
      · have h1 : (Z ^ 44)⁻¹ * Z ^ 5000 = Z ^ 4956 := by
          rw [show (5000 : ℕ) = 44 + 4956 by norm_num, pow_add,
            inv_mul_cancel_left₀ (pow_ne_zero _ hZ0.ne')]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hXM
          (inv_nonneg.2 (pow_nonneg hZ0.le _)))
        rw [h1, show (4956 : ℕ) = 4875 + 81 by norm_num, pow_add]
        refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg hZ0.le _) (one_le_pow₀ hZ1))
        rw [pow_succ' Z 80]
        exact mul_le_mul_of_nonneg_right hZ2 (pow_nonneg hZ0.le _)
      · have h1 : (Z ^ 44)⁻¹ * Z ^ 5000 = Z ^ 4956 := by
          rw [show (5000 : ℕ) = 44 + 4956 by norm_num, pow_add,
            inv_mul_cancel_left₀ (pow_ne_zero _ hZ0.ne')]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hXM
          (inv_nonneg.2 (pow_nonneg hZ0.le _)))
        rw [h1]
        have h2 : Z ^ 2 ≤ Z ^ 4956 := zmono (by norm_num)
        have h3 : (4 : ℝ) ≤ Z ^ 2 := by nlinarith only [hZ2]
        linarith
      · dsimp only
        rw [hXrate]
        set s₀ := ∑ jj, costCoeff c i (order i) (rateq i z) jj with hs₀
        have hs0 : 0 ≤ s₀ := sum_nonneg fun jj _ => (hcl jj).1
        have hsZ : s₀ ≤ Z ^ 24 := by
          have h1 : s₀ ≤ (size i : ℝ) * Z ^ 4 := by
            refine (sum_le_sum fun jj _ => (hcl jj).2.2).trans_eq ?_
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          refine h1.trans ((mul_le_mul_of_nonneg_right (hsizeZ i)
            (pow_nonneg hZ0.le _)).trans_eq ?_)
          rw [← pow_add]
        set n' := (size i : ℝ) + 2 with hn'
        have hsnZ : s₀ + n' ≤ Z ^ 25 := by
          have h1 : n' ≤ Z ^ 21 := by
            rw [hn', add_comm]
            exact add_le_power_succ hZ2 (hZ2.trans (le_self_pow₀ hZ1 (by norm_num)))
              (hsizeZ i)
          exact add_le_power_succ hZ2 hsZ (h1.trans (zmono (by norm_num)))
        set δ := 1 / x ^ E0 with hδ
        have hn'0 : 0 ≤ n' := add_nonneg (Nat.cast_nonneg _) zero_le_two
        have hδ0 : 0 ≤ δ := one_div_nonneg.2 (pow_nonneg hx0.le _)
        have hsum0 : 0 ≤ 2 * R c + ω / 2 := by linarith
        refine budget_mono (P₀ := Z ^ 5000) (M₀ := Z ^ 5000) (pow_pos hZ0 _) (pow_pos hZ0 _)
          hXP hXM (add_nonneg hs0 hn'0) (pow_nonneg hZ0.le _)
          (inv_pos.2 (pow_pos hZ0 _))
          (add_nonneg (mul_nonneg (mul_nonneg hn'0 hδ0) hsum0) (mul_nonneg hn'0 hδ0))
          (add_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg hn'0 hδ0) hsum0)
            (mul_nonneg hn'0 hδ0))) ?_
        refine final_budget (η := η) hZ2 (add_nonneg hs0 hn'0) hsnZ
          (add_nonneg (mul_nonneg (mul_nonneg hn'0 hδ0) hsum0) (mul_nonneg hn'0 hδ0))
          ?_ hω0.le hω1 (by linarith) ?_
        · have h1 : n' ≤ x ^ (j + 21) := by
            have h2 : (2 : ℝ) ≤ x ^ (j + 20) := hx.trans (le_self_pow₀ hx1 (by omega))
            exact add_le_power_succ hx (hsizex i) h2
          have h2 : 2 * R c + ω / 2 ≤ x ^ (j + 33) := by
            have h3 : (3 : ℝ) ≤ x ^ 2 := constant_le_power hx (by norm_num)
            have h4 : 1 ≤ x ^ (j + 31) := one_le_pow₀ hx1
            rw [show j + 33 = 2 + (j + 31) by omega, pow_add]
            refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (pow_nonneg hx0.le _))
            linarith
          have h3 : n' * (2 * R c + ω / 2) ≤ x ^ (2 * j + 54) := by
            rw [show 2 * j + 54 = (j + 21) + (j + 33) by omega]
            exact mul_le_power hx0.le h1 h2 hsum0
          have h4 : n' * (2 * R c + ω / 2) + n' ≤ x ^ (2 * j + 55) :=
            add_le_power_succ hx h3 (h1.trans (xmono (by omega)))
          have h5 : n' * δ * (2 * R c + ω / 2) + n' * δ ≤ x ^ (2 * j + 55) * δ := by
            refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h4 hδ0)
          have h6 : x ^ (2 * j + 55) * δ ≤ 1 / x ^ (166 * j + 4669) / 2 := by
            rw [hδ, mul_one_div, div_div, div_le_div_iff₀ (pow_pos hx0 _)
              (mul_pos (pow_pos hx0 _) two_pos), one_mul, ← mul_assoc, ← pow_add]
            refine le_trans (mul_le_mul_of_nonneg_left hx (pow_nonneg hx0.le _)) ?_
            rw [← pow_succ]
            exact xmono (by omega)
          exact h5.trans (h6.trans (div_le_div_of_nonneg_right hηlow two_pos.le))
        · exact (one_div_le_one_div_of_le (pow_pos hx0 _)
            (xZ (166 * j + 4669) 4669 (by omega))).trans hηlow
    · intro hl hpos
      obtain ⟨B₀, hw₀, hid, hcost⟩ := hrows.cost i hl hpos
      refine ⟨B₀, hw₀, hid, hcost,
        curvature_cast c i (order i) hw₀.symm (hcurv i hl hpos), hb1, hscale, hW0,
        hbits_of_bits c k e hw hk i _ r v hκ hbκ, ?_⟩
      intro m t ht zq hzq
      refine fits_point (U := U) (G := G i) (g := 2 * B + 72 * U) (t := t) (b := _)
        (h := c.params.h) hU1 (hbq i ((finCongr hw₀.symm).symm m)).1 hhq.1
        ((hbq i ((finCongr hw₀.symm).symm m)).2.mono hwU) (hhq.2.mono hwU) c.hyp.h_pos
        (by change 0 < (head i).2.2.1
            rw [hGword i]
            exact Nat.two_pow_pos _)
        (by change (head i).2.2.1 ≤ _
            rw [hGword i]
            exact Nat.pow_le_pow_right two_pos (hGB i)) ?_ hzq ?_
      · have h31 : (2 : ℝ) ^ (31 * U) = Z ^ 31 := (zpow 31).symm
        rw [h31]
        exact le_trans ht hRZ
      · change 2 * B + 72 * U + 36 * U ≤ W
        omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- one context construction
/-- **Packet sizes.** A context exists whose packets meet every contract at
every live state and have `O(w + j log R + a)`-bit words. `C` is fixed before
the instance. The grid `n` and the `|F 0|` words must be fine enough. -/
theorem packet_sizes : ∃ C : ℕ, ∀ (I : BlockInstance) (d : Problem I) (q : ℝ) (overlap k : ℕ)
    (c : Call d q overlap) (S : Type) [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (F : Family) (s : S) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
    Implements E F s κ W₀ T Hx → BlockWidth I k → k ≤ I.m →
    ∀ (j a w n : ℕ), BlockFlow.Ipm.Nonlinear.Size.ParameterEnvelope c j → κ ≤ 2 ^ a →
    ∀ (size : Fin c.saddle.q → ℕ) (order : ∀ i, Fiber c.saddle i ≃ Fin (size i)),
      DataWidths c k size order w →
      (∀ i, (src c i (order i)).loads = true → 0 < size i →
        ∃ (B : Fin F.K) (hw : F.width B = size i),
          localC c i ((order i).trans (finCongr hw.symm)) = F.cost B ∧
          ∃ L₀, CurvatureBound L₀ (localC c i ((order i).trans (finCongr hw.symm)))) →
      F.K ≤ 2 ^ w → W₀ ≤ 2 ^ w → n ≤ 2 ^ w →
      2 ^ (C * (j + 1) * scaleBits d.R) ≤ n →
      ∀ primal : Fin c.saddle.N → ℕ,
        (∀ b, (primal b : ℝ) / n ≤ |c.saddle.F 0 b| ∧
          |c.saddle.F 0 b| - (primal b : ℝ) / n ≤ 1 / 2 ^ (C * (j + 1) * scaleBits d.R)) →
        ∃ ctx : Ctx S, ctx.1 = s ∧
          (∀ i : Fin c.saddle.q, 0 < size i → (ctx.2.2.1.getD i.val default).2.2.2 =
            ∑ b with c.saddle.blk b = i, primal b) ∧
          CtxGood c k F κ W₀ size order n ctx ∧
          CtxRows c F size order ctx ∧
          ∀ (offset : Fin c.saddle.N → Parts) (z : Mutable), LiveState c n z →
            ∀ i : Fin c.saddle.q,
            (gather ctx.2 (staticOf c n (slotsBy c.saddle size order) offset) z i.val).Bounded
              (C * (j + 1) * (w + scaleBits d.R + a + 1)) := by
  obtain ⟨C₀, hcore⟩ := ctxGood_of_words
  refine ⟨3000000 + C₀, ?_⟩
  intro I d q overlap k c S _ _ E F s κ W₀ T Hx _ hw hk j a w n e hκ size order hdata hcalls
    hFK hW₀ hn hgrid primal hprimal
  classical
  set C := 3000000 + C₀ with hC
  set σ := scaleBits d.R with hσ
  set U := (j + 1) * (w + σ + a + 1) with hU
  have hCU : C * (j + 1) * (w + σ + a + 1) = C * U := by rw [hU]; ring
  have hσ1 : 1 ≤ σ := scaleBits_pos d.data.two_le
  have hsum1 : w + σ + a + 1 ≤ U := by rw [hU]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
  have hwU : w ≤ U := by omega
  have haU : a ≤ U := by omega
  have hU1 : 1 ≤ U := by omega
  have hJU : (j + 1) * σ ≤ U := by rw [hU]; exact Nat.mul_le_mul_left _ (by omega)
  have hjU : j + 1 ≤ U := (Nat.le_mul_of_pos_right _ hσ1).trans hJU
  set x := dyadicScale d.R with hxd
  have hxσ : x = 2 ^ σ := rfl
  have hx : (2 : ℝ) ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have xmono : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  set Z : ℝ := 2 ^ U with hZ
  have hZ2 : (2 : ℝ) ≤ Z := by
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hU1
    simpa using this
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have zmono : ∀ {a b : ℕ}, a ≤ b → Z ^ a ≤ Z ^ b := fun h => pow_le_pow_right₀ hZ1 h
  have zpow : ∀ t : ℕ, Z ^ t = (2 : ℝ) ^ (t * U) := fun t => by
    rw [hZ, ← pow_mul, Nat.mul_comm]
  have xZ : ∀ m t : ℕ, m ≤ t * (j + 1) → x ^ m ≤ Z ^ t := by
    intro m t h
    rw [zpow, hxσ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ?_
    calc σ * m ≤ σ * (t * (j + 1)) := Nat.mul_le_mul_left _ h
      _ = t * ((j + 1) * σ) := by ring
      _ ≤ t * U := Nat.mul_le_mul_left _ hJU
  have wZ : ∀ t : ℕ, (2 : ℝ) ^ (t * w) ≤ Z ^ t := fun t => by
    rw [zpow]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hwU)
  have wZ1 : (2 : ℝ) ^ w ≤ Z := by simpa using wZ 1
  have natU : ∀ {m t : ℕ}, m ≤ t * U → m ≤ 2 ^ (C * U) → m ≤ 2 ^ (C * U) := fun _ h => h
  have small : ∀ {m t : ℕ}, m ≤ t * U → t ≤ C → m ≤ 2 ^ (C * U) := fun h ht =>
    (h.trans (Nat.mul_le_mul_right _ ht)).trans (Nat.lt_two_pow_self).le
  have pow2 : ∀ {m : ℕ}, m ≤ C * U → 2 ^ m ≤ 2 ^ (C * U) := fun h =>
    Nat.pow_le_pow_right (by decide) h
  have hwC : w ≤ C * U := hwU.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hnC : n ≤ 2 ^ (C * U) := hn.trans (pow2 hwC)
  -- sizes of the call
  obtain ⟨rs, vs, -, hu⟩ := call_initial c
  have hNp : (c.saddle.N : ℝ) + c.saddle.p ≤ x ^ (j + 20) := hu.dim.trans e.U_upper
  have hN : (c.saddle.N : ℝ) ≤ x ^ (j + 20) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hNp
  have hp : (c.saddle.p : ℝ) ≤ x ^ (j + 20) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hNp
  have hU0 : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hcut : cutoff (initialBound c) ≤ x ^ (j + 29) := by
    unfold cutoff
    rw [show j + 29 = 9 + (j + 20) by omega]
    exact mul_le_power hx0.le (constant_le_power hx (by norm_num)) e.U_upper hU0
  have hcut0 : 0 ≤ cutoff (initialBound c) := by unfold cutoff; positivity
  have hRv : 0 < R c := radius_pos c
  have hRx : R c ≤ x ^ (j + 31) := Size.response_power c e
  have hRZ : R c ≤ Z ^ 31 := hRx.trans (xZ _ _ (by omega))
  have hcutR : cutoff (initialBound c) ≤ R c := by
    change _ ≤ 7 * (initialBound c + cutoff (initialBound c))
    linarith
  have hR1 : 1 ≤ R c := by
    change 1 ≤ 7 * (initialBound c + cutoff (initialBound c))
    linarith [initialBound_one c]
  have hsizeN : ∀ i, size i ≤ c.saddle.N := fun i => by
    have h1 := Fintype.card_congr (order i)
    rw [Fintype.card_fin] at h1
    exact h1 ▸ (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hsizex : ∀ i, (size i : ℝ) ≤ x ^ (j + 20) := fun i =>
    (Nat.cast_le.2 (hsizeN i)).trans hN
  have hsizeZ : ∀ i, (size i : ℝ) ≤ Z ^ 20 := fun i => (hsizex i).trans (xZ _ _ (by omega))
  have hsizeU : ∀ i, size i ≤ 2 ^ (20 * U) := fun i => by
    have h1 := hsizeZ i
    rw [zpow] at h1
    exact_mod_cast h1
  -- the rational data
  obtain ⟨hdm, hdr⟩ := id hdata
  have hRq := ratOf_spec (hdr (R c) (by simp))
  have hρq := ratOf_spec (hdr (margin c k) (by simp))
  have hωq := ratOf_spec (hdr (storedTolerance c k) (by simp))
  have hNpos : 0 < c.saddle.N := by
    have h1 : 1 ≤ I.m := hw.1.trans hk
    change 0 < Fintype.card I.Coord
    exact Fintype.card_pos_iff.2 ⟨.inl ⟨0, h1⟩⟩
  obtain ⟨i0, j0⟩ : ∃ i0, Nonempty (Fin (size i0)) :=
    ⟨c.saddle.blk ⟨0, hNpos⟩, ⟨order _ ⟨⟨0, hNpos⟩, rfl⟩⟩⟩
  obtain ⟨j0⟩ := j0
  have hhq : (ratOf c.params.h : ℝ) = c.params.h ∧
      SignedRatio.Fits (encode (ratOf c.params.h)) w :=
    ratOf_spec (hdm i0 j0 (src c i0 (order i0)).h (by simp))
  have hαq : (ratOf c.params.alpha : ℝ) = c.params.alpha ∧
      SignedRatio.Fits (encode (ratOf c.params.alpha)) w :=
    ratOf_spec (hdm i0 j0 (src c i0 (order i0)).alpha (by simp))
  have hτq : (ratOf (src c i0 (order i0)).tau : ℝ) = (src c i0 (order i0)).tau ∧
      SignedRatio.Fits (encode (ratOf (src c i0 (order i0)).tau)) w :=
    ratOf_spec (hdm i0 j0 _ (by simp))
  set τ := (src c i0 (order i0)).tau with hτ
  have hbq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).base jj) (by simp))
  have hlq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).linear jj) (by simp))
  have hpq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).price jj) (by simp))
  have hmq := fun i jj => ratOf_spec (hdm i jj ((src c i (order i)).mult jj) (by simp))
  -- the words
  set f := Nat.clog 2 (40 * U) with hf
  have hfle : 40 * U ≤ 2 ^ f := Nat.le_pow_clog one_lt_two _
  have hfU : f ≤ 40 * U := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hfuel : ∀ y : ℝ, |y| ≤ R c → |y| + 1 ≤ (2 : ℝ) ^ (31 * U + 1) ∧
      |y| + 1 ≤ (2 : ℝ) ^ exponentCap f := by
    intro y hy
    have h1 : |y| + 1 ≤ (2 : ℝ) ^ (31 * U + 1) := by
      rw [pow_succ, ← zpow]
      have := hy.trans hRZ
      have h2 : (1 : ℝ) ≤ Z ^ 31 := one_le_pow₀ hZ1
      linarith
    refine ⟨h1, h1.trans (pow_le_pow_right₀ one_le_two ?_)⟩
    unfold exponentCap
    omega
  have hRfuel : R c + 1 ≤ (2 : ℝ) ^ exponentCap f := by
    have := (hfuel (R c) (by rw [abs_of_pos hRv])).2
    rwa [abs_of_pos hRv] at this
  set B := 5000 * U with hB
  set K := frameBound B with hK
  set P := 2 ^ (5000 * U) with hP
  set b := max 1 (a + (166 * j + 4669) * σ) with hb
  have hbU : b ≤ 5000 * U := by
    have h1 : (166 * j + 4669) * σ ≤ 4669 * U := by
      refine le_trans ?_ (Nat.mul_le_mul_left 4669 hJU)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set W := W₀ + 20000 * U with hWd
  set G : Fin c.saddle.q → ℕ := fun i => grid (size i + 2) B with hG
  have hGB : ∀ i, gridBits (size i + 2) B ≤ 11000 * U := by
    intro i
    have h1 : Nat.clog 2 (size i + 2 + 1) ≤ 20 * U + 2 := by
      refine Nat.clog_le_of_le_pow ?_
      have h2 := hsizeU i
      have h3 : 1 ≤ 2 ^ (20 * U) := Nat.one_le_two_pow
      rw [pow_add]
      omega
    unfold gridBits
    omega
  set blockId : Fin c.saddle.q → ℕ := fun i =>
    if h : (src c i (order i)).loads = true ∧ 0 < size i then
      (hcalls i h.1 h.2).choose.val else 0 with hblockId
  set f0 : Fin c.saddle.q → ℕ := fun i => ∑ b with c.saddle.blk b = i, primal b with hf0
  set mem : ∀ i, Fin (size i) → CtxMember := fun i jj =>
    (((order i).symm jj).val.val, encode (ratOf ((src c i (order i)).base jj)),
      encode (ratOf ((src c i (order i)).linear jj)),
      encode (ratOf ((src c i (order i)).price jj)),
      encode (ratOf ((src c i (order i)).mult jj))) with hmem
  set head : Fin c.saddle.q → BlockHead := fun i =>
    (blockId i, if (src c i (order i)).loads then 1 else 0, G i, f0 i) with hhead
  set sc : CtxScalars := ((b, Precision.scale b, W), (B, f, K), (P, P),
    (encode (ratOf c.params.h), encode (ratOf c.params.alpha), encode (ratOf τ)),
    (encode (ratOf (R c)), encode (ratOf (storedTolerance c k)),
      encode (ratOf (margin c k)))) with hsc
  set ctx : Ctx S := (s, sc, List.ofFn head,
    Segments.encode (List.ofFn fun i => List.ofFn (mem i))) with hctx
  have dec : ∀ a : ℚ, decode (encode a) = a := Engine.RationalWords.domain.left
  have hheadD : ∀ i : Fin c.saddle.q, ctx.2.2.1.getD i.val default = head i := fun i =>
    getD_ofFn head i default
  have hslice : ∀ i : Fin c.saddle.q, Segments.slice ctx.2.2.2 i.val = List.ofFn (mem i) :=
    fun i => slice_ofFn (fun i => List.ofFn (mem i)) i
  set slot := slotsBy c.saddle size order with hslot
  have hslotj : ∀ i (jj : Fin (size i)), slot i ((order i).symm jj).val = jj.val := by
    intro i jj
    change slotsBy c.saddle size order i ((order i).symm jj).val = jj.val
    unfold slotsBy
    rw [dif_pos ((order i).symm jj).property]
    simp
  have hrows : CtxRows c F size order ctx := by
    refine ⟨List.length_ofFn, fun i => by rw [hslice]; exact List.length_ofFn, fun i jj => ?_,
      fun i => ?_, fun i => ?_, fun i hl hpos => ?_⟩
    · intro m
      have hm : m = mem i jj := by
        simp only [m, hslice]
        exact getD_ofFn (mem i) jj default
      rw [hm]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · change (decode (encode (ratOf ((src c i (order i)).base jj))) : ℝ) = _
        rw [dec]
        exact (hbq i jj).1
      · change (decode (encode (ratOf ((src c i (order i)).linear jj))) : ℝ) = _
        rw [dec]
        exact (hlq i jj).1
      · change (decode (encode (ratOf ((src c i (order i)).price jj))) : ℝ) = _
        rw [dec]
        exact (hpq i jj).1
      · change (decode (encode (ratOf ((src c i (order i)).mult jj))) : ℝ) = _
        rw [dec]
        exact (hmq i jj).1
    · refine ⟨?_, ?_, ?_⟩
      · change (decode (encode (ratOf c.params.h)) : ℝ) = c.params.h
        rw [dec]
        exact hhq.1
      · change (decode (encode (ratOf c.params.alpha)) : ℝ) = c.params.alpha
        rw [dec]
        exact hαq.1
      · change (decode (encode (ratOf τ)) : ℝ) = τ
        rw [dec]
        exact hτq.1
    · rw [hheadD]
      change decide ((if (src c i (order i)).loads then 1 else 0 : ℕ) ≠ 0) = _
      cases (src c i (order i)).loads <;> rfl
    · obtain ⟨hw₀, hcost, -⟩ := (hcalls i hl hpos).choose_spec
      refine ⟨(hcalls i hl hpos).choose, hw₀, ?_, hcost⟩
      rw [hheadD]
      change blockId i = _
      simp only [blockId]
      rw [dif_pos ⟨hl, hpos⟩]
  have hC₀ : C₀ * (j + 1) * σ ≤ C * (j + 1) * σ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hgrid₀ : 2 ^ (C₀ * (j + 1) * σ) ≤ n :=
    (Nat.pow_le_pow_right two_pos hC₀).trans hgrid
  have hcurv : ∀ i, (src c i (order i)).loads = true → 0 < size i →
      ∃ L₀, CurvatureBound L₀ (localC c i (order i)) := fun i hl hpos => by
    obtain ⟨_, hw₀, _, hc⟩ := hcalls i hl hpos
    exact curvature_uncast c i (order i) hw₀.symm hc
  have hfine : WordsFine c k W₀ j w a n size ctx := by
    refine ⟨le_max_left _ _, le_max_right _ _, rfl, Nat.le_add_right _ _, ?_, ?_, hfle,
      le_rfl, le_rfl, le_rfl, fun i => by rw [hheadD], ?_, ?_, ?_, fun i h0 => ?_⟩
    · change 2 * B + 120 * U ≤ W₀ + 20000 * U
      omega
    · change (166 * j + 4669) * σ + 1 ≤ 5000 * U
      have h1 : (166 * j + 4669) * σ ≤ 4669 * U := by
        refine le_trans ?_ (Nat.mul_le_mul_left 4669 hJU)
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · change (decode (encode (ratOf (R c))) : ℝ) = R c
      rw [dec]
      exact hRq.1
    · change (decode (encode (ratOf (storedTolerance c k))) : ℝ) = storedTolerance c k
      rw [dec]
      exact hωq.1
    · change (decode (encode (ratOf (margin c k))) : ℝ) = margin c k
      rw [dec]
      exact hρq.1
    · rw [hheadD]
      change f0 i ≤ n
      have h1 : f0 i = 0 := by
        have : IsEmpty (Fiber c.saddle i) := ⟨fun a => (Fin.cast h0 (order i a)).elim0⟩
        exact sum_eq_zero fun b hb => isEmptyElim (α := Fiber c.saddle i) ⟨b, (mem_filter.1 hb).2⟩
      omega
  have hsmall : WordsSmall c.saddle.q (C * U) ctx := by
    have h5000 : 5000 * U ≤ C * U := Nat.mul_le_mul_right _ (by omega)
    have hU5 : ∀ {m : ℕ}, m ≤ 5000 * U → m ≤ 2 ^ (C * U) := fun h => small h (by omega)
    have hKU : K ≤ 2 ^ (2000000 * U) := by
      have h1 : K = 2 ^ (4 * (upperBits B (B + B) + 1)) := by
        rw [pow_mul]
        rfl
      rw [h1]
      refine Nat.pow_le_pow_right two_pos ?_
      unfold upperBits
      omega
    have hwfits : ∀ {y : Ratio}, SignedRatio.Fits y w → SignedRatio.Fits y (C * U) :=
      fun h => h.mono hwC
    refine ⟨fun i => ?_, ?_, ?_, fun m hm => ?_⟩
    · rw [hheadD]
      refine ⟨?_, ?_, ?_⟩
      · change blockId i ≤ _
        refine le_trans ?_ (hFK.trans (pow2 hwC))
        simp only [blockId]
        split
        · exact (Fin.is_lt _).le
        · exact Nat.zero_le _
      · change (if (src c i (order i)).loads then 1 else 0) ≤ _
        refine le_trans ?_ (Nat.one_le_two_pow)
        split <;> omega
      · change 2 ^ gridBits (size i + 2) B ≤ _
        exact pow2 ((hGB i).trans (Nat.mul_le_mul_right _ (by omega)))
    · change ∀ t ∈ [b, Precision.scale b, W, B, f, K, P, P], t ≤ 2 ^ (C * U)
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      refine ⟨hU5 hbU, ?_, ?_, hU5 le_rfl, hU5 (hfU.trans (Nat.mul_le_mul_right _ (by omega))),
        hKU.trans (pow2 (Nat.mul_le_mul_right _ (by omega))), pow2 h5000, pow2 h5000⟩
      · change 2 ^ b ≤ _
        exact pow2 (hbU.trans h5000)
      · change W ≤ _
        have h1 : W₀ ≤ 2 ^ (C * U - 1) :=
          hW₀.trans (Nat.pow_le_pow_right two_pos (by
            have : 2 * U ≤ C * U := Nat.mul_le_mul_right _ (by omega)
            omega))
        have h2 : 20000 * U ≤ 2 ^ (C * U - 1) := by
          refine le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right two_pos ?_)
          have : 20001 * U ≤ C * U := Nat.mul_le_mul_right _ (by omega)
          omega
        have h3 : 2 ^ (C * U) = 2 ^ (C * U - 1) + 2 ^ (C * U - 1) := by
          have : 1 ≤ C * U := Nat.mul_pos (by omega) hU1
          rw [← two_mul, ← pow_succ', Nat.sub_add_cancel this]
        omega
    · change ∀ t ∈ [encode (ratOf c.params.h), encode (ratOf c.params.alpha), encode (ratOf τ),
        encode (ratOf (R c)), encode (ratOf (storedTolerance c k)),
        encode (ratOf (margin c k))], SignedRatio.Fits t (C * U)
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨hwfits hhq.2, hwfits hαq.2, hwfits hτq.2, hwfits hRq.2, hwfits hωq.2,
        hwfits hρq.2⟩
    · change m ∈ (List.ofFn fun i => List.ofFn (mem i)).flatten at hm
      obtain ⟨l, hl, hml⟩ := List.mem_flatten.1 hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      obtain ⟨jj, rfl⟩ := List.mem_ofFn.1 hml
      exact ⟨hwfits (hbq i jj).2, hwfits (hlq i jj).2, hwfits (hpq i jj).2,
        hwfits (hmq i jj).2⟩
  have hheadeq : ∀ i : Fin c.saddle.q, 0 < size i → (ctx.2.2.1.getD i.val default).2.2.2 =
      ∑ b with c.saddle.blk b = i, primal b := fun i _ => by rw [hheadD]
  obtain ⟨hgood, hbounded⟩ := hcore I d q overlap k c S F κ W₀ hw hk j a w n e hκ size order
    hdata hcurv hn hgrid₀ primal
    (fun b => ⟨(hprimal b).1, (hprimal b).2.trans
      (one_div_le_one_div_of_le (pow_pos two_pos _) (pow_le_pow_right₀ one_le_two hC₀))⟩)
    ctx hrows hheadeq hfine
  refine ⟨ctx, rfl, hheadeq, hgood, hrows, fun offset z hz i => ?_⟩
  have hCU : C * (j + 1) * (w + σ + a + 1) = C * U := by rw [hU]; ring
  rw [hCU]
  refine hbounded (C * U) ?_ hsmall offset z hz i
  exact Nat.mul_le_mul_right _ (by omega)

end BlockFlow.Word.BlockStep
