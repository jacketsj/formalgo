import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare.Invoke
import BlockFlow.Impl.Level.RationalWidthPolylog
import BlockFlow.Impl.Services.RationalGraphWidthGrowth

/-!
# Joint `(ell, a)` polynomial bounds for the quantized hierarchy

`Native.Hierarchy.Prepare.call.price` and `Tape.Installed.hierarchyPolynomial_polylog`
existentially quantify `(C, k)` *inside* `∀ a`. For `WP6`, where `C_ref, e_ref, C_loop, e_loop`
are quantified *before* `∀ a` (and `a ≤ w.unit` via `SeedsValid.unit_ge`), this module lifts
the `Polylog` proofs in `RationalWidthPolylog` and `Polylog` to joint polynomials in
`(ell, a)`, yielding fixed constants `(C, e)` independent of `a`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace BlockFlow.Word.Program.RefineRegion.HierPoly

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx.Level
open BlockFlow.Impl BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.MaxFlow.WordFlow.Installed

private abbrev sBR (p : ℕ × ℕ) : ℕ := logCount p.1 + p.2
private abbrev P2 (f : ℕ × ℕ → ℕ) : Prop := PolynomialIn sBR f

private theorem k2 (k : ℕ) : P2 (fun _ => k) := PolynomialIn.const sBR k

private theorem log2_p : P2 (fun p => logCount p.1) :=
  (PolynomialIn.identity sBR).mono (fun p => by unfold sBR; omega)

private theorem r2_p : P2 (fun p => p.2) :=
  (PolynomialIn.identity sBR).mono (fun p => by unfold sBR; omega)

private theorem r8_p : P2 (fun p => p.2 + 8) := r2_p.add (k2 8)

private theorem rounds2 : P2 (fun p => roundBound p.1 p.2) := by
  unfold roundBound
  exact ((k2 829440).mul r8_p).mul (log2_p.pow 2)

private theorem depth2 : P2 (fun p => depthBound p.1 p.2) := by
  unfold depthBound
  exact ((k2 36).mul rounds2).mul log2_p

private theorem levelCount2 : P2 (fun p => levelCountBound p.1) :=
  (k2 1).add ((k2 3).mul log2_p)

private theorem fairCalls2 : P2 (fun p => fairCallsBound p.1 p.2) := by
  refine ((((k2 4).mul (((k2 160).add ((k2 16).mul log2_p)).add
    ((k2 6).mul r8_p))).add (k2 1)).mono fun p => ?_)
  have h1 := fairCallsBound_polylog p.1 p.2
  have h2 : Nat.clog 2 (p.2 + 8) ≤ p.2 + 8 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  omega

private theorem auxQuality2 : P2 (fun p => auxQualityBound p.1 p.2) :=
  (((k2 (11 * 364 * 256 * 3234816 * 360 * 36 * 14976 * 829440 ^ 12)).mul (r8_p.pow 12)).mul
    (log2_p.pow 31)).mono (fun p => auxQualityBound_polylog p.1 p.2)

private theorem invEps2 : P2 (fun p => invEpsBound p.1 p.2) :=
  (k2 18).mul (rounds2.pow 2)

private theorem residualMWU2 : P2 (fun p => residualMWUBound p.1 p.2) := by
  unfold residualMWUBound invFairAccuracyBound
  exact ((k2 8).mul log2_p).mul (((k2 36).mul
    ((((k2 24).mul fairCalls2).mul auxQuality2).mul invEps2)).pow 2)

private theorem correctionMWU2 : P2 (fun p => correctionMWUBound p.1 p.2) :=
  ((k2 8).mul log2_p).mul (((k2 72).mul auxQuality2).pow 2)

private theorem response2 : P2 (fun p => responsePolynomial p.1 p.2) := by
  unfold responsePolynomial
  refine PolynomialIn.add ?_ ?_
  · exact (((k2 (729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2)).mul (r8_p.pow 31)).mul
      (log2_p.pow 74))
  · exact (((k2 (16 * 72 ^ 2 * auxQualityCoeff ^ 2)).mul (r8_p.pow 24)).mul
      (log2_p.pow 64))

private theorem pair2 : P2 (fun p => pairPolynomial p.1 p.2) := by
  unfold pairPolynomial
  have he := ((k2 729).mul r8_p).mul log2_p
  have ht := (k2 2).mul log2_p
  exact ((k2 64).mul ((he.add ht).add (k2 1))).add
    (((he.add ht).add response2).mul ((k2 64).mul log2_p))

private theorem node2 : P2 (fun p => nodePolynomial p.1 p.2) := by
  unfold nodePolynomial
  have hp := (k2 4).mul pair2
  exact (((k2 32).add rounds2).add hp).add
    (rounds2.mul ((((k2 48).add ((k2 16).mul rounds2)).add ((k2 40).mul log2_p)).add hp))

private theorem level2 : P2 (fun p => levelPolynomial p.1 p.2) := by
  unfold levelPolynomial
  exact ((k2 2).mul node2).mul (((k2 3).mul depth2).add (k2 2))

private theorem gridWidth2 : P2 (fun p => gridWidthPolynomial p.1 p.2) := by
  unfold gridWidthPolynomial
  exact ((k2 6).add ((k2 3).mul (rounds2.add (k2 1)))).add ((r2_p.add (k2 5)).mul log2_p)

private theorem publicConstantBits2 : P2 (fun p => publicConstantBits p.1 p.2) := by
  unfold publicConstantBits
  exact (k2 10000000).mul ((((rounds2.add depth2).add levelCount2).add (k2 13)))

private theorem beforeFairBits2 {q : ℕ × ℕ → ℕ} (hq : P2 q) :
    P2 (fun p => beforeFairBits p.1 p.2 (q p)) :=
  ((((((hq.add publicConstantBits2).add gridWidth2).add
    rounds2).add residualMWU2).add correctionMWU2).add log2_p).add (k2 4)

private theorem fairInputBits2 {q : ℕ × ℕ → ℕ} (hq : P2 q) :
    P2 (fun p => fairInputBits p.1 p.2 (q p)) :=
  (k2 20).mul (beforeFairBits2 hq)

private theorem fairMassBits2 {w : ℕ × ℕ → ℕ} (hw : P2 w) :
    P2 (fun p => Trace.fairMassBits (w p) (publicCounts p.1 p.2)) :=
  ((k2 128).mul ((hw.add (k2 1)).pow 2)).mul (fairCalls2.add (k2 1))

private theorem errBits2 {l w : ℕ × ℕ → ℕ} (hl : P2 l) (hw : P2 w) :
    P2 (fun p => Trace.errBits (l p) (w p)) :=
  (hl.add (hw.add (k2 1))).add (k2 1)

private theorem growth2 {d l w v : ℕ × ℕ → ℕ}
    (hd : P2 d) (hl : P2 l) (hw : P2 w) (hv : P2 v) :
    P2 (fun p => Trace.growth (d p) (l p) (w p) (v p)) :=
  (((hd.add (hl.add hw)).add (k2 1)).add ((k2 2).mul hv)).add (k2 2)

private theorem responseBits2 {d l w v r k : ℕ × ℕ → ℕ}
    (hd : P2 d) (hl : P2 l) (hw : P2 w) (hv : P2 v) (hr : P2 r) (hk : P2 k) :
    P2 (fun p => Trace.responseBits (d p) (l p) (w p) (v p) (r p) (k p)) :=
  ((((hr.add (k2 1)).mul ((((hk.add hk).add (k2 1)).add hv).add (k2 1))).add
    hd).add (hl.add (errBits2 hl hw))).add (k2 1)

private theorem weightBits2 {d l w v r k K : ℕ × ℕ → ℕ}
    (hd : P2 d) (hl : P2 l) (hw : P2 w) (hv : P2 v) (hr : P2 r) (hk : P2 k) (hK : P2 K) :
    P2 (fun p => Trace.weightBits (d p) (l p) (w p) (v p) (r p) (k p) (K p)) :=
  responseBits2 hd hl hw hv hr (hk.add (hK.mul (growth2 hd hl (errBits2 hl hw) hv)))

private theorem paramBits2 {d l w v : ℕ × ℕ → ℕ}
    (hd : P2 d) (hl : P2 l) (hw : P2 w) (hv : P2 v) :
    P2 (fun p => Trace.paramBits (d p) (l p) (w p) (v p)) :=
  ((((hd.add (k2 1)).add (hl.add (hw.add (k2 1)))).add (k2 4)).add (hv.add (k2 6)))

private theorem routeBits2 {d l w v r K : ℕ × ℕ → ℕ}
    (hd : P2 d) (hl : P2 l) (hw : P2 w) (hv : P2 v) (hr : P2 r) (hK : P2 K) :
    P2 (fun p => Trace.routeBits (d p) (l p) (w p) (v p) (r p) (K p)) :=
  (paramBits2 hd hl hw hv).add
    (weightBits2 hd hl hw (paramBits2 hd hl hw hv) hr (k2 1) hK)

private theorem publicFairBits2 {q : ℕ × ℕ → ℕ} (hq : P2 q) :
    P2 (fun p => publicFairBits p.1 p.2 (q p)) := by
  unfold publicFairBits Trace.fairBits
  let hI := fairInputBits2 hq
  let hM := fairMassBits2 hI
  let hR := levelCount2.add (k2 2)
  exact (((k2 4).mul hM).add (k2 6)).add
    (routeBits2 hM hI hM hM hR residualMWU2) |>.add
    (routeBits2 hM hI hM hM hR correctionMWU2)

private theorem publicFairOutputBits2 {q : ℕ × ℕ → ℕ} (hq : P2 q) :
    P2 (fun p => publicFairOutputBits p.1 p.2 (q p)) := by
  unfold publicFairOutputBits
  let h := fairInputBits2 hq
  exact ((((h.add (((k2 1).add h).mul fairCalls2)).add
    (h.add (k2 5))).add (((k2 1).add h).mul h)).add
    (((k2 4).mul h).add (k2 26)))

private theorem hierarchyWidth2 {q : ℕ × ℕ → ℕ} (hq : P2 q) :
    P2 (fun p => hierarchyWidthPolynomial p.1 p.2 (q p)) := by
  unfold hierarchyWidthPolynomial publicNodeBits
  exact ((k2 4000000).mul ((((fairInputBits2 hq).add
    (publicFairBits2 hq)).add (publicFairOutputBits2 hq)).add
    (fairMassBits2 (fairInputBits2 hq)))).mul (rounds2.add (k2 1))

private theorem of_P2 {f : ℕ × ℕ → ℕ} (hf : P2 f) :
    ∃ C e : ℕ, ∀ ell a : ℕ,
      f (Online.bound ell, gameExponent (a + 1)) ≤ C * (ell + a + 1) ^ e := by
  obtain ⟨C, e, hb⟩ := hf.bound
  refine ⟨C * 45 ^ e, e, fun ell a => ?_⟩
  have hlog := online_logCount_le ell
  have hs : sBR (Online.bound ell, gameExponent (a + 1)) + 1 ≤ 45 * (ell + a + 1) := by
    unfold sBR gameExponent
    dsimp only
    omega
  exact (hb _).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs e)).trans_eq
    (by rw [mul_pow]; ring))

/-- Joint `(ell, a)` polynomial bound on `hierarchyPolynomial (Online.bound ell) (a + 1)`. -/
theorem hierarchyPolynomial_joint_poly :
    ∃ C e : ℕ, ∀ ell a : ℕ,
      hierarchyPolynomial (Online.bound ell) (a + 1) ≤ C * (ell + a + 1) ^ e := by
  have hp : P2 (fun p => 3 * logCount p.1 * (4 + levelPolynomial p.1 p.2)) :=
    ((k2 3).mul log2_p).mul ((k2 4).add level2)
  obtain ⟨C, e, h⟩ := of_P2 hp
  exact ⟨C, e, fun ell a => h ell a⟩

/-- Joint `(ell, a)` polynomial bound on `Native.Hierarchy.width ell (a + 1)`. -/
theorem width_joint_poly :
    ∃ C e : ℕ, ∀ ell a : ℕ, 1 ≤ ell →
      Native.Hierarchy.width ell (a + 1) ≤ C * (ell + a + 1) ^ e := by
  have hq : P2 (fun p => 276 * logCount p.1) := (k2 276).mul log2_p
  obtain ⟨C, e, h⟩ := of_P2 (hierarchyWidth2 hq)
  refine ⟨C + 61, max e 1, fun ell a hell => ?_⟩
  have hS : inputDenom ell ≤ 2 ^ (240 * ell) := Nat.pow_le_pow_right (by decide) (by omega)
  have hi : graphInputBits (inputDenom ell) ell ≤ 276 * logCount (Online.bound ell) :=
    (graphInputBits_le (inputDenom ell) ell hS hell).trans
      (Nat.mul_le_mul_left 276 (online_logCount_ge ell))
  have hm := hierarchyWidth_mono (Online.bound ell) (gameExponent (a + 1)) hi
  have h1 := (hm.trans (h ell a)).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (le_max_left e 1)))
  have h2 : 60 * ell + 1 ≤ 61 * (ell + a + 1) ^ max e 1 := by
    have hpow : ell + a + 1 ≤ (ell + a + 1) ^ max e 1 := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ ell + a + 1 by omega) (le_max_right e 1)
    omega
  unfold Native.Hierarchy.width
  rw [Nat.add_mul]
  omega

/-- Joint `(ell, a)` polynomial bound on `installedHierarchyBudget d a`. -/
theorem installedHierarchyBudget_joint_poly :
    ∃ C e : ℕ, ∀ {I : BlockInstance} (d : Problem I) (a : ℕ),
      Tape.Installed.installedHierarchyBudget d a ≤
        C * (I.n + I.m + 1) * (scaleBits d.R + a + 1) ^ e := by
  obtain ⟨C, e, h⟩ := hierarchyPolynomial_joint_poly
  refine ⟨5 * C, e, fun {I} d a => ?_⟩
  unfold Tape.Installed.installedHierarchyBudget
  have hcs : cutSize d.R = Online.bound (scaleBits d.R) := rfl
  rw [hcs]
  have h1 := h (scaleBits d.R) a
  have h2 : 1 + (I.n + I.m) + 2 * (I.m + I.m) ≤ 5 * (I.n + I.m + 1) := by omega
  calc
    _ ≤ (C * (scaleBits d.R + a + 1) ^ e) * (5 * (I.n + I.m + 1)) := Nat.mul_le_mul h1 h2
    _ = 5 * C * (I.n + I.m + 1) * (scaleBits d.R + a + 1) ^ e := by ring

/-- Joint `(ell, a)` polynomial bound on `Native.Hierarchy.Prepare.call.region.plan.cost`
with fixed constants `(C, e)` independent of `a`. -/
theorem prepare_cost_joint_poly :
    ∃ C e : ℕ, ∀ {I : BlockInstance} (d : Problem I) (a : ℕ)
      (X : I.Coord → ℝ) (_ : InRange I d.R X) (xs : List ℕ) (i : ℕ),
      let ell := scaleBits d.R
      let N := Tape.Installed.installedHierarchyBudget d a
      let W := Native.Hierarchy.width ell (a + 1)
      let controls : Native.Hierarchy.Prepare.Controls :=
        ((cutSize d.R, gameExponent (a + 1), ell, inputDenom ell, 2 ^ W), N)
      let raw := Engine.Library.NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
      let x : Native.Hierarchy.Prepare.Input := (controls, raw, List.ofFn (numerators d X), xs, i)
      Native.Hierarchy.Prepare.call.region.plan.cost x ≤
        C * (I.m + 1) * (ell + a + 1) ^ e := by
  obtain ⟨K_ver, hK_ver⟩ := Native.Hierarchy.Prepare.verified.price
  obtain ⟨K_gr, hK_gr⟩ := graph_price
  obtain ⟨C_w, e_w, hW⟩ := width_joint_poly
  obtain ⟨C_h, e_h, hH⟩ := hierarchyPolynomial_joint_poly
  have hrp := GraphMachine.rate_poly (PolynomialIn.identity (id : ℕ → ℕ))
    ((PolynomialIn.const (id : ℕ → ℕ) K_gr).mul
      (((PolynomialIn.identity (id : ℕ → ℕ)).add (PolynomialIn.const id 1)).pow 5))
  obtain ⟨C_r, e_r, hR⟩ := hrp.bound
  let e := max (e_w * e_r) e_h
  let C := 3 * C_r * (C_w + 1) ^ e_r + (K_ver + 1) * (7 * C_h + 10)
  refine ⟨C, e, fun {I} d a X hX xs i => ?_⟩
  intro ell N W controls raw x
  let S := ell + a + 1
  have hell : 1 ≤ ell := scaleBits_pos d.data.two_le
  have hS1 : 1 ≤ S := by omega
  have hcost_eq : Native.Hierarchy.Prepare.call.region.plan.cost x =
      Native.Hierarchy.Prepare.verified.region.plan.cost x + 1 +
        graphRegion.plan.cost (Native.Hierarchy.Prepare.output x).2 := rfl
  rw [hcost_eq]
  have hz := Native.Hierarchy.Prepare.source d a X xs i
  change (Native.Hierarchy.Prepare.output x).2 =
    graphInput (splitGraph I.G) (numerators d X) (cutSize d.R) (a + 1) ell W
      (BinaryReplay.window xs i N) 0 at hz
  rw [hz]
  let env := hX.envelope d.data.two_le d.size
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hn := BlockFlow.Ipm.Nonlinear.Work.size_le d.connected hm
  have hgr := hK_gr (splitGraph I.G) (numerators d X) ell (a + 1) (BinaryReplay.window xs i N) 0
    env.vertices env.edges (by omega) (fun e => (numerator_bounds d X hX e).2.2.2)
  have hW_le : W + 1 ≤ (C_w + 1) * S ^ e_w := by
    have h1 : W ≤ C_w * S ^ e_w := hW ell a hell
    have h2 : 1 ≤ S ^ e_w := Nat.one_le_pow _ _ hS1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hrate_le : GraphMachine.rate W (K_gr * (W + 1) ^ 5) ≤ C_r * (C_w + 1) ^ e_r * S ^ e := by
    have h1 := hR W
    have h2 : (W + 1) ^ e_r ≤ ((C_w + 1) * S ^ e_w) ^ e_r := Nat.pow_le_pow_left hW_le e_r
    rw [mul_pow, ← pow_mul] at h2
    have h3 : S ^ (e_w * e_r) ≤ S ^ e := Nat.pow_le_pow_right hS1 (le_max_left _ _)
    calc
      _ ≤ C_r * (W + 1) ^ e_r := h1
      _ ≤ C_r * ((C_w + 1) ^ e_r * S ^ (e_w * e_r)) := Nat.mul_le_mul_left _ h2
      _ ≤ C_r * ((C_w + 1) ^ e_r * S ^ e) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = _ := by ring
  let gi := graphInput (splitGraph I.G) (numerators d X) (Online.bound ell) (a + 1) ell W
    (BinaryReplay.window xs i N) 0
  have hgr' : graphRegion.plan.cost gi ≤ (I.m + 1) * (3 * C_r * (C_w + 1) ^ e_r * S ^ e) := by
    have hnm : I.n + I.m + 1 ≤ 3 * (I.m + 1) := by omega
    calc
      graphRegion.plan.cost gi
        ≤ (I.n + I.m + 1) * GraphMachine.rate W (K_gr * (W + 1) ^ 5) := hgr
      _ ≤ (3 * (I.m + 1)) * (C_r * (C_w + 1) ^ e_r * S ^ e) := Nat.mul_le_mul hnm hrate_le
      _ = _ := by ring
  have hver : Native.Hierarchy.Prepare.verified.region.plan.cost x ≤ K_ver * (1 + I.m + N) := hK_ver x
  have hN : N ≤ (I.m + 1) * (7 * C_h * S ^ e) := by
    have hNdef : N = hierarchyPolynomial (Online.bound ell) (a + 1) *
        (1 + (I.n + I.m) + 2 * (I.m + I.m)) := rfl
    rw [hNdef]
    have h1 : hierarchyPolynomial (Online.bound ell) (a + 1) ≤ C_h * S ^ e :=
      (hH ell a).trans (Nat.mul_le_mul_left C_h (Nat.pow_le_pow_right hS1 (le_max_right _ _)))
    have h2 : 1 + (I.n + I.m) + 2 * (I.m + I.m) ≤ 7 * (I.m + 1) := by omega
    calc
      _ ≤ (C_h * S ^ e) * (7 * (I.m + 1)) := Nat.mul_le_mul h1 h2
      _ = _ := by ring
  have hSe : 1 ≤ S ^ e := Nat.one_le_pow _ _ hS1
  have h1m : 1 + I.m ≤ (I.m + 1) * (1 * S ^ e) := by
    rw [Nat.one_mul, Nat.add_comm 1 I.m]
    exact Nat.le_mul_of_pos_right _ hSe
  have hver' : Native.Hierarchy.Prepare.verified.region.plan.cost x + 1 ≤
      (I.m + 1) * ((K_ver + 1) * (7 * C_h + 10) * S ^ e) := by
    have hsum : 1 + I.m + N ≤ (I.m + 1) * ((7 * C_h + 1) * S ^ e) := by
      have : (I.m + 1) * ((7 * C_h + 1) * S ^ e) =
          (I.m + 1) * (1 * S ^ e) + (I.m + 1) * (7 * C_h * S ^ e) := by ring
      omega
    have hm1 : 1 ≤ (I.m + 1) * S ^ e := Nat.mul_pos (Nat.succ_pos _) hSe
    have hk1 : K_ver * ((I.m + 1) * ((7 * C_h + 1) * S ^ e)) + 1 ≤
        (I.m + 1) * ((K_ver + 1) * (7 * C_h + 10) * S ^ e) := by
      have hmul : K_ver * ((I.m + 1) * ((7 * C_h + 1) * S ^ e)) + (I.m + 1) * S ^ e ≤
          (I.m + 1) * ((K_ver + 1) * (7 * C_h + 10) * S ^ e) := by
        have hcoeff : K_ver * (7 * C_h + 1) + 1 ≤ (K_ver + 1) * (7 * C_h + 10) := by
          have : (K_ver + 1) * (7 * C_h + 10) =
              K_ver * (7 * C_h + 1) + 9 * K_ver + 7 * C_h + 10 := by ring
          omega
        calc
          _ = (I.m + 1) * ((K_ver * (7 * C_h + 1) + 1) * S ^ e) := by ring
          _ ≤ (I.m + 1) * (((K_ver + 1) * (7 * C_h + 10)) * S ^ e) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcoeff)
          _ = _ := by ring
      omega
    exact (Nat.add_le_add_right (hver.trans (Nat.mul_le_mul_left K_ver hsum)) 1).trans hk1
  calc
    Native.Hierarchy.Prepare.verified.region.plan.cost x + 1 + graphRegion.plan.cost gi
      ≤ (I.m + 1) * ((K_ver + 1) * (7 * C_h + 10) * S ^ e) +
          (I.m + 1) * (3 * C_r * (C_w + 1) ^ e_r * S ^ e) := Nat.add_le_add hver' hgr'
    _ = C * (I.m + 1) * S ^ e := by unfold C; ring

/-- Joint `(ell, a)` polynomial bound on `cutQuality R a`. -/
theorem cutQuality_joint_poly :
    ∃ C e : ℕ, ∀ (R : ℝ) (a : ℕ), 2 ≤ R →
      cutQuality R a ≤ (C : ℝ) * ((scaleBits R + a + 1 : ℕ) : ℝ) ^ e := by
  let K : ℕ := 256 * 3234816 * 360 * 829440 ^ 6
  refine ⟨K * 50 ^ 6 * 37 ^ 17, 23, fun R a hR => ?_⟩
  have hle := cutQuality_le hR a
  have h1 : 2 * a + 50 ≤ 50 * (scaleBits R + a + 1) := by omega
  have h2 : scaleBits R ≤ scaleBits R + a + 1 := by omega
  have hqf_nat : qualityFactor a ≤ K * 50 ^ 6 * 37 ^ 17 * (scaleBits R + a + 1) ^ 6 := by
    unfold qualityFactor
    have hpow := Nat.pow_le_pow_left h1 6
    rw [mul_pow] at hpow
    calc
      K * (2 * a + 50) ^ 6 * 37 ^ 17
        ≤ K * (50 ^ 6 * (scaleBits R + a + 1) ^ 6) * 37 ^ 17 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hpow)
      _ = K * 50 ^ 6 * 37 ^ 17 * (scaleBits R + a + 1) ^ 6 := by ring
  have hqf : (qualityFactor a : ℝ) ≤
      ((K * 50 ^ 6 * 37 ^ 17 : ℕ) : ℝ) * ((scaleBits R + a + 1 : ℕ) : ℝ) ^ 6 := by
    exact_mod_cast hqf_nat
  have hpow2 : (scaleBits R : ℝ) ^ 17 ≤ ((scaleBits R + a + 1 : ℕ) : ℝ) ^ 17 := by
    exact_mod_cast Nat.pow_le_pow_left h2 17
  refine hle.trans ?_
  calc
    (qualityFactor a : ℝ) * (scaleBits R : ℝ) ^ 17
      ≤ (((K * 50 ^ 6 * 37 ^ 17 : ℕ) : ℝ) * ((scaleBits R + a + 1 : ℕ) : ℝ) ^ 6) *
          ((scaleBits R + a + 1 : ℕ) : ℝ) ^ 17 := by
        gcongr
    _ = ((K * 50 ^ 6 * 37 ^ 17 : ℕ) : ℝ) * ((scaleBits R + a + 1 : ℕ) : ℝ) ^ 23 := by
      ring

end BlockFlow.Word.Program.RefineRegion.HierPoly
