import Formalgo.Lib.IR.LasVegasCompile
import MachineKit.VerifiedWord

/-! # Randomized Channel Publication from `MachineKit.Portable.Certificate` / `VerifiedRegion`

LLM-generated; not checked by a human.

Bridges `MachineKit.Control.VerifiedRegion` (and `MachineKit.Portable.Certificate`) into
`Formalgo.Lib.IR.ChannelCompile.solvableMonteCarlo_of_algoIR`, `solvableZeroError_of_algoIR`,
and `Formalgo.Lib.IR.LasVegasCompile.solvableLasVegas_of_algoIR`, automatically combining
polynomial growth bounds across `pre` → `solver` → `post`.
-/

namespace MachineKit.ChannelWord

open Engine Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open Formalgo.Lib.IR.LasVegasCompile MachineKit.Portable

private theorem evalBinOp_mono {W₁ W₂ op v₁ v₂ v} (hW : W₁ ≤ W₂)
    (h : evalBinOp W₁ op v₁ v₂ = some v) : evalBinOp W₂ op v₁ v₂ = some v := by
  cases op <;> simp only [evalBinOp] at h ⊢ <;>
    split_ifs at h ⊢ <;> first | exact h | omega

private theorem evalExpr_mono {W₁ W₂ env e v} (hW : W₁ ≤ W₂)
    (h : evalExpr W₁ env e = some v) : evalExpr W₂ env e = some v := by
  induction e generalizing v with
  | lit n =>
    simp only [evalExpr] at h ⊢; split_ifs at h ⊢ <;> first | exact h | omega
  | var x =>
    simp only [evalExpr] at h ⊢; split_ifs at h ⊢ <;> first | exact h | omega
  | bin op e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v₁, h₁, v₂, h₂, h₃⟩ := h
    exact ⟨v₁, ih₁ h₁, v₂, ih₂ h₂, evalBinOp_mono hW h₃⟩

private theorem evalExprs_mono {W₁ W₂ env es vs} (hW : W₁ ≤ W₂)
    (h : evalExprs W₁ env es = some vs) : evalExprs W₂ env es = some vs := by
  induction es generalizing vs with
  | nil => exact h
  | cons e es ih =>
    simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨v, hv, ws, hws, rfl⟩ := h
    exact ⟨v, evalExpr_mono hW hv, ws, ih hws, rfl⟩

private theorem exec_mono_W {procs W₁ W₂ s st₀ st₁ k} (hW : W₁ ≤ W₂)
    (h : Exec procs W₁ s st₀ st₁ k) : Exec procs W₂ s st₀ st₁ k := by
  induction h with
  | skip st => exact .skip st
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | setVar st he => exact .setVar st (evalExpr_mono hW he)
  | alloc st h1 h2 h3 =>
    exact .alloc st (evalExpr_mono hW h1) (evalExpr_mono hW h2) (lt_of_lt_of_le h3 hW)
  | load st h1 h2 h3 h4 h5 =>
    exact .load st (evalExpr_mono hW h1) (evalExpr_mono hW h2) h3 h4 (lt_of_lt_of_le h5 hW)
  | store st h1 h2 h3 h4 h5 =>
    exact .store st (evalExpr_mono hW h1) (evalExpr_mono hW h2) (evalExpr_mono hW h3) h4 h5
  | lenOf st h1 h2 h3 =>
    exact .lenOf st (evalExpr_mono hW h1) h2 (lt_of_lt_of_le h3 hW)
  | ifTrue he hne _ ih => exact .ifTrue (evalExpr_mono hW he) hne ih
  | ifFalse he _ ih => exact .ifFalse (evalExpr_mono hW he) ih
  | whileFalse he => exact .whileFalse (evalExpr_mono hW he)
  | whileTrue he hne _ _ ih₁ ih₂ => exact .whileTrue (evalExpr_mono hW he) hne ih₁ ih₂
  | call hp ha hl1 hl2 _ hret ih =>
    exact .call hp (evalExprs_mono hW ha) hl1 hl2 ih fun r hr => lt_of_lt_of_le (hret r hr) hW
  | withArena _ ih => exact .withArena ih
  | readIn st h1 h2 => exact .readIn st h1 (lt_of_lt_of_le h2 hW)
  | writeOut st he => exact .writeOut st (evalExpr_mono hW he)

private theorem encode_list_nat_eq (l : List ℕ) :
    Code.encode (Value := ℕ) l = l.length :: l := by
  change [l.length] ++ l.flatMap (fun x => [x]) = l.length :: l
  simp

private theorem foldr_max_le {xs : List ℕ} {init B : ℕ}
    (hinit : init ≤ B) (hxs : ∀ v ∈ xs, v ≤ B) :
    xs.foldr max init ≤ B := by
  induction xs with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (hxs a List.mem_cons_self) (ih fun v hv => hxs v (List.mem_cons_of_mem _ hv))

private theorem inputMetric_le_of_bounds {α : Type*} [Code α ℕ] (a : α) {B : ℕ}
    (hlen : (Code.encode (Value := ℕ) a).length ≤ B)
    (hval : ∀ v ∈ Code.encode (Value := ℕ) a, v ≤ B) :
    inputMetric a ≤ B :=
  foldr_max_le hlen hval

private theorem poly_compose {C₁ d₁ C₂ d₂ : ℕ} {f g : ℕ → ℕ}
    (h1 : ∀ m, f m ≤ C₁ * (m + 2) ^ d₁)
    (h2 : ∀ m, g m ≤ C₂ * (f m + 2) ^ d₂) :
    ∃ C d : ℕ, ∀ m, g m ≤ C * (m + 2) ^ d := by
  refine ⟨C₂ * (C₁ + 2) ^ d₂, d₁ * d₂, fun m => ?_⟩
  have hpow1 : 1 ≤ (m + 2) ^ d₁ := Nat.pow_pos (by omega)
  have hf : f m + 2 ≤ (C₁ + 2) * (m + 2) ^ d₁ := by
    have hfm := h1 m
    calc
      f m + 2 ≤ C₁ * (m + 2) ^ d₁ + 2 * (m + 2) ^ d₁ := by
        exact Nat.add_le_add hfm (Nat.le_mul_of_pos_right 2 hpow1)
      _ = (C₁ + 2) * (m + 2) ^ d₁ := by ring
  calc
    g m ≤ C₂ * (f m + 2) ^ d₂ := h2 m
    _ ≤ C₂ * ((C₁ + 2) * (m + 2) ^ d₁) ^ d₂ :=
      Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hf d₂)
    _ = C₂ * (C₁ + 2) ^ d₂ * (m + 2) ^ (d₁ * d₂) := by
      rw [mul_pow, ← pow_mul, mul_assoc]

/-- Publish a `SolvableMonteCarlo` theorem on `tdWordRAM.withChannel` from:
- a linear-time `AlgoIR` pre-codec `pre : Prog` producing `(r x, innerIn x)`,
- a `MachineKit.Portable.Certificate` for `solver` on `(innerIn x, bitsList)`,
- a linear-time `AlgoIR` post-codec `post : Prog` producing `pubOut x bits`. -/
theorem solvableMonteCarlo_of_certificate
    {Input InnerIn InnerOut Output : Type}
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [WordCodeCompat Input]
    [Code InnerIn ℕ] [∀ w, Code InnerIn (BitVec w)] [WordCodeCompat InnerIn]
    [Code InnerOut ℕ] [∀ w, Code InnerOut (BitVec w)] [WordCodeCompat InnerOut]
    [Code Output ℕ] [∀ w, Code Output (BitVec w)] [WordCodeCompat Output]
    (pre post : Prog) (hwfPre : pre.wf) (hwfPost : post.wf)
    (r : Input → ℕ) (innerIn : Input → InnerIn)
    (fSol : InnerIn × List ℕ → InnerOut)
    (fPost : InnerOut → Output)
    (WPre TPre : Input → ℕ) (cPre : ℕ)
    (hWPre1 : ∀ x, 1 ≤ WPre x)
    (hTPreLin : ∀ x, TPre x ≤ cPre * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (hPreExec : ∀ x, ∃ st k,
      Exec pre.procs (WPre x) pre.main ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ TPre x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (r x, innerIn x))
    {pSol : Prog} {solBudget : InnerIn × List ℕ → ℕ}
    (solCert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget)
    (WPost : Input → ℕ) (cPost : ℕ)
    (hWPost1 : ∀ x, 1 ≤ WPost x)
    (hPostExec : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec post.procs (WPost x) post.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)), []⟩ st k ∧
      k ≤ cPost * ((Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val))).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val))))
    (hPrePoly : ∃ C d : ℕ, ∀ x, WPre x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d)
    (solTime : Input → ℕ)
    (hSolTime : ∀ x (bits : Fin (r x) → Fin 2),
      solBudget (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) ≤ solTime x)
    (budget : Input → ℕ)
    (hb : ∀ x, solTime x + (Code.encode (Value := ℕ) x).length + r x +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x)
    (spec : IOSpec Input Output) (p : Input → ℚ)
    (bad : ∀ x, (Fin (r x) → Fin 2) → Prop) [∀ x, DecidablePred (bad x)]
    (hGood : ∀ x b, ¬ bad x b →
      spec.valid x (fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val))))
    (hFail : ∀ x, ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => bad x b)).card : ℚ) /
      2 ^ r x ≤ p x) :
    ∃ C : ℕ, TDWordRAM.withDivision.randomized.SolvableMonteCarlo spec
      (fun x => { time := C * budget x, successProb := 1 - (p x : ℝ) }) := by
  obtain ⟨WSol', TSol', factor, hWSol'1, ⟨Cs, ds, hSolPoly⟩, hSolReal, hTSol'Le⟩ := solCert.proof
  obtain ⟨Cpre, dpre, hPreP⟩ := hPrePoly
  -- Uniform per-input polynomial bound on `inputMetric (innerIn x, bitsList)`
  have hMetricIn : ∀ x (bits : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) ≤
        (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x bits
    obtain ⟨stPre, kPre, hexPre, hkPre, _, hPreOut⟩ := hPreExec x
    have hPreOut_eq : Code.encode (Value := ℕ) (r x, innerIn x) =
        r x :: Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ TPre x := by
      have h1 := hexPre.outStream_le
      rw [hPreOut, hPreOut_eq] at h1
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1
      omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v ≤ WPre x := fun v hv => by
      have hmem : v ∈ stPre.outStream := by
        rw [hPreOut, hPreOut_eq]; exact List.mem_cons_of_mem _ hv
      exact Nat.le_of_lt (hexPre.outputBound (by simp) v hmem)
    have hm1 : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
    have hlog1 : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ inputMetric x + 1
      have := Nat.log_le_self 2 (inputMetric x); omega
    have hTPreB : TPre x ≤ 2 * cPre * (inputMetric x + 2) := by
      have h1 := (hTPreLin x).trans (Nat.mul_le_mul_left cPre (by split_ifs <;> omega :
        (Code.encode (Value := ℕ) x).length +
          (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2)))
      have h2 : cPre * (2 * (inputMetric x + 2)) = 2 * cPre * (inputMetric x + 2) := by ring
      omega
    have hPow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ dpre)
    have hPowLin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
      simpa only [pow_one] using this
    have hB : WPre x + TPre x + r x + 2 ≤ (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
      have hpre := hPreP x
      have h1 : WPre x + r x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
        (by omega : WPre x + r x ≤ Cpre * (inputMetric x + 2) ^ dpre).trans
          (Nat.mul_le_mul_left Cpre hPow1)
      have h2 : TPre x ≤ 2 * cPre * (inputMetric x + 2) ^ (dpre + 1) :=
        hTPreB.trans (Nat.mul_le_mul_left (2 * cPre) hPowLin)
      have h3 : 2 ≤ 4 * (inputMetric x + 2) ^ (dpre + 1) := by
        have := Nat.pow_pos (a := inputMetric x + 2) (n := dpre + 1) (by omega)
        omega
      have hR : (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) =
          Cpre * (inputMetric x + 2) ^ (dpre + 1) + 2 * cPre * (inputMetric x + 2) ^ (dpre + 1) +
          4 * (inputMetric x + 2) ^ (dpre + 1) := by ring
      omega
    have henc : Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) =
        Code.encode (Value := ℕ) (innerIn x) ++ r x :: List.ofFn fun i : Fin (r x) => (bits i).val := by
      change Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) _ = _
      rw [encode_list_nat_eq]; simp
    refine inputMetric_le_of_bounds _ ?_ ?_
    · rw [henc]; simp; omega
    · intro v hv
      rw [henc, List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | hv
      · exact (hInVal v hv).trans (by omega)
      · omega
      · simp only [List.mem_ofFn] at hv
        obtain ⟨i, rfl⟩ := hv
        have := (bits i).isLt
        omega
  let WSol : Input → ℕ := fun x =>
    Cs * ((Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) + 2) ^ ds + 1
  let TSolMin : Input → ℕ := fun x => min (factor * solTime x) (WSol x)
  have hSolExecMin : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec pSol.procs (WSol x) pSol.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val), []⟩ st k ∧
      k ≤ TSolMin x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)) := by
    intro x bits
    let z := (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)
    obtain ⟨y, st, k, hex, hk, hin, hout, rfl⟩ := hSolReal z
    have hBound : WSol' z + TSol' z ≤ WSol x := by
      have h1 := hSolPoly z
      have h2 : inputMetric z + 2 ≤ (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) + 2 :=
        Nat.add_le_add_right (hMetricIn x bits) 2
      exact (h1.trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left h2 ds))).trans (Nat.le_succ _)
    have hWle : WSol' z ≤ WSol x := by omega
    have hTle : k ≤ TSolMin x := le_min
      (hk.trans ((hTSol'Le z).trans (Nat.mul_le_mul_left factor (hSolTime x bits))))
      (hk.trans (by omega))
    exact ⟨st, k, exec_mono_W hWle hex, hTle, hin, hout⟩
  have hPoly : ∃ C d : ℕ, ∀ x,
      WPre x + WSol x + WPost x + TSolMin x + r x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨Cw, dw, hCw⟩ := poly_compose
      (f := fun m => (Cpre + 2 * cPre + 4) * (m + 2) ^ (dpre + 1))
      (g := fun m => Cs * ((Cpre + 2 * cPre + 4) * (m + 2) ^ (dpre + 1) + 2) ^ ds)
      (fun _ => le_rfl) (fun _ => le_rfl)
    refine ⟨Cpre + 2 * Cw + 4, max dpre dw, fun x => ?_⟩
    have h1 := hPreP x
    have h2 := hCw (inputMetric x)
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre dw :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ dw ≤ (inputMetric x + 2) ^ max dpre dw :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre dw := Nat.pow_pos (by omega)
    have hTSM : TSolMin x ≤ WSol x := min_le_right _ _
    have hWle : WSol x ≤ Cw * (inputMetric x + 2) ^ max dpre dw + 1 := by
      dsimp only [WSol]
      exact Nat.add_le_add_right (h2.trans (Nat.mul_le_mul_left Cw hp2)) 1
    have hPle : WPre x + WPost x + r x ≤ Cpre * (inputMetric x + 2) ^ max dpre dw :=
      h1.trans (Nat.mul_le_mul_left Cpre hp1)
    have hR : (Cpre + 2 * Cw + 4) * (inputMetric x + 2) ^ max dpre dw =
        Cpre * (inputMetric x + 2) ^ max dpre dw + 2 * (Cw * (inputMetric x + 2) ^ max dpre dw) +
        4 * (inputMetric x + 2) ^ max dpre dw := by ring
    omega
  obtain ⟨C, hMC⟩ := solvableMonteCarlo_of_algoIR pre pSol post hwfPre solCert.formed hwfPost
    r innerIn
    (fun x b => fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val))
    (fun x b => fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)))
    WPre TPre cPre hWPre1 hTPreLin hPreExec
    WSol TSolMin (fun _ => Nat.le_add_left 1 _) hSolExecMin
    WPost cPost hWPost1 hPostExec hPoly
    (fun x => (factor + 1) * budget x)
    (fun x => by
      have hbx := hb x
      have hTSM : TSolMin x ≤ factor * solTime x := min_le_left _ _
      have h1 : (factor + 1) * budget x = factor * budget x + budget x := by ring
      have h2 : factor * solTime x ≤ factor * budget x := Nat.mul_le_mul_left factor (by omega)
      omega)
    spec p bad hGood hFail
  refine ⟨C * (factor + 1), ?_⟩
  have hmul : (fun x => ({ time := C * (factor + 1) * budget x, successProb := 1 - (p x : ℝ) } : TimeProb)) =
      (fun x => { time := C * ((factor + 1) * budget x), successProb := 1 - (p x : ℝ) }) := by
    funext x; congr 1; ring
  rwa [hmul]

/-- Publish a `SolvableZeroError` theorem on `tdWordRAM.withChannel` from:
- a linear-time `AlgoIR` pre-codec `pre : Prog` producing `(r x, innerIn x)`,
- a `MachineKit.Portable.Certificate` for `solver` on `(innerIn x, bitsList)`,
- a linear-time `AlgoIR` post-codec `post : Prog` producing `pubOut x bits : Option Output`. -/
theorem solvableZeroError_of_certificate
    {Input InnerIn InnerOut Output : Type}
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [WordCodeCompat Input]
    [Code InnerIn ℕ] [∀ w, Code InnerIn (BitVec w)] [WordCodeCompat InnerIn]
    [Code InnerOut ℕ] [∀ w, Code InnerOut (BitVec w)] [WordCodeCompat InnerOut]
    [Code Output ℕ] [∀ w, Code Output (BitVec w)] [WordCodeCompat Output]
    (pre post : Prog) (hwfPre : pre.wf) (hwfPost : post.wf)
    (r : Input → ℕ) (innerIn : Input → InnerIn)
    (fSol : InnerIn × List ℕ → InnerOut)
    (fPost : InnerOut → Option Output)
    (WPre TPre : Input → ℕ) (cPre : ℕ)
    (hWPre1 : ∀ x, 1 ≤ WPre x)
    (hTPreLin : ∀ x, TPre x ≤ cPre * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (hPreExec : ∀ x, ∃ st k,
      Exec pre.procs (WPre x) pre.main ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ TPre x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (r x, innerIn x))
    {pSol : Prog} {solBudget : InnerIn × List ℕ → ℕ}
    (solCert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget)
    (WPost : Input → ℕ) (cPost : ℕ)
    (hWPost1 : ∀ x, 1 ≤ WPost x)
    (hPostExec : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec post.procs (WPost x) post.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)), []⟩ st k ∧
      k ≤ cPost * ((Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val))).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val))))
    (hPrePoly : ∃ C d : ℕ, ∀ x, WPre x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d)
    (solTime : Input → ℕ)
    (hSolTime : ∀ x (bits : Fin (r x) → Fin 2),
      solBudget (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) ≤ solTime x)
    (budget : Input → ℕ)
    (hb : ∀ x, solTime x + (Code.encode (Value := ℕ) x).length + r x +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x)
    (spec : IOSpec Input Output) (p : Input → ℚ)
    (bad : ∀ x, (Fin (r x) → Fin 2) → Prop) [∀ x, DecidablePred (bad x)]
    (hSome : ∀ x (b : Fin (r x) → Fin 2), ¬ bad x b →
      fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) ≠ none)
    (hSound : ∀ x (b : Fin (r x) → Fin 2) y,
      fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) = some y → spec.valid x y)
    (hFail : ∀ x, ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => bad x b)).card : ℚ) /
      2 ^ r x ≤ p x) :
    ∃ C : ℕ, TDWordRAM.withDivision.randomized.SolvableZeroError spec
      (fun x => { time := C * budget x, successProb := 1 - (p x : ℝ) }) := by
  obtain ⟨WSol', TSol', factor, hWSol'1, ⟨Cs, ds, hSolPoly⟩, hSolReal, hTSol'Le⟩ := solCert.proof
  obtain ⟨Cpre, dpre, hPreP⟩ := hPrePoly
  have hMetricIn : ∀ x (bits : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) ≤
        (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x bits
    obtain ⟨stPre, kPre, hexPre, hkPre, _, hPreOut⟩ := hPreExec x
    have hPreOut_eq : Code.encode (Value := ℕ) (r x, innerIn x) =
        r x :: Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ TPre x := by
      have h1 := hexPre.outStream_le
      rw [hPreOut, hPreOut_eq] at h1
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1
      omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v ≤ WPre x := fun v hv => by
      have hmem : v ∈ stPre.outStream := by
        rw [hPreOut, hPreOut_eq]; exact List.mem_cons_of_mem _ hv
      exact Nat.le_of_lt (hexPre.outputBound (by simp) v hmem)
    have hm1 : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
    have hlog1 : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ inputMetric x + 1
      have := Nat.log_le_self 2 (inputMetric x); omega
    have hTPreB : TPre x ≤ 2 * cPre * (inputMetric x + 2) := by
      have h1 := (hTPreLin x).trans (Nat.mul_le_mul_left cPre (by split_ifs <;> omega :
        (Code.encode (Value := ℕ) x).length +
          (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2)))
      have h2 : cPre * (2 * (inputMetric x + 2)) = 2 * cPre * (inputMetric x + 2) := by ring
      omega
    have hPow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ dpre)
    have hPowLin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
      simpa only [pow_one] using this
    have hB : WPre x + TPre x + r x + 2 ≤ (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
      have hpre := hPreP x
      have h1 : WPre x + r x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
        (by omega : WPre x + r x ≤ Cpre * (inputMetric x + 2) ^ dpre).trans
          (Nat.mul_le_mul_left Cpre hPow1)
      have h2 : TPre x ≤ 2 * cPre * (inputMetric x + 2) ^ (dpre + 1) :=
        hTPreB.trans (Nat.mul_le_mul_left (2 * cPre) hPowLin)
      have h3 : 2 ≤ 4 * (inputMetric x + 2) ^ (dpre + 1) := by
        have := Nat.pow_pos (a := inputMetric x + 2) (n := dpre + 1) (by omega)
        omega
      have hR : (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) =
          Cpre * (inputMetric x + 2) ^ (dpre + 1) + 2 * cPre * (inputMetric x + 2) ^ (dpre + 1) +
          4 * (inputMetric x + 2) ^ (dpre + 1) := by ring
      omega
    have henc : Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) =
        Code.encode (Value := ℕ) (innerIn x) ++ r x :: List.ofFn fun i : Fin (r x) => (bits i).val := by
      change Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) _ = _
      rw [encode_list_nat_eq]; simp
    refine inputMetric_le_of_bounds _ ?_ ?_
    · rw [henc]; simp; omega
    · intro v hv
      rw [henc, List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | hv
      · exact (hInVal v hv).trans (by omega)
      · omega
      · simp only [List.mem_ofFn] at hv
        obtain ⟨i, rfl⟩ := hv
        have := (bits i).isLt
        omega
  let WSol : Input → ℕ := fun x =>
    Cs * ((Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) + 2) ^ ds + 1
  let TSolMin : Input → ℕ := fun x => min (factor * solTime x) (WSol x)
  have hSolExecMin : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec pSol.procs (WSol x) pSol.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val), []⟩ st k ∧
      k ≤ TSolMin x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)) := by
    intro x bits
    let z := (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)
    obtain ⟨y, st, k, hex, hk, hin, hout, rfl⟩ := hSolReal z
    have hBound : WSol' z + TSol' z ≤ WSol x := by
      have h1 := hSolPoly z
      have h2 : inputMetric z + 2 ≤ (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) + 2 :=
        Nat.add_le_add_right (hMetricIn x bits) 2
      exact (h1.trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left h2 ds))).trans (Nat.le_succ _)
    have hWle : WSol' z ≤ WSol x := by omega
    have hTle : k ≤ TSolMin x := le_min
      (hk.trans ((hTSol'Le z).trans (Nat.mul_le_mul_left factor (hSolTime x bits))))
      (hk.trans (by omega))
    exact ⟨st, k, exec_mono_W hWle hex, hTle, hin, hout⟩
  have hPoly : ∃ C d : ℕ, ∀ x,
      WPre x + WSol x + WPost x + TSolMin x + r x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨Cw, dw, hCw⟩ := poly_compose
      (f := fun m => (Cpre + 2 * cPre + 4) * (m + 2) ^ (dpre + 1))
      (g := fun m => Cs * ((Cpre + 2 * cPre + 4) * (m + 2) ^ (dpre + 1) + 2) ^ ds)
      (fun _ => le_rfl) (fun _ => le_rfl)
    refine ⟨Cpre + 2 * Cw + 4, max dpre dw, fun x => ?_⟩
    have h1 := hPreP x
    have h2 := hCw (inputMetric x)
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre dw :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ dw ≤ (inputMetric x + 2) ^ max dpre dw :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre dw := Nat.pow_pos (by omega)
    have hTSM : TSolMin x ≤ WSol x := min_le_right _ _
    have hWle : WSol x ≤ Cw * (inputMetric x + 2) ^ max dpre dw + 1 := by
      dsimp only [WSol]
      exact Nat.add_le_add_right (h2.trans (Nat.mul_le_mul_left Cw hp2)) 1
    have hPle : WPre x + WPost x + r x ≤ Cpre * (inputMetric x + 2) ^ max dpre dw :=
      h1.trans (Nat.mul_le_mul_left Cpre hp1)
    have hR : (Cpre + 2 * Cw + 4) * (inputMetric x + 2) ^ max dpre dw =
        Cpre * (inputMetric x + 2) ^ max dpre dw + 2 * (Cw * (inputMetric x + 2) ^ max dpre dw) +
        4 * (inputMetric x + 2) ^ max dpre dw := by ring
    omega
  obtain ⟨C, hZE⟩ := solvableZeroError_of_algoIR pre pSol post hwfPre solCert.formed hwfPost
    r innerIn
    (fun x b => fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val))
    (fun x b => fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)))
    WPre TPre cPre hWPre1 hTPreLin hPreExec
    WSol TSolMin (fun _ => Nat.le_add_left 1 _) hSolExecMin
    WPost cPost hWPost1 hPostExec hPoly
    (fun x => (factor + 1) * budget x)
    (fun x => by
      have hbx := hb x
      have hTSM : TSolMin x ≤ factor * solTime x := min_le_left _ _
      have h1 : (factor + 1) * budget x = factor * budget x + budget x := by ring
      have h2 : factor * solTime x ≤ factor * budget x := Nat.mul_le_mul_left factor (by omega)
      omega)
    spec p bad hSome hSound hFail
  refine ⟨C * (factor + 1), ?_⟩
  have hmul : (fun x => ({ time := C * (factor + 1) * budget x, successProb := 1 - (p x : ℝ) } : TimeProb)) =
      (fun x => { time := C * ((factor + 1) * budget x), successProb := 1 - (p x : ℝ) }) := by
    funext x; congr 1; ring
  rwa [hmul]

/-- Publish a `SolvableLasVegasWithin` theorem on `TDWordRAM.withDivision.randomized` from a
zero-error certificate pipeline with failure probability `≤ 1 / 2`. -/
theorem solvableLasVegas_of_certificate
    {Input InnerIn InnerOut Output : Type}
    [Code Input ℕ] [∀ w, Code Input (BitVec w)] [WordCodeCompat Input]
    [Code InnerIn ℕ] [∀ w, Code InnerIn (BitVec w)] [WordCodeCompat InnerIn]
    [Code InnerOut ℕ] [∀ w, Code InnerOut (BitVec w)] [WordCodeCompat InnerOut]
    [Code Output ℕ] [∀ w, Code Output (BitVec w)] [WordCodeCompat Output]
    (pre post : Prog) (hwfPre : pre.wf) (hwfPost : post.wf)
    (r : Input → ℕ) (innerIn : Input → InnerIn)
    (fSol : InnerIn × List ℕ → InnerOut)
    (fPost : InnerOut → Option Output)
    (WPre TPre : Input → ℕ) (cPre : ℕ)
    (hWPre1 : ∀ x, 1 ≤ WPre x)
    (hTPreLin : ∀ x, TPre x ≤ cPre * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (hPreExec : ∀ x, ∃ st k,
      Exec pre.procs (WPre x) pre.main ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ TPre x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (r x, innerIn x))
    {pSol : Prog} {solBudget : InnerIn × List ℕ → ℕ}
    (solCert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget)
    (WPost : Input → ℕ) (cPost : ℕ)
    (hWPost1 : ∀ x, 1 ≤ WPost x)
    (hPostExec : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec post.procs (WPost x) post.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)), []⟩ st k ∧
      k ≤ cPost * ((Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val))).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val))))
    (hPrePoly : ∃ C d : ℕ, ∀ x, WPre x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d)
    (solTime : Input → ℕ)
    (hSolTime : ∀ x (bits : Fin (r x) → Fin 2),
      solBudget (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) ≤ solTime x)
    (budget : Input → ℕ)
    (hb : ∀ x, solTime x + (Code.encode (Value := ℕ) x).length + r x +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x)
    (spec : IOSpec Input Output) (p : Input → ℚ)
    (bad : ∀ x, (Fin (r x) → Fin 2) → Prop) [∀ x, DecidablePred (bad x)]
    (hSome : ∀ x (b : Fin (r x) → Fin 2), ¬ bad x b →
      fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) ≠ none)
    (hSound : ∀ x (b : Fin (r x) → Fin 2) y,
      fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) = some y → spec.valid x y)
    (hFail : ∀ x, ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => bad x b)).card : ℚ) /
      2 ^ r x ≤ p x)
    (hHalf : ∀ x, p x ≤ 1 / 2) :
    ∃ C : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun x => ((C * budget x : ℕ) : ℝ)) := by
  obtain ⟨WSol', TSol', factor, hWSol'1, ⟨Cs, ds, hSolPoly⟩, hSolReal, hTSol'Le⟩ := solCert.proof
  obtain ⟨Cpre, dpre, hPreP⟩ := hPrePoly
  have hMetricIn : ∀ x (bits : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) ≤
        (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x bits
    obtain ⟨stPre, kPre, hexPre, hkPre, _, hPreOut⟩ := hPreExec x
    have hPreOut_eq : Code.encode (Value := ℕ) (r x, innerIn x) =
        r x :: Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ TPre x := by
      have h1 := hexPre.outStream_le
      rw [hPreOut, hPreOut_eq] at h1
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1
      omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v ≤ WPre x := fun v hv => by
      have hmem : v ∈ stPre.outStream := by
        rw [hPreOut, hPreOut_eq]; exact List.mem_cons_of_mem _ hv
      exact Nat.le_of_lt (hexPre.outputBound (by simp) v hmem)
    have hm1 : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
    have hlog1 : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ inputMetric x + 1
      have := Nat.log_le_self 2 (inputMetric x); omega
    have hTPreB : TPre x ≤ 2 * cPre * (inputMetric x + 2) := by
      have h1 := (hTPreLin x).trans (Nat.mul_le_mul_left cPre (by split_ifs <;> omega :
        (Code.encode (Value := ℕ) x).length +
          (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2)))
      have h2 : cPre * (2 * (inputMetric x + 2)) = 2 * cPre * (inputMetric x + 2) := by ring
      omega
    have hPow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ dpre)
    have hPowLin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
      simpa only [pow_one] using this
    have hB : WPre x + TPre x + r x + 2 ≤ (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
      have hpre := hPreP x
      have h1 : WPre x + r x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
        (by omega : WPre x + r x ≤ Cpre * (inputMetric x + 2) ^ dpre).trans
          (Nat.mul_le_mul_left Cpre hPow1)
      have h2 : TPre x ≤ 2 * cPre * (inputMetric x + 2) ^ (dpre + 1) :=
        hTPreB.trans (Nat.mul_le_mul_left (2 * cPre) hPowLin)
      have h3 : 2 ≤ 4 * (inputMetric x + 2) ^ (dpre + 1) := by
        have := Nat.pow_pos (a := inputMetric x + 2) (n := dpre + 1) (by omega)
        omega
      have hR : (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) =
          Cpre * (inputMetric x + 2) ^ (dpre + 1) + 2 * cPre * (inputMetric x + 2) ^ (dpre + 1) +
          4 * (inputMetric x + 2) ^ (dpre + 1) := by ring
      omega
    have henc : Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val) =
        Code.encode (Value := ℕ) (innerIn x) ++ r x :: List.ofFn fun i : Fin (r x) => (bits i).val := by
      change Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) _ = _
      rw [encode_list_nat_eq]; simp
    refine inputMetric_le_of_bounds _ ?_ ?_
    · rw [henc]; simp; omega
    · intro v hv
      rw [henc, List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | hv
      · exact (hInVal v hv).trans (by omega)
      · omega
      · simp only [List.mem_ofFn] at hv
        obtain ⟨i, rfl⟩ := hv
        have := (bits i).isLt
        omega
  let WSol : Input → ℕ := fun x =>
    Cs * ((Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) + 2) ^ ds + 1
  let TSolMin : Input → ℕ := fun x => min (factor * solTime x) (WSol x)
  have hSolExecMin : ∀ x (bits : Fin (r x) → Fin 2), ∃ st k,
      Exec pSol.procs (WSol x) pSol.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val), []⟩ st k ∧
      k ≤ TSolMin x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)) := by
    intro x bits
    let z := (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)
    obtain ⟨y, st, k, hex, hk, hin, hout, rfl⟩ := hSolReal z
    have hBound : WSol' z + TSol' z ≤ WSol x := by
      have h1 := hSolPoly z
      have h2 : inputMetric z + 2 ≤ (Cpre + 2 * cPre + 4) * (inputMetric x + 2) ^ (dpre + 1) + 2 :=
        Nat.add_le_add_right (hMetricIn x bits) 2
      exact (h1.trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left h2 ds))).trans (Nat.le_succ _)
    have hWle : WSol' z ≤ WSol x := by omega
    have hTle : k ≤ TSolMin x := le_min
      (hk.trans ((hTSol'Le z).trans (Nat.mul_le_mul_left factor (hSolTime x bits))))
      (hk.trans (by omega))
    exact ⟨st, k, exec_mono_W hWle hex, hTle, hin, hout⟩
  have hPoly : ∃ C d : ℕ, ∀ x,
      WPre x + WSol x + WPost x + TSolMin x + r x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨Cw, dw, hCw⟩ := poly_compose
      (f := fun m => (Cpre + 2 * cPre + 4) * (m + 2) ^ (dpre + 1))
      (g := fun m => Cs * ((Cpre + 2 * cPre + 4) * (m + 2) ^ (dpre + 1) + 2) ^ ds)
      (fun _ => le_rfl) (fun _ => le_rfl)
    refine ⟨Cpre + 2 * Cw + 4, max dpre dw, fun x => ?_⟩
    have h1 := hPreP x
    have h2 := hCw (inputMetric x)
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre dw :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ dw ≤ (inputMetric x + 2) ^ max dpre dw :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre dw := Nat.pow_pos (by omega)
    have hTSM : TSolMin x ≤ WSol x := min_le_right _ _
    have hWle : WSol x ≤ Cw * (inputMetric x + 2) ^ max dpre dw + 1 := by
      dsimp only [WSol]
      exact Nat.add_le_add_right (h2.trans (Nat.mul_le_mul_left Cw hp2)) 1
    have hPle : WPre x + WPost x + r x ≤ Cpre * (inputMetric x + 2) ^ max dpre dw :=
      h1.trans (Nat.mul_le_mul_left Cpre hp1)
    have hR : (Cpre + 2 * Cw + 4) * (inputMetric x + 2) ^ max dpre dw =
        Cpre * (inputMetric x + 2) ^ max dpre dw + 2 * (Cw * (inputMetric x + 2) ^ max dpre dw) +
        4 * (inputMetric x + 2) ^ max dpre dw := by ring
    omega
  obtain ⟨C, hLV⟩ := solvableLasVegas_of_algoIR pre pSol post hwfPre solCert.formed hwfPost
    r innerIn
    (fun x b => fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val))
    (fun x b => fPost (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)))
    WPre TPre cPre hWPre1 hTPreLin hPreExec
    WSol TSolMin (fun _ => Nat.le_add_left 1 _) hSolExecMin
    WPost cPost hWPost1 hPostExec hPoly
    (fun x => (factor + 1) * budget x)
    (fun x => by
      have hbx := hb x
      have hTSM : TSolMin x ≤ factor * solTime x := min_le_left _ _
      have h1 : (factor + 1) * budget x = factor * budget x + budget x := by ring
      have h2 : factor * solTime x ≤ factor * budget x := Nat.mul_le_mul_left factor (by omega)
      omega)
    spec p bad hSome hSound hFail hHalf
  refine ⟨C * (factor + 1), ?_⟩
  have hmul : (fun x => ((C * (factor + 1) * budget x : ℕ) : ℝ)) =
      (fun x => ((C * ((factor + 1) * budget x) : ℕ) : ℝ)) := by
    funext x; congr 1; ring
  rwa [hmul]

end MachineKit.ChannelWord
