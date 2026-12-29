import Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
import Formalgo.Lib.IR.CodeCompat
import MachineKit.ChannelWord

set_option linter.all false

/-! # Generic `AlgoIR` metadata-forwarding and channel-bridge helpers

LLM-generated; not checked by a human.

Provides `exec_outStream_append` and `Certificate.prependList`, which wraps any
`MachineKit.Portable.Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget` on `InnerIn × List ℕ → InnerOut`
to forward an arbitrary `meta : List ℕ` straight from `inStream` to `outStream` before running `pSol`.
This lets `post` codecs read `(meta, innerOut)` cleanly without modifying any compiled solver region.
-/


namespace Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers

open Formalgo Formalgo.Lib.IR MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs

/-! ## 1. `Exec` outStream prefix preservation -/

theorem exec_mono_W {procs : List Proc} {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) {s : Stmt}
    {st₀ st₁ : State} {k : ℕ} (h : Exec procs W₁ s st₀ st₁ k) :
    Exec procs W₂ s st₀ st₁ k := by
  have evalBinOp_mono : ∀ {op v₁ v₂ v}, evalBinOp W₁ op v₁ v₂ = some v →
      evalBinOp W₂ op v₁ v₂ = some v := by
    intro op v₁ v₂ v he
    cases op <;> simp only [evalBinOp] at he ⊢ <;> split_ifs at he ⊢ <;> first | exact he | omega
  have evalExpr_mono : ∀ {env e v}, evalExpr W₁ env e = some v →
      evalExpr W₂ env e = some v := by
    intro env e
    induction e with
    | lit n => intro v he; simp only [evalExpr] at he ⊢; split_ifs at he ⊢ <;> first | exact he | omega
    | var x => intro v he; simp only [evalExpr] at he ⊢; split_ifs at he ⊢ <;> first | exact he | omega
    | bin op e₁ e₂ ih₁ ih₂ =>
      intro v he
      simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ⊢
      rcases he with ⟨v₁, h1, v₂, h2, hop⟩
      exact ⟨v₁, ih₁ h1, v₂, ih₂ h2, evalBinOp_mono hop⟩
  have evalExprs_mono : ∀ {env es vs}, evalExprs W₁ env es = some vs →
      evalExprs W₂ env es = some vs := by
    intro env es
    induction es with
    | nil => intro vs he; exact he
    | cons e es ih =>
      intro vs he
      simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at he ⊢
      rcases he with ⟨v, hv, ws, hws, rfl⟩
      exact ⟨v, evalExpr_mono hv, ws, ih hws, rfl⟩
  induction h with
  | skip st => exact .skip st
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | setVar st he => exact .setVar st (evalExpr_mono he)
  | alloc st hlen hinit hcap =>
    exact .alloc st (evalExpr_mono hlen) (evalExpr_mono hinit) (lt_of_lt_of_le hcap hW)
  | load st hb hi hget hidx hlt =>
    exact .load st (evalExpr_mono hb) (evalExpr_mono hi) hget hidx (lt_of_lt_of_le hlt hW)
  | store st hb hi hv hget hidx =>
    exact .store st (evalExpr_mono hb) (evalExpr_mono hi) (evalExpr_mono hv) hget hidx
  | lenOf st hb hget hlt =>
    exact .lenOf st (evalExpr_mono hb) hget (lt_of_lt_of_le hlt hW)
  | ifTrue hc hne _ ih => exact .ifTrue (evalExpr_mono hc) hne ih
  | ifFalse hc _ ih => exact .ifFalse (evalExpr_mono hc) ih
  | whileFalse hc => exact .whileFalse (evalExpr_mono hc)
  | whileTrue hc hne _ _ ih₁ ih₂ => exact .whileTrue (evalExpr_mono hc) hne ih₁ ih₂
  | readIn st hin hlt => exact .readIn st hin (lt_of_lt_of_le hlt hW)
  | writeOut st he => exact .writeOut st (evalExpr_mono he)
  | call hpid hargs hplen hretlen _ hret ih =>
    exact .call hpid (evalExprs_mono hargs) hplen hretlen ih
      (fun r hr => lt_of_lt_of_le (hret r hr) hW)
  | withArena _ ih => exact .withArena ih

theorem inputMetric_le_of_bounds {A : Type*} [Code A ℕ] (x : A) {B : ℕ}
    (hlen : (Code.encode (Value := ℕ) x).length ≤ B)
    (hvals : ∀ v ∈ Code.encode (Value := ℕ) x, v ≤ B) :
    inputMetric x ≤ B := by
  unfold inputMetric
  suffices ∀ (l : List ℕ) (acc : ℕ), acc ≤ B → (∀ v ∈ l, v ≤ B) → l.foldr max acc ≤ B from
    this _ _ hlen hvals
  intro l acc hacc hl
  induction l with
  | nil => exact hacc
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (hl a List.mem_cons_self) (ih fun v hv => hl v (List.mem_cons_of_mem _ hv))

theorem exec_outStream_append {procs : List Proc} {W : ℕ} {s : Stmt} {st₀ st₁ : State} {k : ℕ}
    (h : Exec procs W s st₀ st₁ k) (pref : List ℕ) :
    Exec procs W s
      { st₀ with outStream := pref ++ st₀.outStream }
      { st₁ with outStream := pref ++ st₁.outStream } k := by
  induction h with
  | skip st => exact .skip _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | setVar st he => exact .setVar _ he
  | alloc st hlen hinit hcap => exact .alloc _ hlen hinit hcap
  | load st hb hi hget hidx hlt =>
    exact .load { st with outStream := pref ++ st.outStream } hb hi hget hidx hlt
  | store st hb hi hv hget hidx =>
    exact .store { st with outStream := pref ++ st.outStream } hb hi hv hget hidx
  | lenOf st hb hget hlt => exact .lenOf _ hb hget hlt
  | ifTrue hc hne _ ih => exact .ifTrue hc hne ih
  | ifFalse hc _ ih => exact .ifFalse hc ih
  | whileFalse hc => exact .whileFalse hc
  | whileTrue hc hne _ _ ih₁ ih₂ => exact .whileTrue hc hne ih₁ ih₂
  | readIn st hin hlt => exact .readIn _ hin hlt
  | writeOut st he =>
    have h1 := Exec.writeOut (procs := procs) (W := W)
      { st with outStream := pref ++ st.outStream } he
    simpa [List.append_assoc] using h1
  | @call _ _ _ _ _ st₀ st₁ _ hpid hargs hplen hretlen _ hret ih =>
    exact .call (st₀ := { st₀ with outStream := pref ++ st₀.outStream })
      (st₁ := { st₁ with outStream := pref ++ st₁.outStream }) hpid hargs hplen hretlen ih hret
  | withArena _ ih => exact .withArena ih

/-! ## 2. Forwarding a `List ℕ` metadata prefix around any `Prog` -/

private def copyMetaStmt : Stmt :=
  .seq (.readIn 0)
    (.seq (.writeOut (.var 0))
      (.seq (.setVar 1 (.lit 0))
        (.seq (.whileLoop (.bin .less (.var 1) (.var 0))
          (.seq (.readIn 2)
            (.seq (.writeOut (.var 2))
              (.setVar 1 (.bin .add (.var 1) (.lit 1))))))
          (.seq (.setVar 0 (.lit 0))
            (.seq (.setVar 1 (.lit 0))
              (.setVar 2 (.lit 0)))))))

private theorem copyMetaStmt_wf (procs : List Proc) : copyMetaStmt.wfCalls procs := by
  simp [copyMetaStmt, Stmt.wfCalls]

private theorem copyMetaStmt_maxVar : copyMetaStmt.maxVar = 3 := by
  decide

private theorem copyMetaStmt_exec {procs : List Proc} {W : ℕ}
    (hW : 1 < W) (md rest : List ℕ)
    (hlenW : md.length + 1 < W) (hvals : ∀ v ∈ md, v < W) :
    ∃ k, Exec procs W copyMetaStmt
      ⟨Env.empty, [], md.length :: md ++ rest, []⟩
      ⟨Env.empty, [], rest, md.length :: md⟩ k ∧
      k = 4 * md.length + 7 := by
  have hloop : ∀ (rem : List ℕ) (i : ℕ) (env : Env) (out : List ℕ),
      env 0 = md.length → env 1 = i → i + rem.length = md.length →
      (∀ v ∈ rem, v < W) →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.var 1) (.var 0))
          (.seq (.readIn 2)
            (.seq (.writeOut (.var 2))
              (.setVar 1 (.bin .add (.var 1) (.lit 1))))))
          ⟨env, [], rem ++ rest, out⟩
          ⟨env', [], rest, out ++ rem⟩ k ∧
        k = 4 * rem.length + 1 ∧
        (∀ z, z ≠ 1 → z ≠ 2 → env' z = env z) := by
    intro rem
    induction rem with
    | nil =>
      intro i env out h0 h1 hsum _
      have hi : i = md.length := by simp at hsum; omega
      simp only [List.nil_append, List.append_nil]
      refine ⟨env, 1, .whileFalse ?_, by simp, fun _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, h0, h1, hi, show md.length < W by omega, hW]
    | cons a rem' ih =>
      intro i env out h0 h1 hsum hvr
      have hi_lt : i < md.length := by simp at hsum; omega
      have haW : a < W := hvr a List.mem_cons_self
      have hcond : evalExpr W env (.bin .less (.var 1) (.var 0)) = some 1 := by
        simp [evalExpr, evalBinOp, h0, h1, show i < W by omega,
          show md.length < W by omega, hW, hi_lt]
      let env1 := env.set 2 a
      let env2 := env1.set 1 (i + 1)
      have hr : Exec procs W (.readIn 2)
          ⟨env, [], (a :: rem') ++ rest, out⟩ ⟨env1, [], rem' ++ rest, out⟩ 1 :=
        .readIn _ rfl haW
      have hw : Exec procs W (.writeOut (.var 2))
          ⟨env1, [], rem' ++ rest, out⟩ ⟨env1, [], rem' ++ rest, out ++ [a]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, env1, haW])
      have hi : Exec procs W (.setVar 1 (.bin .add (.var 1) (.lit 1)))
          ⟨env1, [], rem' ++ rest, out ++ [a]⟩ ⟨env2, [], rem' ++ rest, out ++ [a]⟩ 1 := by
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ (by decide : (1 : Var) ≠ 2), h1,
          show i < W by omega, hW, show i + 1 < W by omega]
      obtain ⟨env', k', hrec, hk', hpres⟩ := ih (i + 1) env2 (out ++ [a])
        (by simp [env2, env1, Env.set_ne _ _ (by decide : (0 : Var) ≠ 1),
          Env.set_ne _ _ (by decide : (0 : Var) ≠ 2), h0])
        (by simp [env2]) (by simp at hsum; omega)
        (fun v hv => hvr v (List.mem_cons_of_mem _ hv))
      have hout : out ++ [a] ++ rem' = out ++ a :: rem' := by simp
      rw [hout] at hrec
      refine ⟨env', 1 + (1 + (1 + 1)) + k',
        .whileTrue hcond (by decide) (.seq hr (.seq hw hi)) hrec,
        by simp [hk']; omega, fun z hz1 hz2 => ?_⟩
      rw [hpres z hz1 hz2]
      simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  have h1 : Exec procs W (.readIn 0)
      ⟨Env.empty, [], md.length :: md ++ rest, []⟩
      ⟨Env.empty.set 0 md.length, [], md ++ rest, []⟩ 1 :=
    .readIn _ rfl (by omega)
  have h2 : Exec procs W (.writeOut (.var 0))
      ⟨Env.empty.set 0 md.length, [], md ++ rest, []⟩
      ⟨Env.empty.set 0 md.length, [], md ++ rest, [md.length]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, show md.length < W by omega])
  have h3 : Exec procs W (.setVar 1 (.lit 0))
      ⟨Env.empty.set 0 md.length, [], md ++ rest, [md.length]⟩
      ⟨(Env.empty.set 0 md.length).set 1 0, [], md ++ rest, [md.length]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env', k', hlp, hk', hpres⟩ := hloop md 0 ((Env.empty.set 0 md.length).set 1 0)
    [md.length]
    (by simp [Env.set_ne _ _ (by decide : (0 : Var) ≠ 1)])
    (by simp) (by omega) hvals
  have hclear_eq : (((env'.set 0 0).set 1 0).set 2 0) = Env.empty := by
    funext z
    by_cases hz2 : z = 2
    · subst hz2; simp [Env.empty]
    · by_cases hz1 : z = 1
      · subst hz1; simp [Env.empty, Env.set_ne _ _ hz2]
      · by_cases hz0 : z = 0
        · subst hz0; simp [Env.empty]
        · simp only [Env.set_ne _ _ hz2, Env.set_ne _ _ hz1, Env.set_ne _ _ hz0]
          rw [hpres z hz1 hz2]
          simp [Env.set_ne _ _ hz1, Env.set_ne _ _ hz0, Env.empty]
  have hc0 : Exec procs W (.setVar 0 (.lit 0))
      ⟨env', [], rest, [md.length] ++ md⟩
      ⟨env'.set 0 0, [], rest, [md.length] ++ md⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hc1 : Exec procs W (.setVar 1 (.lit 0))
      ⟨env'.set 0 0, [], rest, [md.length] ++ md⟩
      ⟨(env'.set 0 0).set 1 0, [], rest, [md.length] ++ md⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hc2 : Exec procs W (.setVar 2 (.lit 0))
      ⟨(env'.set 0 0).set 1 0, [], rest, [md.length] ++ md⟩
      ⟨Env.empty, [], rest, md.length :: md⟩ 1 := by
    have h := Exec.setVar (procs := procs) (W := W) (x := 2) (e := .lit 0) (v := 0)
      ⟨(env'.set 0 0).set 1 0, [], rest, [md.length] ++ md⟩
      (by simp [evalExpr, show 0 < W by omega])
    simpa [hclear_eq] using h
  refine ⟨1 + (1 + (1 + (k' + (1 + (1 + 1))))),
    .seq h1 (.seq h2 (.seq h3 (.seq hlp (.seq hc0 (.seq hc1 hc2))))), by omega⟩

/-- Wrap `pSol` so it forwards a leading `List ℕ` metadata stream from `inStream` to `outStream`
before running `pSol.main` with a clean `Env.empty`. -/
def prependListProg (pSol : Prog) : Prog where
  procs := pSol.procs
  mainLocals := max 3 pSol.mainLocals
  main := .seq copyMetaStmt pSol.main

theorem prependListProg_wf {pSol : Prog} (hwf : pSol.wf) : (prependListProg pSol).wf := by
  refine ⟨?_, ⟨copyMetaStmt_wf pSol.procs, hwf.2.1⟩, hwf.2.2⟩
  change max copyMetaStmt.maxVar pSol.main.maxVar ≤ max 3 pSol.mainLocals
  rw [copyMetaStmt_maxVar]
  exact max_le_max_left 3 hwf.1

/-- Wrap any `Certificate pSol` on `InnerIn × List ℕ → InnerOut` into a `Certificate` on
`(List ℕ × InnerIn) × List ℕ → List ℕ × InnerOut` that forwards `md : List ℕ` unchanged. -/
theorem Certificate.prependList {InnerIn InnerOut : Type}
    [Code InnerIn ℕ] [Code InnerOut ℕ]
    {pSol : Prog} {fSol : InnerIn × List ℕ → InnerOut} {solBudget : InnerIn × List ℕ → ℕ}
    (cert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget) :
    Certificate (prependListProg pSol)
      ⟨fun (z : (List ℕ × InnerIn) × List ℕ) y => y = (z.1.1, fSol (z.1.2, z.2))⟩
      (fun z => solBudget (z.1.2, z.2) + 4 * z.1.1.length + 7) := by
  obtain ⟨W, T, factor, hW1, ⟨Cs, ds, hPoly⟩, hReal, hTle⟩ := cert.proof
  refine ⟨prependListProg_wf cert.formed, ?_⟩
  let W' : (List ℕ × InnerIn) × List ℕ → ℕ :=
    fun z => max (W (z.1.2, z.2)) (inputMetric z + 2)
  let T' : (List ℕ × InnerIn) × List ℕ → ℕ :=
    fun z => T (z.1.2, z.2) + 4 * z.1.1.length + 7
  refine ⟨W', T', max factor 1, fun z => le_trans (by omega) (le_max_right _ _), ?_, ?_, ?_⟩
  · -- Polynomial bound on `W' z + T' z`
    have hmet_sub : ∀ z : (List ℕ × InnerIn) × List ℕ,
        inputMetric (z.1.2, z.2) ≤ inputMetric z := by
      intro ⟨⟨md, inner⟩, bits⟩
      have henc : Code.encode (Value := ℕ) ((md, inner), bits) =
          Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) (inner, bits) := by
        change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++
          Code.encode (Value := ℕ) bits =
          Code.encode (Value := ℕ) md ++ (Code.encode (Value := ℕ) inner ++
            Code.encode (Value := ℕ) bits)
        exact List.append_assoc _ _ _
      refine inputMetric_le_of_bounds (inner, bits) ?_ ?_
      · have h1 := length_le_inputMetric ((md, inner), bits)
        rw [henc, List.length_append] at h1
        omega
      · intro v hv
        apply le_inputMetric ((md, inner), bits)
        rw [henc]
        exact List.mem_append_right _ hv
    have hmlen : ∀ z : (List ℕ × InnerIn) × List ℕ, z.1.1.length ≤ inputMetric z := by
      intro ⟨⟨md, inner⟩, bits⟩
      have h1 := length_le_inputMetric ((md, inner), bits)
      change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner ++
        Code.encode (Value := ℕ) bits).length ≤ _ at h1
      rw [code_list_nat] at h1
      simp only [List.length_append, List.length_cons] at h1
      dsimp only
      omega
    refine ⟨Cs + 6, max ds 1, fun z => ?_⟩
    have hp := hPoly (z.1.2, z.2)
    have hm := hmet_sub z
    have hl := hmlen z
    have hpow1 : (inputMetric (z.1.2, z.2) + 2) ^ ds ≤ (inputMetric z + 2) ^ max ds 1 :=
      (Nat.pow_le_pow_left (by omega) ds).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hpow2 : inputMetric z + 2 ≤ (inputMetric z + 2) ^ max ds 1 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric z + 2 by omega) (le_max_right ds 1)
      simpa only [pow_one] using this
    have hWT : W (z.1.2, z.2) + T (z.1.2, z.2) ≤ Cs * (inputMetric z + 2) ^ max ds 1 :=
      hp.trans (Nat.mul_le_mul_left Cs hpow1)
    have hW'le : W' z ≤ W (z.1.2, z.2) + (inputMetric z + 2) := by
      dsimp only [W']; omega
    have hdist : (Cs + 6) * (inputMetric z + 2) ^ max ds 1 =
        Cs * (inputMetric z + 2) ^ max ds 1 + 6 * (inputMetric z + 2) ^ max ds 1 := by ring
    dsimp only [T']
    omega
  · -- Realizes
    intro ⟨⟨md, inner⟩, bits⟩
    obtain ⟨y, st, k, hex, hk, hin, hout, rfl⟩ := hReal (inner, bits)
    have hW_ge : W (inner, bits) ≤ W' ((md, inner), bits) := le_max_left _ _
    have hW_gt : 1 < W' ((md, inner), bits) := by
      dsimp only [W']
      exact lt_of_lt_of_le (by omega) (le_max_right _ _)
    have henc_in : Code.encode (Value := ℕ) ((md, inner), bits) =
        md.length :: md ++ Code.encode (Value := ℕ) (inner, bits) := by
      change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++
        Code.encode (Value := ℕ) bits = _
      rw [code_list_nat, List.append_assoc, List.cons_append]
      rfl
    have hlenW : md.length + 1 < W' ((md, inner), bits) := by
      have h1 := length_le_inputMetric ((md, inner), bits)
      rw [henc_in] at h1
      simp only [List.length_cons, List.length_append] at h1
      dsimp only [W']; omega
    have hvalsW : ∀ v ∈ md, v < W' ((md, inner), bits) := fun v hv => by
      have h1 : v ≤ inputMetric ((md, inner), bits) := by
        apply le_inputMetric ((md, inner), bits)
        rw [henc_in]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
      dsimp only [W']; omega
    obtain ⟨kMeta, hMeta, hkMeta⟩ := copyMetaStmt_exec (procs := pSol.procs)
      (W := W' ((md, inner), bits)) hW_gt md (Code.encode (Value := ℕ) (inner, bits))
      hlenW hvalsW
    have hexW : Exec pSol.procs (W' ((md, inner), bits)) pSol.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (inner, bits), []⟩ st k :=
      exec_mono_W hW_ge hex
    have hexPref := exec_outStream_append hexW (md.length :: md)
    simp only [List.append_nil] at hexPref
    refine ⟨(md, fSol (inner, bits)),
      { st with outStream := md.length :: md ++ st.outStream },
      kMeta + k, ?_, ?_, hin, ?_, rfl⟩
    · change Exec pSol.procs (W' ((md, inner), bits)) (.seq copyMetaStmt pSol.main)
        ⟨Env.empty, [], Code.encode (Value := ℕ) ((md, inner), bits), []⟩ _ (kMeta + k)
      rw [henc_in]
      exact .seq hMeta hexPref
    · dsimp only [T']; omega
    · rw [hout]
      change md.length :: md ++ Code.encode (Value := ℕ) (fSol (inner, bits)) =
        Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) (fSol (inner, bits))
      rw [code_list_nat, List.cons_append]
  · -- Budget bound
    intro z
    have h1 := hTle (z.1.2, z.2)
    have hfac1 : factor ≤ max factor 1 := le_max_left _ _
    have hfac2 : 1 ≤ max factor 1 := le_max_right _ _
    dsimp only [T']
    calc T (z.1.2, z.2) + 4 * z.1.1.length + 7
        ≤ factor * solBudget (z.1.2, z.2) + 1 * (4 * z.1.1.length + 7) := by omega
      _ ≤ max factor 1 * solBudget (z.1.2, z.2) + max factor 1 * (4 * z.1.1.length + 7) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hfac1) (Nat.mul_le_mul_right _ hfac2)
      _ = max factor 1 * (solBudget (z.1.2, z.2) + 4 * z.1.1.length + 7) := by ring

/-- Extract a uniform polynomial output-metric cap `WOut : Input → ℕ` from any solver `Certificate`
and any uniform polynomial bound on `WPre x + r x` plus pre-execution. This immediately supplies
`WPost` for `postProg_exec` across all 5 algorithms. -/
theorem Certificate.output_poly_bound
    {Input InnerIn InnerOut : Type}
    [Code Input ℕ] [Code InnerIn ℕ] [Code InnerOut ℕ]
    {pre pSol : Prog} {r : Input → ℕ} {innerIn : Input → InnerIn}
    {fSol : InnerIn × List ℕ → InnerOut} {solBudget : InnerIn × List ℕ → ℕ}
    {WPre TPre : Input → ℕ} {cPre : ℕ}
    (hTPre : ∀ x, TPre x ≤ cPre * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (hPreExec : ∀ x, ∃ st k,
      Exec pre.procs (WPre x) pre.main ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ TPre x ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (r x, innerIn x))
    (hPrePoly : ∃ C d : ℕ, ∀ x, WPre x + r x ≤ C * (inputMetric x + 2) ^ d)
    (solCert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget) :
    ∃ (WOut : Input → ℕ) (Cw dw : ℕ),
      (∀ x, 1 ≤ WOut x) ∧
      (∀ x, WOut x ≤ Cw * (inputMetric x + 2) ^ dw) ∧
      (∀ x (bits : Fin (r x) → Fin 2),
        inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)) + 10 < WOut x) := by
  obtain ⟨WSol', TSol', _, _, ⟨Cs, ds, hSolPoly⟩, hSolReal, _⟩ := solCert.proof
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
      have h1 := (hTPre x).trans (Nat.mul_le_mul_left cPre (by split_ifs <;> omega :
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
        hpre.trans (Nat.mul_le_mul_left Cpre hPow1)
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
      rw [code_list_nat]; simp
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
  let K := Cpre + 2 * cPre + 4
  let WOut : Input → ℕ := fun x =>
    Cs * (K * (inputMetric x + 2) ^ (dpre + 1) + 2) ^ ds + 16
  refine ⟨WOut, Cs * (K + 2) ^ ds + 16, (dpre + 1) * ds, fun _ => by dsimp only [WOut]; omega, ?_, ?_⟩
  · intro x
    have hpow1 : 1 ≤ (inputMetric x + 2) ^ (dpre + 1) := Nat.pow_pos (by omega)
    have hbase : K * (inputMetric x + 2) ^ (dpre + 1) + 2 ≤ (K + 2) * (inputMetric x + 2) ^ (dpre + 1) := by
      have : 2 ≤ 2 * (inputMetric x + 2) ^ (dpre + 1) := by omega
      have hdist : (K + 2) * (inputMetric x + 2) ^ (dpre + 1) =
          K * (inputMetric x + 2) ^ (dpre + 1) + 2 * (inputMetric x + 2) ^ (dpre + 1) := by ring
      omega
    have h1 : Cs * (K * (inputMetric x + 2) ^ (dpre + 1) + 2) ^ ds ≤
        Cs * (K + 2) ^ ds * (inputMetric x + 2) ^ ((dpre + 1) * ds) := by
      calc Cs * (K * (inputMetric x + 2) ^ (dpre + 1) + 2) ^ ds
          ≤ Cs * ((K + 2) * (inputMetric x + 2) ^ (dpre + 1)) ^ ds :=
            Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left hbase ds)
        _ = Cs * (K + 2) ^ ds * (inputMetric x + 2) ^ ((dpre + 1) * ds) := by
            rw [mul_pow, ← pow_mul, mul_assoc]
    have h2 : 1 ≤ (inputMetric x + 2) ^ ((dpre + 1) * ds) := Nat.pow_pos (by omega)
    have h3 : 16 ≤ 16 * (inputMetric x + 2) ^ ((dpre + 1) * ds) := by omega
    have hR : (Cs * (K + 2) ^ ds + 16) * (inputMetric x + 2) ^ ((dpre + 1) * ds) =
        Cs * (K + 2) ^ ds * (inputMetric x + 2) ^ ((dpre + 1) * ds) +
        16 * (inputMetric x + 2) ^ ((dpre + 1) * ds) := by ring
    dsimp only [WOut]; omega
  · intro x bits
    let z := (innerIn x, List.ofFn fun i : Fin (r x) => (bits i).val)
    obtain ⟨y, st, k, hex, hk, _, hout, rfl⟩ := hSolReal z
    have hWT : WSol' z + TSol' z ≤ Cs * (K * (inputMetric x + 2) ^ (dpre + 1) + 2) ^ ds :=
      (hSolPoly z).trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (Nat.add_le_add_right (hMetricIn x bits) 2) ds))
    have hlen : (Code.encode (Value := ℕ) (fSol z)).length ≤ TSol' z := by
      have h1 := hex.outStream_le
      rw [hout] at h1
      simp only [List.length_nil, Nat.zero_add] at h1
      exact h1.trans hk
    have hvals : ∀ v ∈ Code.encode (Value := ℕ) (fSol z), v ≤ WSol' z := fun v hv =>
      Nat.le_of_lt (hex.outputBound (by simp) v (hout ▸ hv))
    have hm : inputMetric (fSol z) ≤ WSol' z + TSol' z :=
      inputMetric_le_of_bounds (fSol z) (by omega) (fun v hv => (hvals v hv).trans (by omega))
    dsimp only [WOut, z] at hm hWT ⊢
    omega

end Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
