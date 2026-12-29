import Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec
import BlockFlow.Word.Applications.Multi.KCommPairMath
import Formalgo.Data.MultiDigraph

set_option linter.all false

/-! # Codecs, metadata-padding wrapper, and rational post-codecs for `Multicommodity`

LLM-generated; not checked by a human.

Provides:
- Public input/output types using native `ℤ`/`ℚ` (`MultiFlowOutput`, `PairInput`, `CommInput`,
  `MultiflowInput`) with no artificial `U` parameter or common-denominator output `D`.
- Exact `Code.encode (Value := ℕ)` characterizations.
- `Certificate.wrapPadMeta`: wraps a solver `Certificate` so that a 4-word valid metadata header
  `[1, k, m, maxVal]` is padded with `(k + 1) * (m + 1) * (Nat.log 2 maxVal + 1)` zeros,
  keeping the reduced-rational `writeNatRat` post-codec strictly linear in its encoded input length.
- `postFlowProg` and `postPairProg` emitting reduced `ℚ` flow entries via `writeNatRat`.
-/

set_option linter.style.longLine false

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec

open Formalgo Formalgo.Lib.IR MachineKit.Portable
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi

/-! ## 1. Public input/output types -/

/-- Shared rational multicommodity flow output: `⟨k, m, f⟩` with `f : Fin k → Fin m → ℚ`. -/
abbrev MultiFlowOutput := Σ k m, Fin k → Fin m → ℚ

/-- Public input for `kCommodityPairFlow` (capacities, `(src, sink, dem)` triples, accuracy `eps : ℚ`). -/
abbrev PairInput :=
  Σ n m k, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (Fin k → ℕ × ℕ × ℕ) × ℚ

/-- Public input for `kCommodityFlow` (capacities, integer demands, positive start flow, `eps : ℚ`). -/
abbrev CommInput :=
  Σ n m k, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (Fin k → Fin n → ℤ) × (Fin k → G.edgeSet → ℕ) × ℚ

/-- Public input for `kMultiflow` (capacities, `(src, sink)` pairs, accuracy `eps : ℚ`). -/
abbrev MultiflowInput :=
  Σ n m k, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (Fin k → ℕ × ℕ) × ℚ

/-- Internal solver output matching `BlockConvexFlow.Word.Output`. -/
abbrev InnerOut := ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-! ## 2. Exact `Code.encode (Value := ℕ)` characterizations -/

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem code_innerOut (o : InnerOut) :
    Code.encode (Value := ℕ) o =
      [o.1, o.2.1, o.2.2.1.length] ++ (o.2.2.1.map fun p => [p.1, p.2]).flatten ++
      [o.2.2.2.length] ++ (o.2.2.2.map fun p => [p.1, p.2]).flatten := by
  have hp : ∀ l : List (ℕ × ℕ), Code.encode (Value := ℕ) l =
      l.length :: (l.map fun p => [p.1, p.2]).flatten := by
    intro l
    change [l.length] ++ l.flatMap (fun p => [p.1] ++ [p.2]) = _
    simp [flatMap_eq_flatten_map]
  change [o.1] ++ ([o.2.1] ++ (Code.encode (Value := ℕ) o.2.2.1 ++ Code.encode (Value := ℕ) o.2.2.2)) = _
  rw [hp, hp]; simp [List.append_assoc]

theorem code_multiFlowOutput (y : MultiFlowOutput) :
    Code.encode (Value := ℕ) y =
      [y.1, y.2.1, y.1] ++
        (List.ofFn fun i : Fin y.1 =>
          y.2.1 :: (List.ofFn fun e : Fin y.2.1 => Code.encode (Value := ℕ) (y.2.2 i e)).flatten).flatten := by
  rcases y with ⟨k, m, f⟩
  change [k] ++ ([m] ++ Code.encode (Value := ℕ) f) = _
  rw [code_fun_fin]
  have hf : (List.ofFn f).flatMap (Code.encode (Value := ℕ)) =
      (List.ofFn fun i : Fin k =>
        m :: (List.ofFn fun e : Fin m => Code.encode (Value := ℕ) (f i e)).flatten).flatten := by
    rw [flatMap_eq_flatten_map, List.map_ofFn]
    congr 1; apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_ofFn, Function.comp_def]
    rw [code_fun_fin, flatMap_eq_flatten_map, List.map_ofFn]
    rfl
  rw [hf]; simp

theorem code_multiFlowOutput_zero :
    Code.encode (Value := ℕ) (⟨0, 0, fun i => Fin.elim0 i⟩ : MultiFlowOutput) = [0, 0, 0] := by
  rw [code_multiFlowOutput]; simp

theorem code_pairSections (d : KCommodityPairData) :
    Code.encode (Value := ℕ) d.sections =
      [4, 1, 5, d.n, d.m, d.k, d.U, d.eps, d.m] ++
      (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]).flatten ++
      [d.k] ++ (List.ofFn fun i : Fin d.k => [2, (d.src i).val, (d.sink i).val]).flatten ++
      [d.k] ++ (List.ofFn fun i : Fin d.k => [1, d.demand i]).flatten := by
  have henc1 : ∀ l : List ℕ, Code.encode (Value := ℕ) l = l.length :: l := code_list_nat
  have henc2 : ∀ ll : List (List ℕ),
      Code.encode (Value := ℕ) ll = ll.length :: (ll.map fun r => r.length :: r).flatten := fun ll => by
    change [ll.length] ++ ll.flatMap (fun r => Code.encode (Value := ℕ) r) = _
    simp only [henc1, flatMap_eq_flatten_map, List.singleton_append]
  have henc3 : ∀ lll : List (List (List ℕ)),
      Code.encode (Value := ℕ) lll =
        lll.length :: (lll.map fun t => t.length :: (t.map fun r => r.length :: r).flatten).flatten := fun lll => by
    change [lll.length] ++ lll.flatMap (fun t => Code.encode (Value := ℕ) t) = _
    simp only [henc2, flatMap_eq_flatten_map, List.singleton_append]
  rw [henc3]
  unfold KCommodityPairData.sections KCommodityPairData.toMultiflow KMultiflowData.sections
  simp [List.map_ofFn, Function.comp_def, List.append_assoc]

theorem code_pairSections_length (d : KCommodityPairData) :
    (Code.encode (Value := ℕ) d.sections).length = 11 + 4 * d.m + 5 * d.k := by
  rw [code_pairSections]
  have h1 : (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]).flatten.length = 4 * d.m := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]) = fun _ => 4 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.m => 4) = List.replicate d.m 4 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  have h2 : (List.ofFn fun i : Fin d.k => [2, (d.src i).val, (d.sink i).val]).flatten.length = 3 * d.k := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun i : Fin d.k => [2, (d.src i).val, (d.sink i).val]) = fun _ => 3 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.k => 3) = List.replicate d.k 3 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  have h3 : (List.ofFn fun i : Fin d.k => [1, d.demand i]).flatten.length = 2 * d.k := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun i : Fin d.k => [1, d.demand i]) = fun _ => 2 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.k => 2) = List.replicate d.k 2 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  simp [h1, h2, h3]; omega

theorem code_multiSections (d : KMultiflowData) :
    Code.encode (Value := ℕ) d.sections =
      [3, 1, 5, d.n, d.m, d.k, d.U, d.eps, d.m] ++
      (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]).flatten ++
      [d.k] ++ (List.ofFn fun i : Fin d.k => [2, (d.src i).val, (d.sink i).val]).flatten := by
  have henc1 : ∀ l : List ℕ, Code.encode (Value := ℕ) l = l.length :: l := code_list_nat
  have henc2 : ∀ ll : List (List ℕ),
      Code.encode (Value := ℕ) ll = ll.length :: (ll.map fun r => r.length :: r).flatten := fun ll => by
    change [ll.length] ++ ll.flatMap (fun r => Code.encode (Value := ℕ) r) = _
    simp only [henc1, flatMap_eq_flatten_map, List.singleton_append]
  have henc3 : ∀ lll : List (List (List ℕ)),
      Code.encode (Value := ℕ) lll =
        lll.length :: (lll.map fun t => t.length :: (t.map fun r => r.length :: r).flatten).flatten := fun lll => by
    change [lll.length] ++ lll.flatMap (fun t => Code.encode (Value := ℕ) t) = _
    simp only [henc2, flatMap_eq_flatten_map, List.singleton_append]
  rw [henc3]; unfold KMultiflowData.sections
  simp [List.map_ofFn, Function.comp_def, List.append_assoc]

theorem code_multiSections_length (d : KMultiflowData) :
    (Code.encode (Value := ℕ) d.sections).length = 10 + 4 * d.m + 3 * d.k := by
  rw [code_multiSections]
  have h1 : (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]).flatten.length = 4 * d.m := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]) = fun _ => 4 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.m => 4) = List.replicate d.m 4 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  have h2 : (List.ofFn fun i : Fin d.k => [2, (d.src i).val, (d.sink i).val]).flatten.length = 3 * d.k := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun i : Fin d.k => [2, (d.src i).val, (d.sink i).val]) = fun _ => 3 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.k => 3) = List.replicate d.k 3 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  simp [h1, h2]; omega

theorem code_commSections (d : KCommodityData) :
    Code.encode (Value := ℕ) d.sections =
      [2 + 2 * d.k, 1, 5, d.n, d.m, d.k, d.U, d.eps, d.m] ++
      (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]).flatten ++
      (List.ofFn fun i : Fin d.k =>
        d.n :: (List.ofFn fun v : Fin d.n => [2] ++ NetData.signed (d.demand i v)).flatten).flatten ++
      (List.ofFn fun i : Fin d.k =>
        d.m :: (List.ofFn fun e : Fin d.m => [2] ++ NetData.signed (d.start i e)).flatten).flatten := by
  have henc1 : ∀ l : List ℕ, Code.encode (Value := ℕ) l = l.length :: l := code_list_nat
  have henc2 : ∀ ll : List (List ℕ),
      Code.encode (Value := ℕ) ll = ll.length :: (ll.map fun r => r.length :: r).flatten := fun ll => by
    change [ll.length] ++ ll.flatMap (fun r => Code.encode (Value := ℕ) r) = _
    simp only [henc1, flatMap_eq_flatten_map, List.singleton_append]
  have henc3 : ∀ lll : List (List (List ℕ)),
      Code.encode (Value := ℕ) lll =
        lll.length :: (lll.map fun t => t.length :: (t.map fun r => r.length :: r).flatten).flatten := fun lll => by
    change [lll.length] ++ lll.flatMap (fun t => Code.encode (Value := ℕ) t) = _
    simp only [henc2, flatMap_eq_flatten_map, List.singleton_append]
  rw [henc3]; unfold KCommodityData.sections
  have h2 : ∀ j : ℤ, (NetData.signed j).length = 2 := fun _ => rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
    List.length_append, List.length_ofFn, List.map_cons, List.map_append, List.map_ofFn,
    List.flatten_cons, List.flatten_append, Function.comp_def, h2, List.length_nil]
  have h2k : d.k + d.k + 1 + 1 = 2 + 2 * d.k := by omega
  rw [h2k]
  simp

theorem code_commSections_length (d : KCommodityData) :
    (Code.encode (Value := ℕ) d.sections).length = 9 + 4 * d.m + 2 * d.k + 3 * d.k * d.n + 3 * d.k * d.m := by
  rw [code_commSections]
  have h1 : (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]).flatten.length = 4 * d.m := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cap e]) = fun _ => 4 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.m => 4) = List.replicate d.m 4 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  have h2 : (List.ofFn fun i : Fin d.k =>
      d.n :: (List.ofFn fun v : Fin d.n => [2] ++ NetData.signed (d.demand i v)).flatten).flatten.length =
      d.k * (1 + 3 * d.n) := by
    rw [List.length_flatten, List.map_ofFn]
    have hrow : ∀ i : Fin d.k,
        (d.n :: (List.ofFn fun v : Fin d.n => [2] ++ NetData.signed (d.demand i v)).flatten).length = 1 + 3 * d.n := by
      intro i; simp only [List.length_cons, List.length_flatten, List.map_ofFn]
      have hc : (List.length ∘ fun v : Fin d.n => [2] ++ NetData.signed (d.demand i v)) = fun _ => 3 := by
        funext _; simp [NetData.signed]
      have hr : (List.ofFn fun _ : Fin d.n => 3) = List.replicate d.n 3 := by
        apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
      rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
    have hc : (List.length ∘ fun i : Fin d.k =>
        d.n :: (List.ofFn fun v : Fin d.n => [2] ++ NetData.signed (d.demand i v)).flatten) = fun _ => 1 + 3 * d.n := by
      funext i; exact hrow i
    have hr : (List.ofFn fun _ : Fin d.k => 1 + 3 * d.n) = List.replicate d.k (1 + 3 * d.n) := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]
  have h3 : (List.ofFn fun i : Fin d.k =>
      d.m :: (List.ofFn fun e : Fin d.m => [2] ++ NetData.signed (d.start i e)).flatten).flatten.length =
      d.k * (1 + 3 * d.m) := by
    rw [List.length_flatten, List.map_ofFn]
    have hrow : ∀ i : Fin d.k,
        (d.m :: (List.ofFn fun e : Fin d.m => [2] ++ NetData.signed (d.start i e)).flatten).length = 1 + 3 * d.m := by
      intro i; simp only [List.length_cons, List.length_flatten, List.map_ofFn]
      have hc : (List.length ∘ fun e : Fin d.m => [2] ++ NetData.signed (d.start i e)) = fun _ => 3 := by
        funext _; simp [NetData.signed]
      have hr : (List.ofFn fun _ : Fin d.m => 3) = List.replicate d.m 3 := by
        apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
      rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
    have hc : (List.length ∘ fun i : Fin d.k =>
        d.m :: (List.ofFn fun e : Fin d.m => [2] ++ NetData.signed (d.start i e)).flatten) = fun _ => 1 + 3 * d.m := by
      funext i; exact hrow i
    have hr : (List.ofFn fun _ : Fin d.k => 1 + 3 * d.m) = List.replicate d.k (1 + 3 * d.m) := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]
  simp only [List.length_append, List.length_cons, List.length_nil, h1, h2, h3]
  ring

theorem signed_of_int_mul (z : ℤ) (U : ℕ) (hU : 0 < U) :
    NetData.signed (z * (U : ℤ)) =
      if z < 0 then [0, z.natAbs * U] else [z.natAbs * U, 0] := by
  unfold NetData.signed
  by_cases hz : z < 0
  · have hlt : z * (U : ℤ) < 0 := mul_neg_of_neg_of_pos hz (by exact_mod_cast hU)
    rw [if_pos hz]
    simp only [List.cons.injEq, and_true]
    constructor
    · exact Int.toNat_of_nonpos (le_of_lt hlt)
    · have h1 : -(z * (U : ℤ)) = (-z) * (U : ℤ) := by ring
      have h2 : (-z).toNat = z.natAbs := by omega
      rw [h1, Int.toNat_mul (by omega) (by omega), h2]; simp
  · have hge : 0 ≤ z * (U : ℤ) := mul_nonneg (by omega) (by omega)
    rw [if_neg hz]
    simp only [List.cons.injEq, and_true]
    constructor
    · have h2 : z.toNat = z.natAbs := by omega
      rw [Int.toNat_mul (by omega) (by omega), h2]; simp
    · exact Int.toNat_of_nonpos (by omega)

/-! ## 3. Metadata-padding solver wrapper (`wrapPadMetaProg` / `Certificate.wrapPadMeta`) -/

/-- Number of padding zeros appended to a 4-word valid metadata header `[1, k, m, maxVal]`. -/
def padMetaLen : List ℕ → ℕ
  | [1, k, m, maxVal] => (k + 1) * (m + 1) * (Nat.log 2 maxVal + 1)
  | _ => 0

/-- Padded metadata forwarded by `wrapPadMetaProg` into the rational post-codec. -/
def padMeta (md : List ℕ) : List ℕ :=
  md ++ List.replicate (padMetaLen md) 0

/-- Log term in `padMetaBudget`. -/
def padMetaLog : List ℕ → ℕ
  | [1, _, _, mv] => Nat.log 2 mv
  | _ => 0

/-- Extra step budget charged for padding metadata in `wrapPadMetaProg`. -/
def padMetaBudget (md : List ℕ) : ℕ :=
  4 * md.length + 4 * padMetaLen md + 3 * padMetaLog md + 40

private def clearVars9 : Stmt :=
  .seq (.setVar 0 (.lit 0))
    (.seq (.setVar 1 (.lit 0))
      (.seq (.setVar 2 (.lit 0))
        (.seq (.setVar 3 (.lit 0))
          (.seq (.setVar 4 (.lit 0))
            (.seq (.setVar 5 (.lit 0))
              (.seq (.setVar 6 (.lit 0))
                (.seq (.setVar 7 (.lit 0))
                  (.setVar 8 (.lit 0)))))))))

private def wrapPadMetaStmt : Stmt :=
  .seq (.readIn 0)
    (.seq (.ifThenElse (.bin .eq (.var 0) (.lit 4))
        (.seq (.readIn 1)
          (.seq (.readIn 2)
            (.seq (.readIn 3)
              (.seq (.readIn 4)
                (.ifThenElse (.bin .eq (.var 1) (.lit 1))
                  (.seq (computeLog2 4 5 6)
                    (.seq (.setVar 7 (.bin .mul (.bin .mul (.bin .add (.var 2) (.lit 1))
                        (.bin .add (.var 3) (.lit 1))) (.bin .add (.var 5) (.lit 1))))
                      (.seq (.writeOut (.bin .add (.lit 4) (.var 7)))
                        (.seq (.writeOut (.var 1))
                          (.seq (.writeOut (.var 2))
                            (.seq (.writeOut (.var 3))
                              (.seq (.writeOut (.var 4))
                                (.seq (.setVar 8 (.lit 0))
                                  (.whileLoop (.bin .less (.var 8) (.var 7))
                                    (.seq (.writeOut (.lit 0))
                                      (.setVar 8 (.bin .add (.var 8) (.lit 1)))))))))))))
                  (.seq (.writeOut (.lit 4))
                    (.seq (.writeOut (.var 1))
                      (.seq (.writeOut (.var 2))
                        (.seq (.writeOut (.var 3))
                          (.writeOut (.var 4)))))))))))
        (.seq (.writeOut (.var 0))
          (.seq (.setVar 1 (.lit 0))
            (.whileLoop (.bin .less (.var 1) (.var 0))
              (.seq (.readIn 2)
                (.seq (.writeOut (.var 2))
                  (.setVar 1 (.bin .add (.var 1) (.lit 1)))))))))
      clearVars9)

private theorem wrapPadMetaStmt_wf (procs : List Proc) : wrapPadMetaStmt.wfCalls procs := by
  simp [wrapPadMetaStmt, clearVars9, computeLog2, Stmt.wfCalls]

private theorem wrapPadMetaStmt_maxVar : wrapPadMetaStmt.maxVar = 9 := by
  decide

private theorem clearVars9_exec {procs : List Proc} {W : ℕ} (hW : 1 < W)
    (env : Env) (rest out : List ℕ) (hother : ∀ z : ℕ, 9 ≤ z → env z = 0) :
    Exec procs W clearVars9 ⟨env, [], rest, out⟩ ⟨Env.empty, [], rest, out⟩ 9 := by
  have h0W : 0 < W := by omega
  let e0 := env.set 0 0
  let e1 := e0.set 1 0
  let e2 := e1.set 2 0
  let e3 := e2.set 3 0
  let e4 := e3.set 4 0
  let e5 := e4.set 5 0
  let e6 := e5.set 6 0
  let e7 := e6.set 7 0
  let e8 := e7.set 8 0
  have heq : e8 = Env.empty := by
    funext (z : ℕ)
    by_cases h8 : z = 8
    · subst h8; simp [e8, Env.empty]
    by_cases h7 : z = 7
    · subst h7; simp [e8, e7, Env.empty]
    by_cases h6 : z = 6
    · subst h6; simp [e8, e7, e6, Env.empty]
    by_cases h5 : z = 5
    · subst h5; simp [e8, e7, e6, e5, Env.empty]
    by_cases h4 : z = 4
    · subst h4; simp [e8, e7, e6, e5, e4, Env.empty]
    by_cases h3 : z = 3
    · subst h3; simp [e8, e7, e6, e5, e4, e3, Env.empty]
    by_cases h2 : z = 2
    · subst h2; simp [e8, e7, e6, e5, e4, e3, e2, Env.empty]
    by_cases h1 : z = 1
    · subst h1; simp [e8, e7, e6, e5, e4, e3, e2, e1, Env.empty]
    by_cases h0 : z = 0
    · subst h0; simp [e8, e7, e6, e5, e4, e3, e2, e1, e0, Env.empty]
    simp only [e8, e7, e6, e5, e4, e3, e2, e1, e0, Env.set_ne _ _ h8, Env.set_ne _ _ h7,
      Env.set_ne _ _ h6, Env.set_ne _ _ h5, Env.set_ne _ _ h4, Env.set_ne _ _ h3,
      Env.set_ne _ _ h2, Env.set_ne _ _ h1, Env.set_ne _ _ h0, Env.empty]
    exact hother z (by omega)
  have s0 : Exec procs W (.setVar 0 (.lit 0)) ⟨env, [], rest, out⟩ ⟨e0, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s1 : Exec procs W (.setVar 1 (.lit 0)) ⟨e0, [], rest, out⟩ ⟨e1, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s2 : Exec procs W (.setVar 2 (.lit 0)) ⟨e1, [], rest, out⟩ ⟨e2, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s3 : Exec procs W (.setVar 3 (.lit 0)) ⟨e2, [], rest, out⟩ ⟨e3, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s4 : Exec procs W (.setVar 4 (.lit 0)) ⟨e3, [], rest, out⟩ ⟨e4, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s5 : Exec procs W (.setVar 5 (.lit 0)) ⟨e4, [], rest, out⟩ ⟨e5, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s6 : Exec procs W (.setVar 6 (.lit 0)) ⟨e5, [], rest, out⟩ ⟨e6, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s7 : Exec procs W (.setVar 7 (.lit 0)) ⟨e6, [], rest, out⟩ ⟨e7, [], rest, out⟩ 1 := .setVar _ (by simp [evalExpr, h0W])
  have s8 : Exec procs W (.setVar 8 (.lit 0)) ⟨e7, [], rest, out⟩ ⟨Env.empty, [], rest, out⟩ 1 := by
    rw [← heq]; exact .setVar _ (by simp [evalExpr, h0W])
  exact .seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 s8)))))))

private theorem writeZeros_exec {procs : List Proc} {W : ℕ} (hW : 1 < W)
    {n : ℕ} {env : Env} {rest out : List ℕ}
    (hnW : n + 1 < W) (h7 : env 7 = n) (h8 : env 8 = 0) :
    ∃ env' k,
      Exec procs W (.whileLoop (.bin .less (.var 8) (.var 7))
        (.seq (.writeOut (.lit 0)) (.setVar 8 (.bin .add (.var 8) (.lit 1)))))
        ⟨env, [], rest, out⟩ ⟨env', [], rest, out ++ List.replicate n 0⟩ k ∧
      k = 3 * n + 1 ∧ (∀ z, z ≠ 8 → env' z = env z) := by
  have hgen : ∀ (i : ℕ) (ev : Env) (o : List ℕ), i ≤ n → ev 7 = n → ev 8 = i →
      ∃ ev' k,
        Exec procs W (.whileLoop (.bin .less (.var 8) (.var 7))
          (.seq (.writeOut (.lit 0)) (.setVar 8 (.bin .add (.var 8) (.lit 1)))))
          ⟨ev, [], rest, o⟩ ⟨ev', [], rest, o ++ List.replicate (n - i) 0⟩ k ∧
        k = 3 * (n - i) + 1 ∧ (∀ z, z ≠ 8 → ev' z = ev z) := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro ev o hi h7e h8e
      have hi' : i = n := by omega
      simp only [List.replicate_zero, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, h7e, h8e, hi', show n < W by omega, hW]),
        by simp, fun _ _ => rfl⟩
    | succ d ih =>
      intro ev o hi h7e h8e
      have hilt : i < n := by omega
      have hc : evalExpr W ev (.bin .less (.var 8) (.var 7)) = some 1 := by
        simp [evalExpr, evalBinOp, h7e, h8e, show i < W by omega, show n < W by omega, hW, hilt]
      have hw : Exec procs W (.writeOut (.lit 0)) ⟨ev, [], rest, o⟩ ⟨ev, [], rest, o ++ [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hi1 : Exec procs W (.setVar 8 (.bin .add (.var 8) (.lit 1)))
          ⟨ev, [], rest, o ++ [0]⟩ ⟨ev.set 8 (i + 1), [], rest, o ++ [0]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, h8e, show i < W by omega, hW, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) (ev.set 8 (i + 1)) (o ++ [0]) (by omega)
        (by simp [h7e]) (by simp)
      have ho : o ++ [0] ++ List.replicate d 0 = o ++ List.replicate (d + 1) 0 := by
        rw [List.append_assoc, List.replicate_succ]; rfl
      rw [ho] at hrec
      refine ⟨ev', 1 + (1 + 1) + k', .whileTrue hc (by decide) (.seq hw hi1) hrec, by omega,
        fun z hz => by rw [hpres z hz]; simp [Env.set_ne _ _ hz]⟩
  simpa using hgen 0 env out (Nat.zero_le _) h7 h8

private theorem wrapPadMetaStmt_exec {procs : List Proc} {W : ℕ}
    (md rest : List ℕ)
    (hW : 10 < W)
    (hlenW : md.length + 1 < W)
    (hvals : ∀ v ∈ md, v < W)
    (hpadW : 4 + padMetaLen md + 1 < W) :
    ∃ k, Exec procs W wrapPadMetaStmt
      ⟨Env.empty, [], md.length :: md ++ rest, []⟩
      ⟨Env.empty, [], rest, (padMeta md).length :: padMeta md⟩ k ∧
      k ≤ padMetaBudget md := by
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h4W : 4 < W := by omega
  let e0 := Env.empty.set 0 md.length
  have sr0 : Exec procs W (.readIn 0) ⟨Env.empty, [], md.length :: md ++ rest, []⟩
      ⟨e0, [], md ++ rest, []⟩ 1 := .readIn _ rfl (by omega)
  by_cases hlen4 : md.length = 4
  · rcases md with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hlen4
    have hv0 : v0 < W := hvals v0 (by simp)
    have hv1 : v1 < W := hvals v1 (by simp)
    have hv2 : v2 < W := hvals v2 (by simp)
    have hv3 : v3 < W := hvals v3 (by simp)
    have hc4 : evalExpr W e0 (.bin .eq (.var 0) (.lit 4)) = some 1 := by
      simp [evalExpr, evalBinOp, e0, h4W, h1W]
    let e1 := e0.set 1 v0
    let e2 := e1.set 2 v1
    let e3 := e2.set 3 v2
    let e4 := e3.set 4 v3
    have sr1 : Exec procs W (.readIn 1) ⟨e0, [], [v0, v1, v2, v3] ++ rest, []⟩ ⟨e1, [], [v1, v2, v3] ++ rest, []⟩ 1 := .readIn _ rfl hv0
    have sr2 : Exec procs W (.readIn 2) ⟨e1, [], [v1, v2, v3] ++ rest, []⟩ ⟨e2, [], [v2, v3] ++ rest, []⟩ 1 := .readIn _ rfl hv1
    have sr3 : Exec procs W (.readIn 3) ⟨e2, [], [v2, v3] ++ rest, []⟩ ⟨e3, [], [v3] ++ rest, []⟩ 1 := .readIn _ rfl hv2
    have sr4 : Exec procs W (.readIn 4) ⟨e3, [], [v3] ++ rest, []⟩ ⟨e4, [], rest, []⟩ 1 := .readIn _ rfl hv3
    by_cases hv01 : v0 = 1
    · subst hv01
      set pL := (v1 + 1) * (v2 + 1) * (Nat.log 2 v3 + 1)
      have hpL_eq : padMetaLen [1, v1, v2, v3] = pL := rfl
      have hc1 : evalExpr W e4 (.bin .eq (.var 1) (.lit 1)) = some 1 := by
        simp [evalExpr, evalBinOp, e4, e3, e2, e1, h1W]
      have hlogW : Nat.log 2 v3 + 1 < W := by
        have h1 : Nat.log 2 v3 + 1 ≤ pL := by
          dsimp only [pL]
          exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        rw [hpL_eq] at hpadW; omega
      obtain ⟨e5, kL, hLog, hkL, h5, hpresL⟩ := computeLog2_exec (procs := procs) (W := W)
        (xV := 4) (resV := 5) (curV := 6) (by decide) (x := v3) (st := ⟨e4, [], rest, []⟩)
        h2W (by simp [e4]) hv3 hlogW
      have he5_1 : e5 1 = 1 := by rw [hpresL 1 (by decide) (by decide)]; simp [e4, e3, e2, e1]
      have he5_2 : e5 2 = v1 := by rw [hpresL 2 (by decide) (by decide)]; simp [e4, e3, e2]
      have he5_3 : e5 3 = v2 := by rw [hpresL 3 (by decide) (by decide)]; simp [e4, e3]
      have he5_4 : e5 4 = v3 := by rw [hpresL 4 (by decide) (by decide)]; simp [e4]
      have hv11W : v1 + 1 < W := by
        have : v1 + 1 ≤ pL := by
          dsimp only [pL]
          exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        rw [hpL_eq] at hpadW; omega
      have hv21W : v2 + 1 < W := by
        have : v2 + 1 ≤ pL := by
          dsimp only [pL]
          exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        rw [hpL_eq] at hpadW; omega
      have hv12W : (v1 + 1) * (v2 + 1) < W := by
        have : (v1 + 1) * (v2 + 1) ≤ pL := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        rw [hpL_eq] at hpadW; omega
      have hpLW : pL < W := by rw [hpL_eq] at hpadW; omega
      let e6 := e5.set 7 pL
      have s7 : Exec procs W (.setVar 7 (.bin .mul (.bin .mul (.bin .add (.var 2) (.lit 1))
          (.bin .add (.var 3) (.lit 1))) (.bin .add (.var 5) (.lit 1))))
          ⟨e5, [], rest, []⟩ ⟨e6, [], rest, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, he5_2, he5_3, h5, hv1, hv2, h1W, hv11W, hv21W, hv12W,
          show Nat.log 2 v3 < W by omega, hlogW, hpLW, pL])
      have sw0 : Exec procs W (.writeOut (.bin .add (.lit 4) (.var 7)))
          ⟨e6, [], rest, []⟩ ⟨e6, [], rest, [4 + pL]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, evalBinOp, e6, h4W, hpLW, show 4 + pL < W by rw [hpL_eq] at hpadW; omega])
      have sw1 : Exec procs W (.writeOut (.var 1)) ⟨e6, [], rest, [4 + pL]⟩ ⟨e6, [], rest, [4 + pL, 1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e6, he5_1, h1W])
      have sw2 : Exec procs W (.writeOut (.var 2)) ⟨e6, [], rest, [4 + pL, 1]⟩ ⟨e6, [], rest, [4 + pL, 1, v1]⟩ 1 := by
        simpa [List.append_assoc] using Exec.writeOut (procs := procs) (W := W) ⟨e6, [], rest, [4 + pL, 1]⟩
          (by simp [evalExpr, e6, he5_2, hv1])
      have sw3 : Exec procs W (.writeOut (.var 3)) ⟨e6, [], rest, [4 + pL, 1, v1]⟩ ⟨e6, [], rest, [4 + pL, 1, v1, v2]⟩ 1 := by
        simpa [List.append_assoc] using Exec.writeOut (procs := procs) (W := W) ⟨e6, [], rest, [4 + pL, 1, v1]⟩
          (by simp [evalExpr, e6, he5_3, hv2])
      have sw4 : Exec procs W (.writeOut (.var 4)) ⟨e6, [], rest, [4 + pL, 1, v1, v2]⟩ ⟨e6, [], rest, [4 + pL, 1, v1, v2, v3]⟩ 1 := by
        simpa [List.append_assoc] using Exec.writeOut (procs := procs) (W := W) ⟨e6, [], rest, [4 + pL, 1, v1, v2]⟩
          (by simp [evalExpr, e6, he5_4, hv3])
      let e7 := e6.set 8 0
      have s8 : Exec procs W (.setVar 8 (.lit 0)) ⟨e6, [], rest, [4 + pL, 1, v1, v2, v3]⟩
          ⟨e7, [], rest, [4 + pL, 1, v1, v2, v3]⟩ 1 := .setVar _ (by simp [evalExpr, show 0 < W by omega])
      obtain ⟨e8, kZ, hZ, hkZ, hpresZ⟩ := writeZeros_exec (procs := procs) (W := W) h1W
        (n := pL) (env := e7) (rest := rest) (out := [4 + pL, 1, v1, v2, v3])
        (by rw [hpL_eq] at hpadW; omega) (by simp [e7, e6]) (by simp [e7])
      have hclr := clearVars9_exec (procs := procs) (W := W) h1W e8 rest
        ([4 + pL, 1, v1, v2, v3] ++ List.replicate pL 0) (fun z hz => by
          rw [hpresZ z (by intro h; simp [h] at hz)]
          simp only [e7, e6, Env.set_ne _ _ (by omega : z ≠ 8), Env.set_ne _ _ (by omega : z ≠ 7)]
          rw [hpresL z (by intro h; simp [h] at hz) (by intro h; simp [h] at hz)]
          simp [e4, e3, e2, e1, e0, Env.set_ne _ _ (by omega : z ≠ 4), Env.set_ne _ _ (by omega : z ≠ 3),
            Env.set_ne _ _ (by omega : z ≠ 2), Env.set_ne _ _ (by omega : z ≠ 1),
            Env.set_ne _ _ (by omega : z ≠ 0), Env.empty])
      have hout : [4 + pL, 1, v1, v2, v3] ++ List.replicate pL 0 =
          (padMeta [1, v1, v2, v3]).length :: padMeta [1, v1, v2, v3] := by
        simp only [padMeta, hpL_eq, List.length_cons, List.length_replicate,
          List.cons_append, List.nil_append, List.cons.injEq, and_true]
        omega
      rw [← hout]
      refine ⟨_, .seq sr0 (.seq (.ifTrue hc4 (by decide)
        (.seq sr1 (.seq sr2 (.seq sr3 (.seq sr4 (.ifTrue hc1 (by decide)
          (.seq hLog (.seq s7 (.seq sw0 (.seq sw1 (.seq sw2 (.seq sw3 (.seq sw4 (.seq s8 hZ)))))))))))))) hclr), ?_⟩
      simp only [padMetaBudget, padMetaLog, hpL_eq, List.length_cons, List.length_nil] at hkL hkZ ⊢
      omega
    · have hc1 : evalExpr W e4 (.bin .eq (.var 1) (.lit 1)) = some 0 := by
        simp [evalExpr, evalBinOp, e4, e3, e2, e1, hv0, h1W, hv01]
      have sw0 : Exec procs W (.writeOut (.lit 4)) ⟨e4, [], rest, []⟩ ⟨e4, [], rest, [4]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h4W])
      have sw1 : Exec procs W (.writeOut (.var 1)) ⟨e4, [], rest, [4]⟩ ⟨e4, [], rest, [4, v0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e4, e3, e2, e1, hv0])
      have sw2 : Exec procs W (.writeOut (.var 2)) ⟨e4, [], rest, [4, v0]⟩ ⟨e4, [], rest, [4, v0, v1]⟩ 1 := by
        simpa [List.append_assoc] using Exec.writeOut (procs := procs) (W := W) ⟨e4, [], rest, [4, v0]⟩
          (by simp [evalExpr, e4, e3, e2, hv1])
      have sw3 : Exec procs W (.writeOut (.var 3)) ⟨e4, [], rest, [4, v0, v1]⟩ ⟨e4, [], rest, [4, v0, v1, v2]⟩ 1 := by
        simpa [List.append_assoc] using Exec.writeOut (procs := procs) (W := W) ⟨e4, [], rest, [4, v0, v1]⟩
          (by simp [evalExpr, e4, e3, hv2])
      have sw4 : Exec procs W (.writeOut (.var 4)) ⟨e4, [], rest, [4, v0, v1, v2]⟩ ⟨e4, [], rest, [4, v0, v1, v2, v3]⟩ 1 := by
        simpa [List.append_assoc] using Exec.writeOut (procs := procs) (W := W) ⟨e4, [], rest, [4, v0, v1, v2]⟩
          (by simp [evalExpr, e4, hv3])
      have hclr := clearVars9_exec (procs := procs) (W := W) h1W e4 rest [4, v0, v1, v2, v3] (fun z hz => by
        simp [e4, e3, e2, e1, e0, Env.set_ne _ _ (by omega : z ≠ 4), Env.set_ne _ _ (by omega : z ≠ 3),
          Env.set_ne _ _ (by omega : z ≠ 2), Env.set_ne _ _ (by omega : z ≠ 1),
          Env.set_ne _ _ (by omega : z ≠ 0), Env.empty])
      have hp0 : padMetaLen [v0, v1, v2, v3] = 0 := by
        rcases v0 with _ | _ | _ <;> simp [padMetaLen] at hv01 ⊢
      have hout : [4, v0, v1, v2, v3] = (padMeta [v0, v1, v2, v3]).length :: padMeta [v0, v1, v2, v3] := by
        simp [padMeta, hp0]
      rw [← hout]
      refine ⟨_, .seq sr0 (.seq (.ifTrue hc4 (by decide)
        (.seq sr1 (.seq sr2 (.seq sr3 (.seq sr4 (.ifFalse hc1
          (.seq sw0 (.seq sw1 (.seq sw2 (.seq sw3 sw4)))))))))) hclr), ?_⟩
      simp only [padMetaBudget, hp0, List.length_cons, List.length_nil]
      omega
  · have hc4 : evalExpr W e0 (.bin .eq (.var 0) (.lit 4)) = some 0 := by
      simp [evalExpr, evalBinOp, e0, show md.length < W by omega, h4W, h1W, hlen4]
    have sw0 : Exec procs W (.writeOut (.var 0)) ⟨e0, [], md ++ rest, []⟩ ⟨e0, [], md ++ rest, [md.length]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, e0, show md.length < W by omega])
    let e1 := e0.set 1 0
    have s1 : Exec procs W (.setVar 1 (.lit 0)) ⟨e0, [], md ++ rest, [md.length]⟩
        ⟨e1, [], md ++ rest, [md.length]⟩ 1 := .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have hloop : ∀ (rem : List ℕ) (i : ℕ) (ev : Env) (out : List ℕ),
        ev 0 = md.length → ev 1 = i → i + rem.length = md.length → (∀ v ∈ rem, v < W) →
        ∃ ev' k,
          Exec procs W (.whileLoop (.bin .less (.var 1) (.var 0))
            (.seq (.readIn 2) (.seq (.writeOut (.var 2)) (.setVar 1 (.bin .add (.var 1) (.lit 1))))))
            ⟨ev, [], rem ++ rest, out⟩ ⟨ev', [], rest, out ++ rem⟩ k ∧
          k = 4 * rem.length + 1 ∧ (∀ z, z ≠ 1 → z ≠ 2 → ev' z = ev z) := by
      intro rem; induction rem with
      | nil =>
        intro i ev out h0 h1 hsum _
        have hi : i = md.length := by simp at hsum; omega
        simp only [List.nil_append, List.append_nil]
        refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, h0, h1, hi, show md.length < W by omega, h1W]),
          by simp, fun _ _ _ => rfl⟩
      | cons a rem' ih =>
        intro i ev out h0 h1 hsum hvr
        have hilt : i < md.length := by simp at hsum; omega
        have haW : a < W := hvr a List.mem_cons_self
        have hc : evalExpr W ev (.bin .less (.var 1) (.var 0)) = some 1 := by
          simp [evalExpr, evalBinOp, h0, h1, show i < W by omega, show md.length < W by omega, h1W, hilt]
        let ev1 := ev.set 2 a
        let ev2 := ev1.set 1 (i + 1)
        have hr : Exec procs W (.readIn 2) ⟨ev, [], (a :: rem') ++ rest, out⟩ ⟨ev1, [], rem' ++ rest, out⟩ 1 := .readIn _ rfl haW
        have hw : Exec procs W (.writeOut (.var 2)) ⟨ev1, [], rem' ++ rest, out⟩ ⟨ev1, [], rem' ++ rest, out ++ [a]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, ev1, haW])
        have hi1 : Exec procs W (.setVar 1 (.bin .add (.var 1) (.lit 1)))
            ⟨ev1, [], rem' ++ rest, out ++ [a]⟩ ⟨ev2, [], rem' ++ rest, out ++ [a]⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, ev1, h1, show i < W by omega, h1W, show i + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk', hpres⟩ := ih (i + 1) ev2 (out ++ [a])
          (by simp [ev2, ev1, h0]) (by simp [ev2]) (by simp at hsum; omega)
          (fun v hv => hvr v (List.mem_cons_of_mem _ hv))
        have ho : out ++ [a] ++ rem' = out ++ a :: rem' := by simp
        rw [ho] at hrec
        refine ⟨ev', 1 + (1 + (1 + 1)) + k', .whileTrue hc (by decide) (.seq hr (.seq hw hi1)) hrec,
          by simp [hk']; omega, fun z hz1 hz2 => by rw [hpres z hz1 hz2]; simp [ev2, ev1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]⟩
    obtain ⟨ev', kL, hL, hkL, hpresL⟩ := hloop md 0 e1 [md.length] (by simp [e1, e0]) (by simp [e1]) (by omega) hvals
    have hp0 : padMetaLen md = 0 := by
      rcases md with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp [padMetaLen] at hlen4 ⊢
    have hclr := clearVars9_exec (procs := procs) (W := W) h1W ev' rest ([md.length] ++ md) (fun z hz => by
      rw [hpresL z (by intro h; simp [h] at hz) (by intro h; simp [h] at hz)]
      simp [e1, e0, Env.set_ne _ _ (by omega : z ≠ 1), Env.set_ne _ _ (by omega : z ≠ 0), Env.empty])
    have hout : [md.length] ++ md = (padMeta md).length :: padMeta md := by simp [padMeta, hp0]
    rw [← hout]
    refine ⟨_, .seq sr0 (.seq (.ifFalse hc4 (.seq sw0 (.seq s1 hL))) hclr), ?_⟩
    unfold padMetaBudget; omega

/-- Wrap `pSol` so it forwards `md` with padding zeros on valid 4-word headers `[1, k, m, maxVal]`
before running `pSol.main` with a clean `Env.empty`. -/
def wrapPadMetaProg (pSol : Prog) : Prog where
  procs := pSol.procs
  mainLocals := max 9 pSol.mainLocals
  main := .seq wrapPadMetaStmt pSol.main

theorem wrapPadMetaProg_wf {pSol : Prog} (hwf : pSol.wf) : (wrapPadMetaProg pSol).wf := by
  refine ⟨?_, ⟨wrapPadMetaStmt_wf pSol.procs, hwf.2.1⟩, hwf.2.2⟩
  change max wrapPadMetaStmt.maxVar pSol.main.maxVar ≤ max 9 pSol.mainLocals
  rw [wrapPadMetaStmt_maxVar]
  exact max_le_max_left 9 hwf.1

private theorem padMeta_bounds (md : List ℕ) (B : ℕ)
    (hlen : md.length ≤ B) (hvals : ∀ v ∈ md, v ≤ B) :
    padMetaLen md ≤ (B + 2) ^ 3 ∧ padMetaBudget md ≤ 12 * (B + 2) ^ 3 + 40 := by
  have hpow3 : B + 2 ≤ (B + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < B + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  have hpad : padMetaLen md ≤ (B + 2) ^ 3 ∧ padMetaLog md ≤ B + 2 := by
    match md with
    | [1, v1, v2, v3] =>
      dsimp only [padMetaLen, padMetaLog]
      have h1 : v1 + 1 ≤ B + 2 := by have := hvals v1 (by simp); omega
      have h2 : v2 + 1 ≤ B + 2 := by have := hvals v2 (by simp); omega
      have h3l : Nat.log 2 v3 ≤ B + 2 := by have := Nat.log_le_self 2 v3; have := hvals v3 (by simp); omega
      have h3 : Nat.log 2 v3 + 1 ≤ B + 2 := by have := Nat.log_le_self 2 v3; have := hvals v3 (by simp); omega
      refine ⟨?_, h3l⟩
      calc (v1 + 1) * (v2 + 1) * (Nat.log 2 v3 + 1) ≤ (B + 2) * (B + 2) * (B + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = (B + 2) ^ 3 := by ring
    | [] => simp [padMetaLen, padMetaLog]
    | [_] => simp [padMetaLen, padMetaLog]
    | [_, _] => simp [padMetaLen, padMetaLog]
    | [_, _, _] => simp [padMetaLen, padMetaLog]
    | [0, _, _, _] => simp [padMetaLen, padMetaLog]
    | [_ + 2, _, _, _] => simp [padMetaLen, padMetaLog]
    | _ :: _ :: _ :: _ :: _ :: _ => simp [padMetaLen, padMetaLog]
  exact ⟨hpad.1, by unfold padMetaBudget; omega⟩

/-- Wrap any `Certificate pSol` on `InnerIn × List ℕ → InnerOut` into a `Certificate` on
`(List ℕ × InnerIn) × List ℕ → List ℕ × InnerOut` that forwards `padMeta md`. -/
theorem Certificate.wrapPadMeta {InnerIn InnerOut : Type}
    [Code InnerIn ℕ] [Code InnerOut ℕ]
    {pSol : Prog} {fSol : InnerIn × List ℕ → InnerOut} {solBudget : InnerIn × List ℕ → ℕ}
    (cert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget) :
    Certificate (wrapPadMetaProg pSol)
      ⟨fun (z : (List ℕ × InnerIn) × List ℕ) y => y = (padMeta z.1.1, fSol (z.1.2, z.2))⟩
      (fun z => solBudget (z.1.2, z.2) + padMetaBudget z.1.1) := by
  obtain ⟨W, T, factor, hW1, ⟨Cs, ds, hPoly⟩, hReal, hTle⟩ := cert.proof
  refine ⟨wrapPadMetaProg_wf cert.formed, ?_⟩
  let W' : (List ℕ × InnerIn) × List ℕ → ℕ :=
    fun z => max (W (z.1.2, z.2)) ((inputMetric z + 2) ^ 4 + 20)
  let T' : (List ℕ × InnerIn) × List ℕ → ℕ :=
    fun z => T (z.1.2, z.2) + padMetaBudget z.1.1
  have hmd_bound : ∀ z : (List ℕ × InnerIn) × List ℕ,
      z.1.1.length ≤ inputMetric z ∧
      (∀ v ∈ z.1.1, v ≤ inputMetric z) ∧
      padMetaLen z.1.1 ≤ (inputMetric z + 2) ^ 3 ∧
      padMetaBudget z.1.1 ≤ 12 * (inputMetric z + 2) ^ 3 + 40 := by
    intro ⟨⟨md, inner⟩, bits⟩
    have henc : Code.encode (Value := ℕ) ((md, inner), bits) =
        md.length :: md ++ Code.encode (Value := ℕ) (inner, bits) := by
      change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++
        Code.encode (Value := ℕ) bits = _
      rw [code_list_nat, List.append_assoc, List.cons_append]; rfl
    have hlen : md.length ≤ inputMetric ((md, inner), bits) := by
      have h1 := length_le_inputMetric ((md, inner), bits)
      rw [henc] at h1; simp only [List.length_cons, List.length_append] at h1; omega
    have hvals : ∀ v ∈ md, v ≤ inputMetric ((md, inner), bits) := fun v hv => by
      apply le_inputMetric ((md, inner), bits)
      rw [henc]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
    obtain ⟨hpad, hbud⟩ := padMeta_bounds md (inputMetric ((md, inner), bits)) hlen hvals
    exact ⟨hlen, hvals, hpad, hbud⟩
  refine ⟨W', T', max factor 1, fun z => le_trans (by omega) (le_max_right _ _), ?_, ?_, ?_⟩
  · -- Polynomial bound on `W' z + T' z`
    have hmet_sub : ∀ z : (List ℕ × InnerIn) × List ℕ, inputMetric (z.1.2, z.2) ≤ inputMetric z := by
      intro ⟨⟨md, inner⟩, bits⟩
      have henc : Code.encode (Value := ℕ) ((md, inner), bits) =
          Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) (inner, bits) := by
        change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++
          Code.encode (Value := ℕ) bits = _
        exact List.append_assoc _ _ _
      refine inputMetric_le_of_bounds (inner, bits) ?_ ?_
      · have h1 := length_le_inputMetric ((md, inner), bits); rw [henc, List.length_append] at h1; omega
      · intro v hv; apply le_inputMetric ((md, inner), bits); rw [henc]; exact List.mem_append_right _ hv
    refine ⟨Cs + 80, max ds 4, fun z => ?_⟩
    have hp := hPoly (z.1.2, z.2)
    have hm := hmet_sub z
    obtain ⟨_, _, _, hbud⟩ := hmd_bound z
    have hpow1 : (inputMetric (z.1.2, z.2) + 2) ^ ds ≤ (inputMetric z + 2) ^ max ds 4 :=
      (Nat.pow_le_pow_left (by omega) ds).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hpow4 : (inputMetric z + 2) ^ 4 ≤ (inputMetric z + 2) ^ max ds 4 :=
      Nat.pow_le_pow_right (by omega) (le_max_right ds 4)
    have hpow3 : (inputMetric z + 2) ^ 3 ≤ (inputMetric z + 2) ^ max ds 4 :=
      (Nat.pow_le_pow_right (by omega) (show 3 ≤ 4 by decide)).trans hpow4
    have h1p : 1 ≤ (inputMetric z + 2) ^ max ds 4 := Nat.pow_pos (by omega)
    have hWT : W (z.1.2, z.2) + T (z.1.2, z.2) ≤ Cs * (inputMetric z + 2) ^ max ds 4 :=
      hp.trans (Nat.mul_le_mul_left Cs hpow1)
    have hW'le : W' z ≤ W (z.1.2, z.2) + ((inputMetric z + 2) ^ 4 + 20) := by dsimp only [W']; omega
    have hdist : (Cs + 80) * (inputMetric z + 2) ^ max ds 4 =
        Cs * (inputMetric z + 2) ^ max ds 4 + 80 * (inputMetric z + 2) ^ max ds 4 := by ring
    dsimp only [T']
    omega
  · -- Realizes
    intro ⟨⟨md, inner⟩, bits⟩
    obtain ⟨y, st, k, hex, hk, hin, hout, rfl⟩ := hReal (inner, bits)
    obtain ⟨hlen, hvals, hpad, _⟩ := hmd_bound ((md, inner), bits)
    dsimp only at hlen hvals hpad
    have hW_ge : W (inner, bits) ≤ W' ((md, inner), bits) := le_max_left _ _
    have hW_pow : (inputMetric ((md, inner), bits) + 2) ^ 4 + 20 ≤ W' ((md, inner), bits) := le_max_right _ _
    have hpow34 : (inputMetric ((md, inner), bits) + 2) ^ 3 ≤ (inputMetric ((md, inner), bits) + 2) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have hpow14 : inputMetric ((md, inner), bits) + 2 ≤ (inputMetric ((md, inner), bits) + 2) ^ 4 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric ((md, inner), bits) + 2 by omega) (show 1 ≤ 4 by decide)
      simpa only [pow_one] using this
    have henc_in : Code.encode (Value := ℕ) ((md, inner), bits) =
        md.length :: md ++ Code.encode (Value := ℕ) (inner, bits) := by
      change (Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) inner) ++
        Code.encode (Value := ℕ) bits = _
      rw [code_list_nat, List.append_assoc, List.cons_append]; rfl
    obtain ⟨kMeta, hMeta, hkMeta⟩ := wrapPadMetaStmt_exec (procs := pSol.procs)
      (W := W' ((md, inner), bits)) md (Code.encode (Value := ℕ) (inner, bits))
      (by omega) (by omega) (fun v hv => by have := hvals v hv; omega) (by omega)
    have hexW : Exec pSol.procs (W' ((md, inner), bits)) pSol.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (inner, bits), []⟩ st k :=
      exec_mono_W hW_ge hex
    have hexPref := exec_outStream_append hexW ((padMeta md).length :: padMeta md)
    simp only [List.append_nil] at hexPref
    refine ⟨(padMeta md, fSol (inner, bits)),
      { st with outStream := (padMeta md).length :: padMeta md ++ st.outStream },
      kMeta + k, ?_, ?_, hin, ?_, rfl⟩
    · change Exec pSol.procs (W' ((md, inner), bits)) (.seq wrapPadMetaStmt pSol.main)
        ⟨Env.empty, [], Code.encode (Value := ℕ) ((md, inner), bits), []⟩ _ (kMeta + k)
      rw [henc_in]
      exact .seq hMeta hexPref
    · dsimp only [T']; omega
    · rw [hout]
      change (padMeta md).length :: padMeta md ++ Code.encode (Value := ℕ) (fSol (inner, bits)) =
        Code.encode (Value := ℕ) (padMeta md) ++ Code.encode (Value := ℕ) (fSol (inner, bits))
      rw [code_list_nat, List.cons_append]
  · -- Budget bound
    intro z
    have h1 := hTle (z.1.2, z.2)
    have hfac1 : factor ≤ max factor 1 := le_max_left _ _
    have hfac2 : 1 ≤ max factor 1 := le_max_right _ _
    dsimp only [T']
    calc T (z.1.2, z.2) + padMetaBudget z.1.1
        ≤ factor * solBudget (z.1.2, z.2) + 1 * padMetaBudget z.1.1 := by omega
      _ ≤ max factor 1 * solBudget (z.1.2, z.2) + max factor 1 * padMetaBudget z.1.1 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hfac1) (Nat.mul_le_mul_right _ hfac2)
      _ = max factor 1 * (solBudget (z.1.2, z.2) + padMetaBudget z.1.1) := by ring

/-! ## 4. Shared rational post-codecs: `postFlowProg` and `postPairProg` -/

/-- Decode a signed pair `(a, b)` into its nonnegative part `a - b : ℕ` (truncated subtraction). -/
def nonnegDiff (p : ℕ × ℕ) : ℕ := p.1 - p.2

/-- Semantic post-map for `kCommodityFlow` and `kMultiflow` (`meta = [valid, k, m, maxVal] ++ pad`). -/
def postFlowOut : List ℕ × InnerOut → Option MultiFlowOutput
  | (1 :: k :: m :: _ :: _, (flag, D, flows, _)) =>
      if flag = 1 ∧ 0 < D ∧ flows.length = k * m then
        some ⟨k, m, fun i e =>
          ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)⟩
      else none
  | _ => some ⟨0, 0, fun i => Fin.elim0 i⟩

/-- Semantic post-map for `kCommodityPairFlow` (`Output = Option MultiFlowOutput`):
- `none`: solver rejected (`flag = 0` or malformed);
- `some none`: certified infeasible (`flag = 1, D = 1, flows = []`);
- `some (some out)`: certified feasible flow (`flag = 1, 0 < m, 0 < D, flows.length = k * m`). -/
def postPairOut : List ℕ × InnerOut → Option (Option MultiFlowOutput)
  | (1 :: k :: m :: _ :: _, (flag, D, flows, _)) =>
      if flag = 1 ∧ 0 < m ∧ 0 < D ∧ flows.length = k * m then
        some (some ⟨k, m, fun i e =>
          ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)⟩)
      else if flag = 1 ∧ D = 1 ∧ flows.length = 0 then
        some none
      else none
  | _ => some none

-- Post-codec variable layout
private abbrev pMdLen : Var := 0
private abbrev pValid : Var := 1
private abbrev pK : Var := 2
private abbrev pM : Var := 3
private abbrev pMaxV : Var := 4
private abbrev pFlag : Var := 5
private abbrev pD : Var := 6
private abbrev pFLen : Var := 7
private abbrev pFLen2 : Var := 8
private abbrev pFlowA : Var := 9
private abbrev pPLen : Var := 10
private abbrev pPLen2 : Var := 11
private abbrev pIdx : Var := 12
private abbrev pTmp : Var := 13
private abbrev pI : Var := 14
private abbrev pE : Var := 15
private abbrev pPos : Var := 16
private abbrev pA : Var := 17
private abbrev pB : Var := 18
private abbrev pNum : Var := 19
private abbrev pG : Var := 20
private abbrev pGb : Var := 21
private abbrev pGr : Var := 22

private def postPrefix : Stmt :=
  .seq (.readIn pMdLen)
    (.seq (.readIn pValid)
      (.seq (.readIn pK)
        (.seq (.readIn pM)
          (.seq (.readIn pMaxV)
            (.seq (.setVar pMdLen (.bin .sub (.var pMdLen) (.lit 4)))
              (.seq (skipN pMdLen pIdx pTmp)
                (.seq (.readIn pFlag)
                  (.seq (.readIn pD)
                    (.seq (.readIn pFLen)
                      (.seq (.setVar pFLen2 (.bin .add (.var pFLen) (.var pFLen)))
                        (.seq (readArray pFlowA pFLen2 pIdx pTmp)
                          (.seq (.readIn pPLen)
                            (.seq (.setVar pPLen2 (.bin .add (.var pPLen) (.var pPLen)))
                              (skipN pPLen2 pIdx pTmp))))))))))))))

/-- Emit `Code.encode (⟨k, m, fun i e => (nonnegDiff flows[i*m+e] : ℚ) / D⟩ : MultiFlowOutput)`. -/
private def emitMultiFlowOutStmt : Stmt :=
  .seq (.writeOut (.var pK))
    (.seq (.writeOut (.var pM))
      (.seq (.writeOut (.var pK))
        (.seq (.setVar pI (.lit 0))
          (.seq (.setVar pPos (.lit 0))
            (.whileLoop (.bin .less (.var pI) (.var pK))
              (.seq (.writeOut (.var pM))
                (.seq (.setVar pE (.lit 0))
                  (.seq (.whileLoop (.bin .less (.var pE) (.var pM))
                    (.seq (.load pA (.var pFlowA) (.var pPos))
                      (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                        (.seq (.load pB (.var pFlowA) (.var pPos))
                          (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                            (.seq (.ifThenElse (.bin .le (.var pB) (.var pA))
                                (.setVar pNum (.bin .sub (.var pA) (.var pB)))
                                (.setVar pNum (.lit 0)))
                              (.seq (writeNatRat pNum pD pG pGb pGr)
                                (.setVar pE (.bin .add (.var pE) (.lit 1))))))))))
                    (.setVar pI (.bin .add (.var pI) (.lit 1)))))))))))

def postFlowProg : Prog where
  procs := []
  mainLocals := 23
  main := .seq postPrefix
    (.ifThenElse (.var pValid)
      (.ifThenElse (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .and (.bin .less (.lit 0) (.var pD))
            (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM)))))
        (.seq (.writeOut (.lit 1)) emitMultiFlowOutStmt)
        (.writeOut (.lit 0)))
      (.seq (.writeOut (.lit 1))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 0))
            (.writeOut (.lit 0))))))

def postPairProg : Prog where
  procs := []
  mainLocals := 23
  main := .seq postPrefix
    (.ifThenElse (.var pValid)
      (.ifThenElse (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .and (.bin .less (.lit 0) (.var pM))
            (.bin .and (.bin .less (.lit 0) (.var pD))
              (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM))))))
        (.seq (.writeOut (.lit 1)) (.seq (.writeOut (.lit 1)) emitMultiFlowOutStmt))
        (.ifThenElse (.bin .and (.bin .eq (.var pFlag) (.lit 1))
            (.bin .and (.bin .eq (.var pD) (.lit 1)) (.bin .eq (.var pFLen) (.lit 0))))
          (.seq (.writeOut (.lit 1)) (.writeOut (.lit 0)))
          (.writeOut (.lit 0))))
      (.seq (.writeOut (.lit 1)) (.writeOut (.lit 0))))

theorem postFlowProg_wf : postFlowProg.wf := by
  refine ⟨by decide, ?_, by simp [postFlowProg]⟩
  simp [postFlowProg, postPrefix, emitMultiFlowOutStmt, readArray_wf, skipN_wf, writeNatRat_wf, Stmt.wfCalls]

theorem postPairProg_wf : postPairProg.wf := by
  refine ⟨by decide, ?_, by simp [postPairProg]⟩
  simp [postPairProg, postPrefix, emitMultiFlowOutStmt, readArray_wf, skipN_wf, writeNatRat_wf, Stmt.wfCalls]

private theorem flat_pairs_length (l : List (ℕ × ℕ)) :
    (l.map fun p => [p.1, p.2]).flatten.length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem flat_pairs_getElem (l : List (ℕ × ℕ)) (idx : ℕ) (hidx : idx < l.length) :
    let fl := (l.map fun p => [p.1, p.2]).flatten
    fl[2 * idx]'(by rw [flat_pairs_length]; omega) = (l[idx]'hidx).1 ∧
    fl[2 * idx + 1]'(by rw [flat_pairs_length]; omega) = (l[idx]'hidx).2 := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    cases idx with
    | zero => simp
    | succ j =>
      have hj : j < t.length := by simpa using hidx
      have h := ih j hj
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega] using h

private theorem postPrefix_exec {W v k m mv : ℕ} (pad : List ℕ) (out : InnerOut)
    (hW : inputMetric ([v, k, m, mv] ++ pad, out) + 10 < W) :
    let (flag, D, flows, prices) := out
    let fFlat := (flows.map fun p => [p.1, p.2]).flatten
    let pFlat := (prices.map fun p => [p.1, p.2]).flatten
    ∃ env steps,
      Exec [] W postPrefix
        ⟨Env.empty, [], Code.encode (Value := ℕ) ([v, k, m, mv] ++ pad, out), []⟩
        ⟨env, [fFlat.toArray], [], []⟩ steps ∧
      steps = 3 * pad.length + 5 * fFlat.length + 3 * pFlat.length + 19 ∧
      env pValid = v ∧ env pK = k ∧ env pM = m ∧ env pFlag = flag ∧ env pD = D ∧
      env pFLen = flows.length ∧ env pFlowA = 0 := by
  rcases out with ⟨flag, D, flows, prices⟩
  set z : List ℕ × InnerOut := ([v, k, m, mv] ++ pad, (flag, D, flows, prices))
  let fFlat := (flows.map fun p => [p.1, p.2]).flatten
  let pFlat := (prices.map fun p => [p.1, p.2]).flatten
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length flows
  have hpLen : pFlat.length = 2 * prices.length := flat_pairs_length prices
  have hcz : Code.encode (Value := ℕ) z =
      [4 + pad.length, v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat := by
    change Code.encode (Value := ℕ) ([v, k, m, mv] ++ pad) ++ Code.encode (Value := ℕ) (flag, D, flows, prices) = _
    have hlen4 : ([v, k, m, mv] ++ pad).length = 4 + pad.length := by simp; omega
    rw [code_list_nat, hlen4, code_innerOut]; simp [fFlat, pFlat, List.append_assoc]
  have hlen_le : (Code.encode (Value := ℕ) z).length ≤ inputMetric z := length_le_inputMetric z
  have hlen_z : (Code.encode (Value := ℕ) z).length = pad.length + fFlat.length + pFlat.length + 9 := by
    rw [hcz]; simp; omega
  have hmem : ∀ w, w ∈ [4 + pad.length, v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat → w < W :=
    fun w hw => lt_of_le_of_lt (le_inputMetric z (hcz ▸ hw)) (by omega)
  let r1 := [v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r2 := [k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r3 := [m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r4 := [mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r4a := pad ++ ([flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat)
  let r5 := [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r6 := [D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r7 := [flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r8 := fFlat ++ ([prices.length] ++ pFlat)
  let r9 := [prices.length] ++ pFlat
  let e1 := Env.empty.set pMdLen (4 + pad.length)
  let e2 := e1.set pValid v
  let e3 := e2.set pK k
  let e4 := e3.set pM m
  let e4' := e4.set pMaxV mv
  let e4a := e4'.set pMdLen pad.length
  have s1 : Exec [] W (.readIn pMdLen) ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩ ⟨e1, [], r1, []⟩ 1 :=
    .readIn _ (by rw [hcz]; simp [r1]) (hmem _ (by simp))
  have s2 : Exec [] W (.readIn pValid) ⟨e1, [], r1, []⟩ ⟨e2, [], r2, []⟩ 1 := .readIn _ rfl (hmem _ (by simp))
  have s3 : Exec [] W (.readIn pK) ⟨e2, [], r2, []⟩ ⟨e3, [], r3, []⟩ 1 := .readIn _ rfl (hmem _ (by simp))
  have s4 : Exec [] W (.readIn pM) ⟨e3, [], r3, []⟩ ⟨e4, [], r4, []⟩ 1 := .readIn _ rfl (hmem _ (by simp))
  have s4' : Exec [] W (.readIn pMaxV) ⟨e4, [], r4, []⟩ ⟨e4', [], r4a, []⟩ 1 :=
    .readIn _ (by simp [r4, r4a, List.append_assoc]) (hmem _ (by simp))
  have s4a : Exec [] W (.setVar pMdLen (.bin .sub (.var pMdLen) (.lit 4))) ⟨e4', [], r4a, []⟩ ⟨e4a, [], r4a, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e4', e4, e3, e2, e1, show 4 + pad.length < W by omega,
      show 4 < W by omega, show 4 + pad.length - 4 = pad.length by omega])
  obtain ⟨e4b, k4b, s4b, hk4b, hpres4b⟩ := skipN_exec (procs := []) (W := W)
    (cntV := pMdLen) (idxV := pIdx) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (xs := pad) (rest := r5) (st := ⟨e4a, [], r4a, []⟩) (by omega)
    (by simp [e4a]) (by omega) rfl (fun w hw => hmem w (by simp [hw]))
  let e5 := e4b.set pFlag flag
  let e6 := e5.set pD D
  let e7 := e6.set pFLen flows.length
  let e8 := e7.set pFLen2 (flows.length + flows.length)
  have s5 : Exec [] W (.readIn pFlag) ⟨e4b, [], r5, []⟩ ⟨e5, [], r6, []⟩ 1 := .readIn _ rfl (hmem _ (by simp))
  have s6 : Exec [] W (.readIn pD) ⟨e5, [], r6, []⟩ ⟨e6, [], r7, []⟩ 1 := .readIn _ rfl (hmem _ (by simp))
  have s7 : Exec [] W (.readIn pFLen) ⟨e6, [], r7, []⟩ ⟨e7, [], r8, []⟩ 1 :=
    .readIn _ (by simp [r7, r8, List.append_assoc]) (hmem _ (by simp))
  have s8 : Exec [] W (.setVar pFLen2 (.bin .add (.var pFLen) (.var pFLen)))
      ⟨e7, [], r8, []⟩ ⟨e8, [], r8, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e7, show flows.length < W by omega,
      show flows.length + flows.length < W by omega])
  obtain ⟨e9, k9, s9, hk9, hfa9, hpres9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := pFlowA) (lenV := pFLen2) (idxV := pIdx) (tmpV := pTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := fFlat) (rest := r9) (st := ⟨e8, [], r8, []⟩) (by omega)
    (by simp [e8, hfLen]; omega) (by omega) (by simp; omega) rfl (fun w hw => hmem w (by simp [hw]))
  let e10 := e9.set pPLen prices.length
  let e11 := e10.set pPLen2 (prices.length + prices.length)
  have s10 : Exec [] W (.readIn pPLen) ⟨e9, [fFlat.toArray], r9, []⟩ ⟨e10, [fFlat.toArray], pFlat ++ [], []⟩ 1 :=
    .readIn _ (by simp [r9]) (hmem _ (by simp))
  have s11 : Exec [] W (.setVar pPLen2 (.bin .add (.var pPLen) (.var pPLen)))
      ⟨e10, [fFlat.toArray], pFlat ++ [], []⟩ ⟨e11, [fFlat.toArray], pFlat ++ [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e10, show prices.length < W by omega,
      show prices.length + prices.length < W by omega])
  obtain ⟨e12, k12, s12, hk12, hpres12⟩ := skipN_exec (procs := []) (W := W)
    (cntV := pPLen2) (idxV := pIdx) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (xs := pFlat) (rest := []) (st := ⟨e11, [fFlat.toArray], pFlat ++ [], []⟩) (by omega)
    (by simp [e11, hpLen]; omega) (by omega) rfl (fun w hw => hmem w (by simp [hw]))
  refine ⟨e12, _, .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s4' (.seq s4a (.seq s4b (.seq s5 (.seq s6 (.seq s7 (.seq s8
    (.seq s9 (.seq s10 (.seq s11 s12))))))))))))), by rw [hk4b, hk9, hk12]; dsimp only [fFlat, pFlat]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pValid ≠ pPLen2), Env.set_ne _ _ (by decide : pValid ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pValid ≠ pFLen2), Env.set_ne _ _ (by decide : pValid ≠ pFLen),
      Env.set_ne _ _ (by decide : pValid ≠ pD), Env.set_ne _ _ (by decide : pValid ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]; simp [e4a, e4', e4, e3, e2]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pK ≠ pPLen2), Env.set_ne _ _ (by decide : pK ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pK ≠ pFLen2), Env.set_ne _ _ (by decide : pK ≠ pFLen),
      Env.set_ne _ _ (by decide : pK ≠ pD), Env.set_ne _ _ (by decide : pK ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]; simp [e4a, e4', e4, e3]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pM ≠ pPLen2), Env.set_ne _ _ (by decide : pM ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pM ≠ pFLen2), Env.set_ne _ _ (by decide : pM ≠ pFLen),
      Env.set_ne _ _ (by decide : pM ≠ pD), Env.set_ne _ _ (by decide : pM ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]; simp [e4a, e4', e4]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pFlag ≠ pPLen2), Env.set_ne _ _ (by decide : pFlag ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]; simp [e8, e7, e6, e5]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pD ≠ pPLen2), Env.set_ne _ _ (by decide : pD ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]; simp [e8, e7, e6]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pFLen ≠ pPLen2), Env.set_ne _ _ (by decide : pFLen ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]; simp [e8, e7]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pFlowA ≠ pPLen2), Env.set_ne _ _ (by decide : pFlowA ≠ pPLen)]
    exact hfa9

private theorem emitMultiFlowOutStmt_exec {W k m D M : ℕ} (flows : List (ℕ × ℕ)) {env : Env} {pref : List ℕ}
    (hDpos : 0 < D) (hlen : flows.length = k * m)
    (hW : k + m + D + 2 * flows.length + 10 < W)
    (hD_le : D ≤ M)
    (hvals : ∀ p ∈ flows, p.1 < W ∧ p.2 < W ∧ p.1 ≤ M)
    (hK : env pK = k) (hM : env pM = m) (hD : env pD = D) (hFA : env pFlowA = 0) :
    let fFlat := (flows.map fun p => [p.1, p.2]).flatten
    ∃ env' steps,
      Exec [] W emitMultiFlowOutStmt ⟨env, [fFlat.toArray], [], pref⟩
        ⟨env', [fFlat.toArray], [],
          pref ++ Code.encode (Value := ℕ)
            (⟨k, m, fun (i : Fin k) (e : Fin m) =>
              ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)⟩ : MultiFlowOutput)⟩ steps ∧
      steps ≤ (16 * Nat.log 2 (2 * M + 2) + 30) * (k * m) + 5 * k + 10 := by
  intro fFlat
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length flows
  have h1W : 1 < W := by omega
  let hp := [fFlat.toArray]
  set perEdge := 16 * Nat.log 2 (2 * M + 2) + 30
  let innerLoop : Stmt :=
    .whileLoop (.bin .less (.var pE) (.var pM))
      (.seq (.load pA (.var pFlowA) (.var pPos))
        (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
          (.seq (.load pB (.var pFlowA) (.var pPos))
            (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
              (.seq (.ifThenElse (.bin .le (.var pB) (.var pA))
                  (.setVar pNum (.bin .sub (.var pA) (.var pB)))
                  (.setVar pNum (.lit 0)))
                (.seq (writeNatRat pNum pD pG pGb pGr)
                  (.setVar pE (.bin .add (.var pE) (.lit 1)))))))))
  have hInner : ∀ (i : ℕ) (hi : i < k) (j : ℕ) (ev : Env) (out : List ℕ),
      j ≤ m → ev pM = m → ev pD = D → ev pFlowA = 0 → ev pE = j → ev pPos = 2 * (i * m + j) →
      ∃ ev' steps,
        Exec [] W innerLoop ⟨ev, hp, [], out⟩
          ⟨ev', hp, [], out ++ ((List.ofFn fun e : Fin m =>
            Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop j).flatten⟩ steps ∧
        steps ≤ perEdge * (m - j) + 1 ∧
        ev' pPos = 2 * ((i + 1) * m) ∧
        (∀ z, z ≠ pE → z ≠ pPos → z ≠ pA → z ≠ pB → z ≠ pNum → z ≠ pG → z ≠ pGb → z ≠ pGr → ev' z = ev z) := by
    intro i hi j
    induction hrem : m - j generalizing j with
    | zero =>
      intro ev out hj hMe _ _ hEe hPose
      have hj' : j = m := by omega
      have hdrop : (List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop j = [] :=
        List.drop_eq_nil_iff.mpr (by simp [hj'])
      rw [hdrop, List.flatten_nil, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hMe, hEe, hj', show m < W by omega, h1W]),
        by simp, by rw [hPose, hj']; ring, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev out hj hMe hDe hFAe hEe hPose
      have hj_lt : j < m := by omega
      have hcond : evalExpr W ev (.bin .less (.var pE) (.var pM)) = some 1 := by
        simp [evalExpr, evalBinOp, hMe, hEe, show j < W by omega, show m < W by omega, h1W, hj_lt]
      have hidx_lt : i * m + j < flows.length := by
        rw [hlen]
        have : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
        have : (i + 1) * m = i * m + m := by ring
        omega
      have hg := flat_pairs_getElem flows (i * m + j) hidx_lt
      let p := flows[i * m + j]'hidx_lt
      have hpW := hvals p (List.getElem_mem hidx_lt)
      let e1 := ev.set pA p.1
      let e2 := e1.set pPos (2 * (i * m + j) + 1)
      let e3 := e2.set pB p.2
      let e4 := e3.set pPos (2 * (i * m + j) + 2)
      let e5 := e4.set pNum (p.1 - p.2)
      have t1 : Exec [] W (.load pA (.var pFlowA) (.var pPos)) ⟨ev, hp, [], out⟩ ⟨e1, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pA) (blkE := .var pFlowA) (idxE := .var pPos)
          (b := 0) (idx := 2 * (i * m + j)) (a := fFlat.toArray) ⟨ev, hp, [], out⟩
          (by simp [evalExpr, hFAe, show 0 < W by omega])
          (by simp [evalExpr, hPose, show 2 * (i * m + j) < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 2 * (i * m + j) < 2 * flows.length by omega)
          (by simp only [List.getElem_toArray]; dsimp only [fFlat]; rw [hg.1]; exact hpW.1)
        simpa [e1, fFlat, hg.1] using h
      have t2 : Exec [] W (.setVar pPos (.bin .add (.var pPos) (.lit 1))) ⟨e1, hp, [], out⟩ ⟨e2, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e1, hPose,
          show 2 * (i * m + j) < W by omega, h1W, show 2 * (i * m + j) + 1 < W by omega])
      have t3 : Exec [] W (.load pB (.var pFlowA) (.var pPos)) ⟨e2, hp, [], out⟩ ⟨e3, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pB) (blkE := .var pFlowA) (idxE := .var pPos)
          (b := 0) (idx := 2 * (i * m + j) + 1) (a := fFlat.toArray) ⟨e2, hp, [], out⟩
          (by simp [evalExpr, e2, e1, hFAe, show 0 < W by omega])
          (by simp [evalExpr, e2, show 2 * (i * m + j) + 1 < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 2 * (i * m + j) + 1 < 2 * flows.length by omega)
          (by simp only [List.getElem_toArray]; dsimp only [fFlat]; rw [hg.2]; exact hpW.2.1)
        simpa [e3, fFlat, hg.2] using h
      have t4 : Exec [] W (.setVar pPos (.bin .add (.var pPos) (.lit 1))) ⟨e3, hp, [], out⟩ ⟨e4, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e3, e2,
          show 2 * (i * m + j) + 1 < W by omega, h1W, show 2 * (i * m + j) + 1 + 1 = 2 * (i * m + j) + 2 by omega,
          show 2 * (i * m + j) + 2 < W by omega])
      have t5 : Exec [] W (.ifThenElse (.bin .le (.var pB) (.var pA))
          (.setVar pNum (.bin .sub (.var pA) (.var pB))) (.setVar pNum (.lit 0)))
          ⟨e4, hp, [], out⟩ ⟨e5, hp, [], out⟩ 2 := by
        by_cases hle : p.2 ≤ p.1
        · exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle, h1W]) (by decide)
            (.setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle]))
        · have hz : p.1 - p.2 = 0 := by omega
          have he5 : e5 = e4.set pNum 0 := by simp [e5, hz]
          rw [he5]
          exact .ifFalse (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle, h1W])
            (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
      obtain ⟨e6, kR, t6, hkR, hpresR⟩ := writeNatRat_exec (procs := []) (W := W)
        (numV := pNum) (dV := pD) (gV := pG) (bV := pGb) (rV := pGr)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (num := p.1 - p.2) (D := D) (st := ⟨e5, hp, [], out⟩)
        h1W hDpos (by simp [e5]) (by simp [e5, e4, e3, e2, e1, hDe]) (by omega) (by omega)
      have hlog_le : Nat.log 2 ((p.1 - p.2) + D + 2) ≤ Nat.log 2 (2 * M + 2) :=
        Nat.log_mono_right (by have := hpW.2.2; omega)
      let out' := out ++ Code.encode (Value := ℕ) (((p.1 - p.2 : ℕ) : ℚ) / (D : ℚ))
      let e7 := e6.set pE (j + 1)
      have he6_E : e6 pE = j := by
        rw [hpresR pE (by decide) (by decide) (by decide)]
        simp [e5, e4, e3, e2, e1, hEe]
      have t7 : Exec [] W (.setVar pE (.bin .add (.var pE) (.lit 1)))
          ⟨e6, hp, [], out'⟩ ⟨e7, hp, [], out'⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, he6_E, show j < W by omega, h1W, show j + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hPos', hpres'⟩ := ih (j + 1) (by omega) e7 out' (by omega)
        (by simp [e7, hpresR pM (by decide) (by decide) (by decide), e5, e4, e3, e2, e1, hMe])
        (by simp [e7, hpresR pD (by decide) (by decide) (by decide), e5, e4, e3, e2, e1, hDe])
        (by simp [e7, hpresR pFlowA (by decide) (by decide) (by decide), e5, e4, e3, e2, e1, hFAe])
        (by simp [e7])
        (by simp [e7, hpresR pPos (by decide) (by decide) (by decide), e5, e4]; omega)
      have hout : out' ++ ((List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop (j + 1)).flatten =
          out ++ ((List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop j).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)))
          (i := j) (by simp; omega)
        rw [hdr, List.flatten_cons]
        simp [out', nonnegDiff, List.getD, hidx_lt, p, List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 t7)))))) hrec,
        ?_, hPos', fun z h1' h2' h3' h4' h5' h6' h7' h8' => by
          rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8']
          simp only [e7, Env.set_ne _ _ h1']
          rw [hpresR z h6' h7' h8']
          simp [e5, e4, e3, e2, e1, Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5']⟩
      have hmul : perEdge * (d + 1) = perEdge * d + perEdge := by ring
      dsimp only [perEdge] at hmul hk' ⊢; omega
  let rows := List.ofFn fun i : Fin k => m :: (List.ofFn fun e : Fin m =>
    Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).flatten
  have hOuter : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ k → ev pK = k → ev pM = m → ev pD = D → ev pFlowA = 0 → ev pI = i → ev pPos = 2 * (i * m) →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var pI) (.var pK))
          (.seq (.writeOut (.var pM)) (.seq (.setVar pE (.lit 0))
            (.seq innerLoop (.setVar pI (.bin .add (.var pI) (.lit 1)))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (rows.drop i).flatten⟩ steps ∧
        steps ≤ (perEdge * m + 5) * (k - i) + 1 := by
    intro i
    induction hrem : k - i generalizing i with
    | zero =>
      intro ev out hi hKe _ _ _ hIe _
      have hi' : i = k := by omega
      have hd : rows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [rows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hKe, hIe, hi', show k < W by omega, h1W]), by simp⟩
    | succ d ih =>
      intro ev out hi hKe hMe hDe hFAe hIe hPose
      have hi_lt : i < k := by omega
      have hcond : evalExpr W ev (.bin .less (.var pI) (.var pK)) = some 1 := by
        simp [evalExpr, evalBinOp, hKe, hIe, show i < W by omega, show k < W by omega, h1W, hi_lt]
      have wM : Exec [] W (.writeOut (.var pM)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [m]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hMe, show m < W by omega])
      have sE : Exec [] W (.setVar pE (.lit 0)) ⟨ev, hp, [], out ++ [m]⟩ ⟨ev.set pE 0, hp, [], out ++ [m]⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      obtain ⟨ev1, k1, hIn, hk1, hPos1, hpres1⟩ := hInner i hi_lt 0 (ev.set pE 0) (out ++ [m]) (Nat.zero_le _)
        (by simp [hMe]) (by simp [hDe]) (by simp [hFAe]) (by simp) (by simp [hPose])
      simp only [List.drop_zero, Nat.sub_zero] at hIn hk1
      let rowI := (List.ofFn fun e : Fin m =>
        Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).flatten
      let ev2 := ev1.set pI (i + 1)
      have sI : Exec [] W (.setVar pI (.bin .add (.var pI) (.lit 1)))
          ⟨ev1, hp, [], out ++ [m] ++ rowI⟩ ⟨ev2, hp, [], out ++ [m] ++ rowI⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hpres1 pI (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hIe, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) ev2 (out ++ [m] ++ rowI) (by omega)
        (by simp [ev2, hpres1 pK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hKe])
        (by simp [ev2, hpres1 pM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMe])
        (by simp [ev2, hpres1 pD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hDe])
        (by simp [ev2, hpres1 pFlowA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hFAe])
        (by simp [ev2]) (by simp [ev2, hPos1])
      have hout : out ++ [m] ++ rowI ++ (rows.drop (i + 1)).flatten = out ++ (rows.drop i).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := rows) (i := i) (by simp [rows]; omega)
        rw [hdr, List.flatten_cons]; simp [rows, rowI, List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide) (.seq wM (.seq sE (.seq hIn sI))) hrec, ?_⟩
      have hmul : (perEdge * m + 5) * (d + 1) = (perEdge * m + 5) * d + (perEdge * m + 5) := by ring
      omega
  have hw1 : Exec [] W (.writeOut (.var pK)) ⟨env, hp, [], pref⟩ ⟨env, hp, [], pref ++ [k]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hK, show k < W by omega])
  have hw2 : Exec [] W (.writeOut (.var pM)) ⟨env, hp, [], pref ++ [k]⟩ ⟨env, hp, [], pref ++ [k, m]⟩ 1 := by
    simpa [List.append_assoc] using Exec.writeOut (procs := []) (W := W) ⟨env, hp, [], pref ++ [k]⟩
      (by simp [evalExpr, hM, show m < W by omega])
  have hw3 : Exec [] W (.writeOut (.var pK)) ⟨env, hp, [], pref ++ [k, m]⟩ ⟨env, hp, [], pref ++ [k, m, k]⟩ 1 := by
    simpa [List.append_assoc] using Exec.writeOut (procs := []) (W := W) ⟨env, hp, [], pref ++ [k, m]⟩
      (by simp [evalExpr, hK, show k < W by omega])
  let e1 := env.set pI 0
  let e2 := e1.set pPos 0
  have hs1 : Exec [] W (.setVar pI (.lit 0)) ⟨env, hp, [], pref ++ [k, m, k]⟩ ⟨e1, hp, [], pref ++ [k, m, k]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hs2 : Exec [] W (.setVar pPos (.lit 0)) ⟨e1, hp, [], pref ++ [k, m, k]⟩ ⟨e2, hp, [], pref ++ [k, m, k]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨ev', kO, hO, hkO⟩ := hOuter 0 e2 (pref ++ [k, m, k]) (Nat.zero_le _)
    (by simp [e2, e1, hK]) (by simp [e2, e1, hM]) (by simp [e2, e1, hD]) (by simp [e2, e1, hFA])
    (by simp [e2, e1]) (by simp [e2])
  simp only [List.drop_zero, Nat.sub_zero] at hO hkO
  have hout : pref ++ [k, m, k] ++ rows.flatten =
      pref ++ Code.encode (Value := ℕ) (⟨k, m, fun (i : Fin k) (e : Fin m) =>
        ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)⟩ : MultiFlowOutput) := by
    rw [code_multiFlowOutput]; simp [rows, List.append_assoc]
  rw [hout] at hO
  have hmul : (perEdge * m + 5) * k = perEdge * (k * m) + 5 * k := by ring
  refine ⟨ev', _, .seq hw1 (.seq hw2 (.seq hw3 (.seq hs1 (.seq hs2 hO)))), by omega⟩

theorem postFlowProg_exec (md : List ℕ) (out : InnerOut) {W Clog : ℕ}
    (hmd : ∃ v k m mv pad, md = [v, k, m, mv] ++ pad ∧ (v = 0 ∨ v = 1) ∧
      (v = 1 → (k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric (md, out) + 2) + 2) ≤ Clog * pad.length))
    (hW : (inputMetric (md, out) + 2) ^ 2 + 10 < W) :
    ∃ st steps,
      Exec postFlowProg.procs W postFlowProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (md, out), []⟩ st steps ∧
      steps ≤ (30 + 30 * Clog) * ((Code.encode (Value := ℕ) (md, out)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postFlowOut (md, out)) := by
  obtain ⟨v, k, m, mv, pad, rfl, hv01, hpadLog⟩ := hmd
  rcases out with ⟨flag, D, flows, prices⟩
  set z : List ℕ × InnerOut := ([v, k, m, mv] ++ pad, (flag, D, flows, prices))
  set fFlat := (flows.map fun p => [p.1, p.2]).flatten
  set pFlat := (prices.map fun p => [p.1, p.2]).flatten
  have hcz : Code.encode (Value := ℕ) z =
      [4 + pad.length, v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat := by
    change Code.encode (Value := ℕ) ([v, k, m, mv] ++ pad) ++ Code.encode (Value := ℕ) (flag, D, flows, prices) = _
    have hlen4 : ([v, k, m, mv] ++ pad).length = 4 + pad.length := by simp; omega
    rw [code_list_nat, hlen4, code_innerOut]; simp [fFlat, pFlat, List.append_assoc]
  have hlen_z : (Code.encode (Value := ℕ) z).length = pad.length + fFlat.length + pFlat.length + 9 := by
    rw [hcz]; simp; omega
  have hlen_le : (Code.encode (Value := ℕ) z).length ≤ inputMetric z := length_le_inputMetric z
  have hW_lin : inputMetric z + 10 < W := by
    have : inputMetric z + 2 ≤ (inputMetric z + 2) ^ 2 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric z + 2 by omega) (show 1 ≤ 2 by decide)
      simpa only [pow_one] using this
    omega
  have hmem : ∀ w, w ∈ [4 + pad.length, v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat →
      w ≤ inputMetric z := fun w hw => le_inputMetric z (hcz ▸ hw)
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length flows
  obtain ⟨env, kpre, hpre, hkpre, hV, hK, hM, hFl, hD, hFL, hFA⟩ :=
    postPrefix_exec (v := v) (k := k) (m := m) (mv := mv) pad (flag, D, flows, prices) hW_lin
  change kpre = 3 * pad.length + 5 * fFlat.length + 3 * pFlat.length + 19 at hkpre
  have h1W : 1 < W := by omega
  rcases hv01 with rfl | rfl
  · have hcond0 : evalExpr W env (.var pValid) = some 0 := by simp [evalExpr, hV, show 0 < W by omega]
    let hp := [fFlat.toArray]
    have w1 : Exec [] W (.writeOut (.lit 1)) ⟨env, hp, [], []⟩ ⟨env, hp, [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w2 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1]⟩ ⟨env, hp, [], [1, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have w3 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1, 0]⟩ ⟨env, hp, [], [1, 0, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have w4 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1, 0, 0]⟩ ⟨env, hp, [], [1, 0, 0, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hmul : (30 + 30 * Clog) * ((Code.encode (Value := ℕ) z).length + 1) =
        30 * ((Code.encode (Value := ℕ) z).length + 1) + 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := by ring
    refine ⟨_, _, .seq hpre (.ifFalse hcond0 (.seq w1 (.seq w2 (.seq w3 w4)))), by omega, rfl, ?_⟩
    dsimp only [z]; simp [postFlowOut, code_option_eq, code_multiFlowOutput_zero]
  · have hcond1 : evalExpr W env (.var pValid) = some 1 := by simp [evalExpr, hV, h1W]
    have hlogB := hpadLog rfl
    have hk_le := hmem k (by simp); have hm_le := hmem m (by simp)
    have hfl_le := hmem flag (by simp); have hD_le := hmem D (by simp)
    have hfL_le := hmem flows.length (by simp)
    have hkmW : k * m < W := by
      have : k * m ≤ (inputMetric z + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    by_cases hok : flag = 1 ∧ 0 < D ∧ flows.length = k * m
    · rcases hok with ⟨rfl, hDpos, hflen⟩
      have hcondOk : evalExpr W env (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .and (.bin .less (.lit 0) (.var pD))
            (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM))))) = some 1 := by
        simp [evalExpr, evalBinOp, hFl, hD, hFL, hK, hM, hDpos, hflen, h1W, hkmW,
          show 0 < W by omega, show D < W by omega, show k < W by omega, show m < W by omega]
      have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨env, [fFlat.toArray], [], []⟩
          ⟨env, [fFlat.toArray], [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
      have hW_emit : k + m + D + 2 * flows.length + 10 < W := by
        have : (inputMetric z + 2) ^ 2 = inputMetric z * inputMetric z + 4 * inputMetric z + 4 := by ring
        omega
      have hvals_f : ∀ p ∈ flows, p.1 < W ∧ p.2 < W ∧ p.1 ≤ inputMetric z := fun p hp => by
        have h1 : p.1 ∈ fFlat := by
          dsimp only [fFlat]; rw [List.mem_flatten]; exact ⟨[p.1, p.2], List.mem_map_of_mem hp, by simp⟩
        have h2 : p.2 ∈ fFlat := by
          dsimp only [fFlat]; rw [List.mem_flatten]; exact ⟨[p.1, p.2], List.mem_map_of_mem hp, by simp⟩
        have := hmem p.1 (by simp [h1]); have := hmem p.2 (by simp [h2]); omega
      obtain ⟨env', kE, hE, hkE⟩ := emitMultiFlowOutStmt_exec (M := inputMetric z) flows hDpos hflen
        hW_emit hD_le hvals_f hK hM hD hFA
      have hkm_le : k * m ≤ (k + 1) * (m + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ m)
      have hk_le' : k ≤ (k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2) :=
        (Nat.le_succ k).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      have hterm : (16 * Nat.log 2 (2 * inputMetric z + 2) + 30) * (k * m) ≤
          16 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by
        have : 16 * Nat.log 2 (2 * inputMetric z + 2) + 30 ≤ 16 * (Nat.log 2 (2 * inputMetric z + 2) + 2) := by omega
        calc (16 * Nat.log 2 (2 * inputMetric z + 2) + 30) * (k * m)
            ≤ (16 * (Nat.log 2 (2 * inputMetric z + 2) + 2)) * ((k + 1) * (m + 1)) :=
              Nat.mul_le_mul this hkm_le
          _ = 16 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by ring
      have hCpad : 21 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) ≤
          21 * Clog * pad.length := by
        calc 21 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2))
            ≤ 21 * (Clog * pad.length) := Nat.mul_le_mul_left 21 hlogB
          _ = 21 * Clog * pad.length := by ring
      have hCpZ : 21 * Clog * pad.length ≤ 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := by
        have : pad.length ≤ (Code.encode (Value := ℕ) z).length + 1 := by omega
        calc 21 * Clog * pad.length ≤ 30 * Clog * pad.length := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ ≤ 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := Nat.mul_le_mul_left _ this
      have hdist : (30 + 30 * Clog) * ((Code.encode (Value := ℕ) z).length + 1) =
          30 * ((Code.encode (Value := ℕ) z).length + 1) + 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := by ring
      refine ⟨_, _, .seq hpre (.ifTrue hcond1 (by decide) (.ifTrue hcondOk (by decide) (.seq hw1 hE))),
        by omega, rfl, ?_⟩
      dsimp only [z]; simp [postFlowOut, hDpos, hflen, code_option_eq]
    · have hcondBad : evalExpr W env (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .and (.bin .less (.lit 0) (.var pD))
            (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM))))) = some 0 := by
        simp only [evalExpr, evalBinOp, hFl, hD, hFL, hK, hM, h1W,
          show 0 < W by omega, show flag < W by omega, show D < W by omega,
          show flows.length < W by omega, show k < W by omega, show m < W by omega, ↓reduceIte]
        by_cases h1 : flag = 1
        · by_cases h2 : 0 < D
          · have h3 : flows.length ≠ k * m := fun h3 => hok ⟨h1, h2, h3⟩
            simp [hkmW, h1, h2, h3]
          · simp [hkmW, h1, h2]
        · simp [hkmW, h1]
      have hw0 : Exec [] W (.writeOut (.lit 0)) ⟨env, [fFlat.toArray], [], []⟩
          ⟨env, [fFlat.toArray], [], [0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hdist : (30 + 30 * Clog) * ((Code.encode (Value := ℕ) z).length + 1) =
          30 * ((Code.encode (Value := ℕ) z).length + 1) + 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := by ring
      refine ⟨_, _, .seq hpre (.ifTrue hcond1 (by decide) (.ifFalse hcondBad hw0)), by omega, rfl, ?_⟩
      dsimp only [z]; simp [postFlowOut, hok, code_option_eq]

theorem postPairProg_exec (md : List ℕ) (out : InnerOut) {W Clog : ℕ}
    (hmd : ∃ v k m mv pad, md = [v, k, m, mv] ++ pad ∧ (v = 0 ∨ v = 1) ∧
      (v = 1 → (k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric (md, out) + 2) + 2) ≤ Clog * pad.length))
    (hW : (inputMetric (md, out) + 2) ^ 2 + 10 < W) :
    ∃ st steps,
      Exec postPairProg.procs W postPairProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (md, out), []⟩ st steps ∧
      steps ≤ (30 + 30 * Clog) * ((Code.encode (Value := ℕ) (md, out)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postPairOut (md, out)) := by
  obtain ⟨v, k, m, mv, pad, rfl, hv01, hpadLog⟩ := hmd
  rcases out with ⟨flag, D, flows, prices⟩
  set z : List ℕ × InnerOut := ([v, k, m, mv] ++ pad, (flag, D, flows, prices))
  set fFlat := (flows.map fun p => [p.1, p.2]).flatten
  set pFlat := (prices.map fun p => [p.1, p.2]).flatten
  have hcz : Code.encode (Value := ℕ) z =
      [4 + pad.length, v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat := by
    change Code.encode (Value := ℕ) ([v, k, m, mv] ++ pad) ++ Code.encode (Value := ℕ) (flag, D, flows, prices) = _
    have hlen4 : ([v, k, m, mv] ++ pad).length = 4 + pad.length := by simp; omega
    rw [code_list_nat, hlen4, code_innerOut]; simp [fFlat, pFlat, List.append_assoc]
  have hlen_z : (Code.encode (Value := ℕ) z).length = pad.length + fFlat.length + pFlat.length + 9 := by
    rw [hcz]; simp; omega
  have hlen_le : (Code.encode (Value := ℕ) z).length ≤ inputMetric z := length_le_inputMetric z
  have hW_lin : inputMetric z + 10 < W := by
    have : inputMetric z + 2 ≤ (inputMetric z + 2) ^ 2 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric z + 2 by omega) (show 1 ≤ 2 by decide)
      simpa only [pow_one] using this
    omega
  have hmem : ∀ w, w ∈ [4 + pad.length, v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat →
      w ≤ inputMetric z := fun w hw => le_inputMetric z (hcz ▸ hw)
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length flows
  obtain ⟨env, kpre, hpre, hkpre, hV, hK, hM, hFl, hD, hFL, hFA⟩ :=
    postPrefix_exec (v := v) (k := k) (m := m) (mv := mv) pad (flag, D, flows, prices) hW_lin
  change kpre = 3 * pad.length + 5 * fFlat.length + 3 * pFlat.length + 19 at hkpre
  have h1W : 1 < W := by omega
  have hdist : (30 + 30 * Clog) * ((Code.encode (Value := ℕ) z).length + 1) =
      30 * ((Code.encode (Value := ℕ) z).length + 1) + 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := by ring
  rcases hv01 with rfl | rfl
  · have hcond0 : evalExpr W env (.var pValid) = some 0 := by simp [evalExpr, hV, show 0 < W by omega]
    let hp := [fFlat.toArray]
    have w1 : Exec [] W (.writeOut (.lit 1)) ⟨env, hp, [], []⟩ ⟨env, hp, [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w2 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1]⟩ ⟨env, hp, [], [1, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    refine ⟨_, _, .seq hpre (.ifFalse hcond0 (.seq w1 w2)), by omega, rfl, ?_⟩
    dsimp only [z]; simp [postPairOut, code_option_eq]
  · have hcond1 : evalExpr W env (.var pValid) = some 1 := by simp [evalExpr, hV, h1W]
    have hlogB := hpadLog rfl
    have hk_le := hmem k (by simp); have hm_le := hmem m (by simp)
    have hfl_le := hmem flag (by simp); have hD_le := hmem D (by simp)
    have hfL_le := hmem flows.length (by simp)
    have hkmW : k * m < W := by
      have : k * m ≤ (inputMetric z + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    by_cases hfeas : flag = 1 ∧ 0 < m ∧ 0 < D ∧ flows.length = k * m
    · rcases hfeas with ⟨rfl, hmpos, hDpos, hflen⟩
      have hcondF : evalExpr W env (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .and (.bin .less (.lit 0) (.var pM))
            (.bin .and (.bin .less (.lit 0) (.var pD))
              (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM)))))) = some 1 := by
        simp [evalExpr, evalBinOp, hFl, hM, hD, hFL, hK, hmpos, hDpos, hflen, h1W, hkmW,
          show 0 < W by omega, show m < W by omega, show D < W by omega, show k < W by omega]
      have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨env, [fFlat.toArray], [], []⟩
          ⟨env, [fFlat.toArray], [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
      have hw2 : Exec [] W (.writeOut (.lit 1)) ⟨env, [fFlat.toArray], [], [1]⟩
          ⟨env, [fFlat.toArray], [], [1, 1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
      have hW_emit : k + m + D + 2 * flows.length + 10 < W := by
        have : (inputMetric z + 2) ^ 2 = inputMetric z * inputMetric z + 4 * inputMetric z + 4 := by ring
        omega
      have hvals_f : ∀ p ∈ flows, p.1 < W ∧ p.2 < W ∧ p.1 ≤ inputMetric z := fun p hp => by
        have h1 : p.1 ∈ fFlat := by
          dsimp only [fFlat]; rw [List.mem_flatten]; exact ⟨[p.1, p.2], List.mem_map_of_mem hp, by simp⟩
        have h2 : p.2 ∈ fFlat := by
          dsimp only [fFlat]; rw [List.mem_flatten]; exact ⟨[p.1, p.2], List.mem_map_of_mem hp, by simp⟩
        have := hmem p.1 (by simp [h1]); have := hmem p.2 (by simp [h2]); omega
      obtain ⟨env', kE, hE, hkE⟩ := emitMultiFlowOutStmt_exec (M := inputMetric z) flows hDpos hflen
        hW_emit hD_le hvals_f hK hM hD hFA
      have hkm_le : k * m ≤ (k + 1) * (m + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ m)
      have hk_le' : k ≤ (k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2) :=
        (Nat.le_succ k).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      have hterm : (16 * Nat.log 2 (2 * inputMetric z + 2) + 30) * (k * m) ≤
          16 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by
        have : 16 * Nat.log 2 (2 * inputMetric z + 2) + 30 ≤ 16 * (Nat.log 2 (2 * inputMetric z + 2) + 2) := by omega
        calc (16 * Nat.log 2 (2 * inputMetric z + 2) + 30) * (k * m)
            ≤ (16 * (Nat.log 2 (2 * inputMetric z + 2) + 2)) * ((k + 1) * (m + 1)) :=
              Nat.mul_le_mul this hkm_le
          _ = 16 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by ring
      have hCpad : 21 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) ≤
          21 * Clog * pad.length := by
        calc 21 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2))
            ≤ 21 * (Clog * pad.length) := Nat.mul_le_mul_left 21 hlogB
          _ = 21 * Clog * pad.length := by ring
      have hCpZ : 21 * Clog * pad.length ≤ 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := by
        have : pad.length ≤ (Code.encode (Value := ℕ) z).length + 1 := by omega
        calc 21 * Clog * pad.length ≤ 30 * Clog * pad.length :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ ≤ 30 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := Nat.mul_le_mul_left _ this
      refine ⟨_, _, .seq hpre (.ifTrue hcond1 (by decide) (.ifTrue hcondF (by decide) (.seq hw1 (.seq hw2 hE)))),
        by omega, rfl, ?_⟩
      dsimp only [z]; simp [postPairOut, hmpos, hDpos, hflen, code_option_eq]
    · have hcondNF : evalExpr W env (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .and (.bin .less (.lit 0) (.var pM))
            (.bin .and (.bin .less (.lit 0) (.var pD))
              (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM)))))) = some 0 := by
        simp only [evalExpr, evalBinOp, hFl, hM, hD, hFL, hK, h1W,
          show 0 < W by omega, show flag < W by omega, show m < W by omega, show D < W by omega,
          show flows.length < W by omega, show k < W by omega, ↓reduceIte]
        by_cases h1 : flag = 1
        · by_cases h2 : 0 < m
          · by_cases h3 : 0 < D
            · have h4 : flows.length ≠ k * m := fun h4 => hfeas ⟨h1, h2, h3, h4⟩
              simp [hkmW, h1, h2, h3, h4]
            · simp [hkmW, h1, h2, h3]
          · simp [hkmW, h1, h2]
        · simp [hkmW, h1]
      by_cases hinf : flag = 1 ∧ D = 1 ∧ flows.length = 0
      · rcases hinf with ⟨rfl, rfl, hfl0⟩
        have hcondI : evalExpr W env (.bin .and (.bin .eq (.var pFlag) (.lit 1))
            (.bin .and (.bin .eq (.var pD) (.lit 1)) (.bin .eq (.var pFLen) (.lit 0)))) = some 1 := by
          simp [evalExpr, evalBinOp, hFl, hD, hFL, hfl0, h1W, show 0 < W by omega]
        let hp := [fFlat.toArray]
        have w1 : Exec [] W (.writeOut (.lit 1)) ⟨env, hp, [], []⟩ ⟨env, hp, [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
        have w2 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1]⟩ ⟨env, hp, [], [1, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
        refine ⟨_, _, .seq hpre (.ifTrue hcond1 (by decide)
          (.ifFalse hcondNF (.ifTrue hcondI (by decide) (.seq w1 w2)))), by omega, rfl, ?_⟩
        have hfeas' : ¬(0 < m ∧ 0 < 1 ∧ 0 = k * m) := by simpa [hfl0] using hfeas
        dsimp only [z]; simp only [postPairOut, hfl0, hfeas', ↓reduceIte, true_and, and_self, code_option_eq,
          List.cons_append]
      · have hcondNI : evalExpr W env (.bin .and (.bin .eq (.var pFlag) (.lit 1))
            (.bin .and (.bin .eq (.var pD) (.lit 1)) (.bin .eq (.var pFLen) (.lit 0)))) = some 0 := by
          simp only [evalExpr, evalBinOp, hFl, hD, hFL, h1W,
            show 0 < W by omega, show flag < W by omega, show D < W by omega,
            show flows.length < W by omega, ↓reduceIte]
          by_cases h1 : flag = 1
          · by_cases h2 : D = 1
            · have h3 : flows.length ≠ 0 := fun h3 => hinf ⟨h1, h2, h3⟩
              simp [h1, h2, h3]
            · simp [h1, h2]
          · simp [h1]
        have w0 : Exec [] W (.writeOut (.lit 0)) ⟨env, [fFlat.toArray], [], []⟩
            ⟨env, [fFlat.toArray], [], [0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
        refine ⟨_, _, .seq hpre (.ifTrue hcond1 (by decide)
          (.ifFalse hcondNF (.ifFalse hcondNI w0))), by omega, rfl, ?_⟩
        have hfeas' : ¬(flag = 1 ∧ 0 < m ∧ 0 < D ∧ flows.length = k * m) := hfeas
        have hinf' : ¬(flag = 1 ∧ D = 1 ∧ flows.length = 0) := hinf
        dsimp only [z]; simp only [postPairOut, hfeas', hinf', ↓reduceIte, code_option_eq, List.cons_append]

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec
