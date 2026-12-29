import Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec
import Formalgo.Data.MultiDigraph

set_option linter.all false

/-! # Post-codecs and encoding helpers for `DirectedSpectralCuts` (and shared `postCutProg`)

LLM-generated; not checked by a human.

Provides exact `Code.encode (Value := ℕ)` characterizations and linear-time `AlgoIR` post-codecs
for `directedSpectralOptimize` (`postOptProg`) and all directed cut / graph separator theorems
(`postCutProg`).
-/

set_option linter.style.longLine false

namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec

open Formalgo Formalgo.Lib.IR MachineKit.Portable
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-- Public optimization input matching `DirectedSpectralCuts.OptInput`. -/
abbrev PubOptInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m),
    (Fin n → ℕ) × (Fin n → Option ℕ) × (G.edgeSet → Option ℕ) ×
    Option (ℕ × ℕ) × ℕ × ℕ × ℕ

/-- Public optimization output matching `DirectedSpectralCuts.OptOutput`. -/
abbrev PubOptOutput := Σ n k, ℚ × (Fin n → Fin k → ℚ)

/-- Public cut input matching `DirectedSpectralCuts.CutInput`. -/
abbrev PubCutInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m),
    (Fin n → ℕ) × (Fin n → Option ℕ) × (G.edgeSet → Option ℕ) ×
    Option (ℕ × ℕ) × ℕ × ℕ

/-- Public cut output matching `DirectedSpectralCuts.CutOutput` and `GraphSeparators.Output`. -/
abbrev PubCutOutput := Σ n, Set (Fin n)

/-- Internal solver output matching `BlockConvexFlow.Word.Output`. -/
abbrev InnerOut := ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-! ## 1. Exact `Code.encode` characterizations -/

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem code_option_nat (o : Option ℕ) :
    Code.encode (Value := ℕ) o = match o with | none => [0] | some k => [1, k] := by
  cases o <;> simp [code_option_eq, Code.encode]

theorem code_option_pair_nat (o : Option (ℕ × ℕ)) :
    Code.encode (Value := ℕ) o = match o with | none => [0] | some (a, b) => [1, a, b] := by
  cases o with
  | none => simp [code_option_eq]
  | some p => rcases p with ⟨a, b⟩; simp [code_option_eq]; rfl

theorem code_innerOut (o : InnerOut) :
    Code.encode (Value := ℕ) o =
      [o.1, o.2.1, o.2.2.1.length] ++ (o.2.2.1.map fun p => [p.1, p.2]).flatten ++
      [o.2.2.2.length] ++ (o.2.2.2.map fun p => [p.1, p.2]).flatten := by
  have hp : ∀ l : List (ℕ × ℕ), Code.encode (Value := ℕ) l =
      l.length :: (l.map fun p => [p.1, p.2]).flatten := by
    intro l; change [l.length] ++ l.flatMap (fun p => [p.1] ++ [p.2]) = _
    simp [flatMap_eq_flatten_map]
  change [o.1] ++ ([o.2.1] ++ (Code.encode (Value := ℕ) o.2.2.1 ++ Code.encode (Value := ℕ) o.2.2.2)) = _
  rw [hp, hp]; simp [List.append_assoc]

theorem code_pubCutOutput (y : PubCutOutput) :
    Code.encode (Value := ℕ) y =
      [y.1, y.2.toFinite.toFinset.card] ++ (y.2.toFinite.toFinset.sort.map Fin.val) := by
  rcases y with ⟨n, S⟩
  change [n] ++ Code.encode (Value := ℕ) S = _
  rw [code_set_fin]; simp [List.append_assoc]

theorem code_pubOptOutput (y : PubOptOutput) :
    Code.encode (Value := ℕ) y =
      [y.1, y.2.1] ++ Code.encode (Value := ℕ) y.2.2.1 ++ [y.1] ++
        (List.ofFn fun v : Fin y.1 =>
          y.2.1 :: (List.ofFn fun j : Fin y.2.1 => Code.encode (Value := ℕ) (y.2.2.2 v j)).flatten).flatten := by
  rcases y with ⟨n, k, gH, fT⟩
  change [n] ++ ([k] ++ (Code.encode (Value := ℕ) gH ++ Code.encode (Value := ℕ) fT)) = _
  rw [code_fun_fin]
  have hf : (List.ofFn fT).flatMap (fun row => Code.encode (Value := ℕ) row) =
      (List.ofFn fun v : Fin n =>
        k :: (List.ofFn fun j : Fin k => Code.encode (Value := ℕ) (fT v j)).flatten).flatten := by
    rw [flatMap_eq_flatten_map, List.map_ofFn]
    congr 1; apply List.ext_getElem (by simp)
    intro v hv _; simp only [List.getElem_ofFn, Function.comp_def]
    rw [code_fun_fin_rat]
    congr 1
    rw [flatMap_eq_flatten_map, List.map_ofFn]
    congr 1; apply List.ext_getElem (by simp)
    intro j hj _; simp only [List.getElem_ofFn, Function.comp_def, code_rat]
  rw [hf]; simp [List.append_assoc]

theorem code_optSections (d : DirectedSpectralData) :
    Code.encode (Value := ℕ) d.sections =
      [3, 1, 7, d.n, d.m, d.U, d.eps, d.delta, d.kappaNum, d.kappaDen, d.m] ++
      (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cENum e]).flatten ++
      [d.n] ++ (List.ofFn fun v : Fin d.n => [2, d.piNum v, d.cVNum v]).flatten := by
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
  rw [henc3]; unfold DirectedSpectralData.sections
  simp [List.map_ofFn, Function.comp_def, List.append_assoc]

theorem code_optSections_length (d : DirectedSpectralData) :
    (Code.encode (Value := ℕ) d.sections).length = 12 + 4 * d.m + 3 * d.n := by
  rw [code_optSections]
  have h1 : (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cENum e]).flatten.length = 4 * d.m := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cENum e]) = fun _ => 4 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.m => 4) = List.replicate d.m 4 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  have h2 : (List.ofFn fun v : Fin d.n => [2, d.piNum v, d.cVNum v]).flatten.length = 3 * d.n := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun v : Fin d.n => [2, d.piNum v, d.cVNum v]) = fun _ => 3 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.n => 3) = List.replicate d.n 3 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  simp [h1, h2]; omega

theorem code_cutSections (d : DirectedCutData) :
    Code.encode (Value := ℕ) d.sections =
      [3, 1, 6, d.n, d.m, d.U, d.delta, d.kappaNum, d.kappaDen, d.m] ++
      (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cENum e]).flatten ++
      [d.n] ++ (List.ofFn fun v : Fin d.n => [2, d.piNum v, d.cVNum v]).flatten := by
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
  rw [henc3]; unfold DirectedCutData.sections
  simp [List.map_ofFn, Function.comp_def, List.append_assoc]

theorem code_cutSections_length (d : DirectedCutData) :
    (Code.encode (Value := ℕ) d.sections).length = 11 + 4 * d.m + 3 * d.n := by
  rw [code_cutSections]
  have h1 : (List.ofFn fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cENum e]).flatten.length = 4 * d.m := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun e : Fin d.m => [3, (d.tail e).val, (d.head e).val, d.cENum e]) = fun _ => 4 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.m => 4) = List.replicate d.m 4 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  have h2 : (List.ofFn fun v : Fin d.n => [2, d.piNum v, d.cVNum v]).flatten.length = 3 * d.n := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun v : Fin d.n => [2, d.piNum v, d.cVNum v]) = fun _ => 3 := by funext _; rfl
    have hr : (List.ofFn fun _ : Fin d.n => 3) = List.replicate d.n 3 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  simp [h1, h2]; omega

/-! ## 2. Shared helpers for sorted `Set (Fin n)` encoding and flat pairs -/

theorem flat_pairs_length (l : List (ℕ × ℕ)) :
    (l.map fun p => [p.1, p.2]).flatten.length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons p tl ih => simp [ih]; omega

theorem flat_pairs_getElem (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length) :
    ((l.map fun p => [p.1, p.2]).flatten)[2 * i]'(by rw [flat_pairs_length]; omega) = l[i].1 ∧
    ((l.map fun p => [p.1, p.2]).flatten)[2 * i + 1]'(by rw [flat_pairs_length]; omega) = l[i].2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      have h := ih j (by simpa using hi)
      constructor
      · simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using h.1
      · simpa [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega] using h.2

private theorem pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b bs =>
      have ha_lt := List.pairwise_cons.mp h1
      have hb_lt := List.pairwise_cons.mp h2
      have hab : a = b := by
        have h1' : a ∈ b :: bs := (hmem a).mp (by simp)
        have h2' : b ∈ a :: as := (hmem b).mpr (by simp)
        simp only [List.mem_cons] at h1' h2'
        rcases h1' with rfl | h1'
        · rfl
        · rcases h2' with rfl | h2'
          · rfl
          · have := hb_lt.1 a h1'; have := ha_lt.1 b h2'; omega
      subst hab
      congr 1
      refine ih ha_lt.2 hb_lt.2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        have hne : x ≠ a := fun h => by rw [h] at hxa; exact Nat.lt_irrefl _ (ha_lt.1 a hxa)
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := fun h => by rw [h] at hxb; exact Nat.lt_irrefl _ (hb_lt.1 a hxb)
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

theorem filter_range_eq_sort_cutSet (n : ℕ) (flows : List (ℕ × ℕ)) :
    let S : Set (Fin n) := {v : Fin n | flows.getD v.val (0, 0) = (1, 0)}
    (List.range n).filter (fun v => decide ((flows.getD v (0, 0)).1 = 1 ∧ (flows.getD v (0, 0)).2 = 0)) =
      S.toFinite.toFinset.sort.map Fin.val := by
  intro S
  refine pairwise_lt_eq_of_mem_iff ?_ ?_ ?_
  · exact List.pairwise_lt_range.filter _
  · have hs : S.toFinite.toFinset.sort.Pairwise (· < ·) := by
      have hle := S.toFinite.toFinset.pairwise_sort (· ≤ ·)
      have hnd := S.toFinite.toFinset.sort_nodup (· ≤ ·)
      have aux : ∀ l : List (Fin n), l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
        intro l
        induction l with
        | nil => intros; exact .nil
        | cons a t ih =>
          intro h1 h2
          rw [List.pairwise_cons] at h1 ⊢
          rw [List.nodup_cons] at h2
          exact ⟨fun b hb => lt_of_le_of_ne (h1.1 b hb) (fun heq => h2.1 (heq ▸ hb)), ih h1.2 h2.2⟩
      exact aux _ hle hnd
    exact List.pairwise_map.mpr (hs.imp fun h => h)
  · intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, Finset.mem_sort,
      Set.Finite.mem_toFinset, Set.mem_setOf_eq, S]
    constructor
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨x, hx⟩, Prod.ext h1 h2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.isLt, by rw [hv], by rw [hv]⟩

/-! ## 3. Shared `postCutProg` (`(meta, Output) → PubCutOutput`) -/

/-- Semantic post-processor for cut outputs: if `meta = [1, n]` and `flows.length = n`, returns
`⟨n, {v | flows.getD v (0, 0) = (1, 0)}⟩`; otherwise returns `⟨0, ∅⟩`. -/
def postCutOut : List ℕ × InnerOut → PubCutOutput
  | ([1, n], (_, _, flows, _)) =>
      if flows.length = n then ⟨n, {v : Fin n | flows.getD v.val (0, 0) = (1, 0)}⟩
      else ⟨0, ∅⟩
  | _ => ⟨0, ∅⟩

private abbrev cMdLen : Var := 0
private abbrev cValid : Var := 1
private abbrev cN     : Var := 2
private abbrev cFlag  : Var := 3
private abbrev cD     : Var := 4
private abbrev cFLen  : Var := 5
private abbrev cFArr  : Var := 6
private abbrev cPLen  : Var := 7
private abbrev cCnt   : Var := 8
private abbrev cIdx   : Var := 9
private abbrev cPos   : Var := 10
private abbrev cTmp   : Var := 11
private abbrev cA     : Var := 12
private abbrev cB     : Var := 13

def postCutProg : Prog where
  procs := []
  mainLocals := 14
  main :=
    .seq
      (.seq (.readIn cMdLen)
        (.seq (.readIn cValid)
          (.seq (.readIn cN)
            (.seq (.readIn cFlag)
              (.seq (.readIn cD)
                (.seq (.readIn cFLen)
                  (.seq (.setVar cPos (.bin .add (.var cFLen) (.var cFLen)))
                    (.seq (readArray cFArr cPos cIdx cTmp)
                      (.seq (.readIn cPLen)
                        (.seq (.setVar cPos (.bin .add (.var cPLen) (.var cPLen)))
                          (skipN cPos cIdx cTmp)))))))))))
      (.ifThenElse (.bin .and (.bin .eq (.var cValid) (.lit 1)) (.bin .eq (.var cFLen) (.var cN)))
        (.seq (.setVar cCnt (.lit 0))
          (.seq (.setVar cIdx (.lit 0))
            (.seq (.whileLoop (.bin .less (.var cIdx) (.var cN))
              (.seq (.setVar cPos (.bin .add (.var cIdx) (.var cIdx)))
                (.seq (.load cA (.var cFArr) (.var cPos))
                  (.seq (.setVar cPos (.bin .add (.var cPos) (.lit 1)))
                    (.seq (.load cB (.var cFArr) (.var cPos))
                      (.seq (.ifThenElse (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0)))
                          (.setVar cCnt (.bin .add (.var cCnt) (.lit 1))) .skip)
                        (.setVar cIdx (.bin .add (.var cIdx) (.lit 1)))))))))
              (.seq (.writeOut (.var cN))
                (.seq (.writeOut (.var cCnt))
                  (.seq (.setVar cIdx (.lit 0))
                    (.whileLoop (.bin .less (.var cIdx) (.var cN))
                      (.seq (.setVar cPos (.bin .add (.var cIdx) (.var cIdx)))
                        (.seq (.load cA (.var cFArr) (.var cPos))
                          (.seq (.setVar cPos (.bin .add (.var cPos) (.lit 1)))
                            (.seq (.load cB (.var cFArr) (.var cPos))
                              (.seq (.ifThenElse (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0)))
                                  (.writeOut (.var cIdx)) .skip)
                                (.setVar cIdx (.bin .add (.var cIdx) (.lit 1)))))))))))))))
        (.seq (.writeOut (.lit 0)) (.writeOut (.lit 0))))

theorem postCutProg_wf : postCutProg.wf := by
  refine ⟨by decide, ?_, by simp [postCutProg]⟩
  simp [postCutProg, readArray_wf, skipN_wf, Stmt.wfCalls]

theorem postCutProg_exec {W v n : ℕ} (hv01 : v = 0 ∨ v = 1) (out : InnerOut)
    (hW : 2 * inputMetric ([v, n], out) + 20 < W) :
    ∃ st steps,
      Exec postCutProg.procs W postCutProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) ([v, n], out), []⟩ st steps ∧
      steps ≤ 25 * ((Code.encode (Value := ℕ) ([v, n], out)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postCutOut ([v, n], out)) := by
  rcases out with ⟨flag, D, flows, prices⟩
  let fFlat := (flows.map fun p => [p.1, p.2]).flatten
  let pFlat := (prices.map fun p => [p.1, p.2]).flatten
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length flows
  have hpLen : pFlat.length = 2 * prices.length := flat_pairs_length prices
  have hcz : Code.encode (Value := ℕ) ([v, n], (flag, D, flows, prices)) =
      [2, v, n, flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat := by
    change Code.encode (Value := ℕ) [v, n] ++ Code.encode (Value := ℕ) (flag, D, flows, prices) = _
    rw [code_list_nat, code_innerOut]; simp [fFlat, pFlat, List.append_assoc]
  have hlen_z : (Code.encode (Value := ℕ) ([v, n], (flag, D, flows, prices))).length =
      7 + 2 * flows.length + 2 * prices.length := by rw [hcz]; simp [hfLen, hpLen]; omega
  have hmet_len := length_le_inputMetric ([v, n], (flag, D, flows, prices))
  have hmem : ∀ w, w ∈ [2, v, n, flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat →
      w ≤ inputMetric ([v, n], (flag, D, flows, prices)) :=
    fun w hw => le_inputMetric _ (hcz ▸ hw)
  have h1W : 1 < W := by omega
  have hv_le := hmem v (by simp); have hn_le := hmem n (by simp)
  have hfl_le := hmem flag (by simp); have hD_le := hmem D (by simp)
  -- Parse prefix
  let r1 := v :: n :: flag :: D :: flows.length :: (fFlat ++ [prices.length] ++ pFlat)
  let r2 := n :: flag :: D :: flows.length :: (fFlat ++ [prices.length] ++ pFlat)
  let r3 := flag :: D :: flows.length :: (fFlat ++ [prices.length] ++ pFlat)
  let r4 := D :: flows.length :: (fFlat ++ [prices.length] ++ pFlat)
  let r5 := flows.length :: (fFlat ++ [prices.length] ++ pFlat)
  let r6 := fFlat ++ ([prices.length] ++ pFlat)
  let r7 := prices.length :: pFlat
  let e1 := Env.empty.set cMdLen 2; let e2 := e1.set cValid v; let e3 := e2.set cN n
  let e4 := e3.set cFlag flag; let e5 := e4.set cD D; let e6 := e5.set cFLen flows.length
  let e7 := e6.set cPos (flows.length + flows.length)
  have s1 : Exec [] W (.readIn cMdLen) ⟨Env.empty, [], Code.encode (Value := ℕ) ([v, n], (flag, D, flows, prices)), []⟩ ⟨e1, [], r1, []⟩ 1 :=
    .readIn _ (by rw [hcz]; simp [r1]) (by omega)
  have s2 : Exec [] W (.readIn cValid) ⟨e1, [], r1, []⟩ ⟨e2, [], r2, []⟩ 1 := .readIn _ rfl (by omega)
  have s3 : Exec [] W (.readIn cN) ⟨e2, [], r2, []⟩ ⟨e3, [], r3, []⟩ 1 := .readIn _ rfl (by omega)
  have s4 : Exec [] W (.readIn cFlag) ⟨e3, [], r3, []⟩ ⟨e4, [], r4, []⟩ 1 := .readIn _ rfl (by omega)
  have s5 : Exec [] W (.readIn cD) ⟨e4, [], r4, []⟩ ⟨e5, [], r5, []⟩ 1 := .readIn _ rfl (by omega)
  have s6 : Exec [] W (.readIn cFLen) ⟨e5, [], r5, []⟩ ⟨e6, [], r6, []⟩ 1 := .readIn _ (by simp [r5, r6]) (by omega)
  have s7 : Exec [] W (.setVar cPos (.bin .add (.var cFLen) (.var cFLen))) ⟨e6, [], r6, []⟩ ⟨e7, [], r6, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e6, show flows.length < W by omega, show flows.length + flows.length < W by omega])
  obtain ⟨e8, k8, s8, hk8, hFA8, hp8⟩ := readArray_exec (procs := []) (W := W)
    (arrV := cFArr) (lenV := cPos) (idxV := cIdx) (tmpV := cTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := fFlat) (rest := r7) (st := ⟨e7, [], r6, []⟩) h1W (by simp [e7, hfLen]; omega)
    (by omega) (by change 0 < W; omega) (by simp [r6, r7]) (fun w hw => by have := hmem w (by simp [hw]); omega)
  let e9 := e8.set cPLen prices.length; let e10 := e9.set cPos (prices.length + prices.length)
  have s9 : Exec [] W (.readIn cPLen) ⟨e8, [fFlat.toArray], r7, []⟩ ⟨e9, [fFlat.toArray], pFlat, []⟩ 1 :=
    .readIn _ rfl (by omega)
  have s10 : Exec [] W (.setVar cPos (.bin .add (.var cPLen) (.var cPLen))) ⟨e9, [fFlat.toArray], pFlat, []⟩ ⟨e10, [fFlat.toArray], pFlat, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e9, show prices.length < W by omega, show prices.length + prices.length < W by omega])
  obtain ⟨e11, k11, s11, hk11, hp11⟩ := skipN_exec (procs := []) (W := W) (cntV := cPos) (idxV := cIdx) (tmpV := cTmp)
    (by decide) (by decide) (by decide) (xs := pFlat) (rest := []) (st := ⟨e10, [fFlat.toArray], pFlat, []⟩)
    h1W (by simp [e10, hpLen]; omega) (by omega) (by simp) (fun w hw => by have := hmem w (by simp [hw]); omega)
  have h11_V : e11 cValid = v := by
    rw [hp11 _ (by decide) (by decide)]; simp only [e10, e9, Env.set_ne _ _ (by decide : cValid ≠ cPos), Env.set_ne _ _ (by decide : cValid ≠ cPLen)]
    rw [hp8 _ (by decide) (by decide) (by decide)]; simp [e7, e6, e5, e4, e3, e2]
  have h11_N : e11 cN = n := by
    rw [hp11 _ (by decide) (by decide)]; simp only [e10, e9, Env.set_ne _ _ (by decide : cN ≠ cPos), Env.set_ne _ _ (by decide : cN ≠ cPLen)]
    rw [hp8 _ (by decide) (by decide) (by decide)]; simp [e7, e6, e5, e4, e3]
  have h11_FL : e11 cFLen = flows.length := by
    rw [hp11 _ (by decide) (by decide)]; simp only [e10, e9, Env.set_ne _ _ (by decide : cFLen ≠ cPos), Env.set_ne _ _ (by decide : cFLen ≠ cPLen)]
    rw [hp8 _ (by decide) (by decide) (by decide)]; simp [e7, e6]
  have h11_FA : e11 cFArr = 0 := by
    rw [hp11 _ (by decide) (by decide)]; simp only [e10, e9, Env.set_ne _ _ (by decide : cFArr ≠ cPos), Env.set_ne _ _ (by decide : cFArr ≠ cPLen)]
    exact hFA8
  let hp := [fFlat.toArray]
  have hPre : Exec [] W (.seq (.readIn cMdLen) (.seq (.readIn cValid) (.seq (.readIn cN)
      (.seq (.readIn cFlag) (.seq (.readIn cD) (.seq (.readIn cFLen)
        (.seq (.setVar cPos (.bin .add (.var cFLen) (.var cFLen)))
          (.seq (readArray cFArr cPos cIdx cTmp) (.seq (.readIn cPLen)
            (.seq (.setVar cPos (.bin .add (.var cPLen) (.var cPLen))) (skipN cPos cIdx cTmp)))))))))))
      ⟨Env.empty, [], Code.encode (Value := ℕ) ([v, n], (flag, D, flows, prices)), []⟩ ⟨e11, hp, [], []⟩
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (k8 + (1 + (1 + k11)))))))))) :=
    .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8 (.seq s9 (.seq s10 s11)))))))))
  by_cases hok : v = 1 ∧ flows.length = n
  · rcases hok with ⟨rfl, hflen⟩
    have hcOk : evalExpr W e11 (.bin .and (.bin .eq (.var cValid) (.lit 1)) (.bin .eq (.var cFLen) (.var cN))) = some 1 := by
      simp [evalExpr, evalBinOp, h11_V, h11_FL, h11_N, hflen, h1W, show n < W by omega]
    let pred : ℕ → Bool := fun i => decide ((flows.getD i (0, 0)).1 = 1 ∧ (flows.getD i (0, 0)).2 = 0)
    -- Pass 1: count matching indices
    have hCountLoop : ∀ (i cnt : ℕ) (ev : Env),
        i ≤ n → cnt ≤ i → ev cN = n → ev cFArr = 0 → ev cIdx = i → ev cCnt = cnt →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .less (.var cIdx) (.var cN))
            (.seq (.setVar cPos (.bin .add (.var cIdx) (.var cIdx)))
              (.seq (.load cA (.var cFArr) (.var cPos))
                (.seq (.setVar cPos (.bin .add (.var cPos) (.lit 1)))
                  (.seq (.load cB (.var cFArr) (.var cPos))
                    (.seq (.ifThenElse (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0)))
                        (.setVar cCnt (.bin .add (.var cCnt) (.lit 1))) .skip)
                      (.setVar cIdx (.bin .add (.var cIdx) (.lit 1)))))))))
            ⟨ev, hp, [], []⟩ ⟨ev', hp, [], []⟩ steps ∧
          steps = 8 * (n - i) + 1 ∧
          ev' cCnt = cnt + ((List.range n).drop i |>.filter pred).length ∧
          (∀ z, z ≠ cCnt → z ≠ cIdx → z ≠ cPos → z ≠ cA → z ≠ cB → ev' z = ev z) := by
      intro i
      induction hrem : n - i generalizing i with
      | zero =>
        intro cnt ev hi _ hNe _ hie hce; have hi' : i = n := by omega
        have hd : (List.range n).drop i = [] := List.drop_eq_nil_iff.mpr (by simp [hi'])
        rw [hd, List.filter_nil, List.length_nil, Nat.add_zero]
        exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]),
          by simp, hce, fun _ _ _ _ _ _ => rfl⟩
      | succ d ih =>
        intro cnt ev hi hci hNe hFAe hie hce; have hi_lt : i < n := by omega
        have hc : evalExpr W ev (.bin .less (.var cIdx) (.var cN)) = some 1 := by
          simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
        have hg := flat_pairs_getElem flows i (by omega)
        let a := flows[i]'(by omega) |>.1; let b := flows[i]'(by omega) |>.2
        have haW : a < W := by
          have hm1 : a ∈ fFlat := by dsimp only [fFlat, a]; rw [← hg.1]; exact List.getElem_mem _
          have := hmem a (by simp [hm1]); omega
        have hbW : b < W := by
          have hm2 : b ∈ fFlat := by dsimp only [fFlat, b]; rw [← hg.2]; exact List.getElem_mem _
          have := hmem b (by simp [hm2]); omega
        have hgetD : flows.getD i (0, 0) = flows[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        let ev1 := ev.set cPos (i + i); let ev2 := ev1.set cA a
        let ev3 := ev2.set cPos (i + i + 1); let ev4 := ev3.set cB b
        have t1 : Exec [] W (.setVar cPos (.bin .add (.var cIdx) (.var cIdx))) ⟨ev, hp, [], []⟩ ⟨ev1, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
        have t2 : Exec [] W (.load cA (.var cFArr) (.var cPos)) ⟨ev1, hp, [], []⟩ ⟨ev2, hp, [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := cA) (blkE := .var cFArr) (idxE := .var cPos)
            (b := 0) (idx := 2 * i) (a := fFlat.toArray) ⟨ev1, hp, [], []⟩
            (by simp [evalExpr, ev1, hFAe, show 0 < W by omega])
            (by simp [evalExpr, ev1, show i + i = 2 * i by omega, show 2 * i < W by omega])
            (by simp [hp]) (by simpa [hfLen] using show 2 * i < 2 * flows.length by omega)
            (by change fFlat[2 * i]'(by omega) < W; dsimp only [fFlat]; rw [hg.1]; exact haW)
          have hget : fFlat.toArray[2 * i]'(by simpa [hfLen] using show 2 * i < 2 * flows.length by omega) = a := by
            change fFlat[2 * i]'(by omega) = a; dsimp only [fFlat, a]; exact hg.1
          simpa [ev2, hget] using h
        have t3 : Exec [] W (.setVar cPos (.bin .add (.var cPos) (.lit 1))) ⟨ev2, hp, [], []⟩ ⟨ev3, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, ev2, ev1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
        have t4 : Exec [] W (.load cB (.var cFArr) (.var cPos)) ⟨ev3, hp, [], []⟩ ⟨ev4, hp, [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := cB) (blkE := .var cFArr) (idxE := .var cPos)
            (b := 0) (idx := 2 * i + 1) (a := fFlat.toArray) ⟨ev3, hp, [], []⟩
            (by simp [evalExpr, ev3, ev2, ev1, hFAe, show 0 < W by omega])
            (by simp [evalExpr, ev3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
            (by simp [hp]) (by simpa [hfLen] using show 2 * i + 1 < 2 * flows.length by omega)
            (by change fFlat[2 * i + 1]'(by omega) < W; dsimp only [fFlat]; rw [hg.2]; exact hbW)
          have hget : fFlat.toArray[2 * i + 1]'(by simpa [hfLen] using show 2 * i + 1 < 2 * flows.length by omega) = b := by
            change fFlat[2 * i + 1]'(by omega) = b; dsimp only [fFlat, b]; exact hg.2
          simpa [ev4, hget] using h
        have hdrop : (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
        by_cases hhit : a = 1 ∧ b = 0
        · have hpred : pred i = true := by simp only [pred]; rw [hgetD]; simp [a, b, hhit]
          let ev5 := ev4.set cCnt (cnt + 1); let ev6 := ev5.set cIdx (i + 1)
          have t5 : Exec [] W (.ifThenElse (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0)))
              (.setVar cCnt (.bin .add (.var cCnt) (.lit 1))) .skip) ⟨ev4, hp, [], []⟩ ⟨ev5, hp, [], []⟩ 2 :=
            .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, ev4, ev3, ev2, Env.set_self,
                Env.set_ne _ _ (by decide : cA ≠ cB), Env.set_ne _ _ (by decide : cA ≠ cPos),
                hhit.1, hhit.2, h1W, show 0 < W by omega])
              (by decide) (.setVar _ (by simp [evalExpr, evalBinOp, ev4, ev3, ev2, ev1,
                Env.set_ne _ _ (by decide : cCnt ≠ cB), Env.set_ne _ _ (by decide : cCnt ≠ cPos),
                Env.set_ne _ _ (by decide : cCnt ≠ cA), hce, show cnt < W by omega, h1W,
                show cnt + 1 < W by omega]))
          have t6 : Exec [] W (.setVar cIdx (.bin .add (.var cIdx) (.lit 1))) ⟨ev5, hp, [], []⟩ ⟨ev6, hp, [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev5, ev4, ev3, ev2, ev1,
              Env.set_ne _ _ (by decide : cIdx ≠ cCnt), Env.set_ne _ _ (by decide : cIdx ≠ cB),
              Env.set_ne _ _ (by decide : cIdx ≠ cPos), Env.set_ne _ _ (by decide : cIdx ≠ cA),
              hie, show i < W by omega, h1W, show i + 1 < W by omega])
          obtain ⟨ev', k', hrec, hk', hcnt', hpres'⟩ := ih (i + 1) (by omega) (cnt + 1) ev6 (by omega) (by omega)
            (by simp [ev6, ev5, ev4, ev3, ev2, ev1, hNe]) (by simp [ev6, ev5, ev4, ev3, ev2, ev1, hFAe])
            (by simp [ev6]) (by simp [ev6, ev5])
          refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec,
            by omega, ?_, fun z h1' h2' h3' h4' h5' => by
              rw [hpres' z h1' h2' h3' h4' h5']
              simp [ev6, ev5, ev4, ev3, ev2, ev1, Env.set_ne _ _ h1', Env.set_ne _ _ h2',
                Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5']⟩
          rw [hcnt', hdrop, List.filter_cons, if_pos hpred, List.length_cons]; omega
        · have hpred : pred i = false := by simp only [pred]; rw [hgetD]; simp [a, b, hhit]
          have hc0 : evalExpr W ev4 (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0))) = some 0 := by
            simp only [evalExpr, evalBinOp, ev4, ev3, ev2, h1W, haW, hbW, show 0 < W by omega, ↓reduceIte,
              Option.bind_some, Env.set_self, Env.set_ne _ _ (by decide : cA ≠ cB), Env.set_ne _ _ (by decide : cA ≠ cPos)]
            by_cases h1 : a = 1
            · have h2 : b ≠ 0 := fun h2 => hhit ⟨h1, h2⟩
              simp [h1, h2, show 0 < W by omega, h1W]
            · simp [h1, show 0 < W by omega, h1W]
          let ev5 := ev4.set cIdx (i + 1)
          have t5 : Exec [] W (.ifThenElse _ (.setVar cCnt (.bin .add (.var cCnt) (.lit 1))) .skip) ⟨ev4, hp, [], []⟩ ⟨ev4, hp, [], []⟩ 2 :=
            .ifFalse hc0 (.skip _)
          have t6 : Exec [] W (.setVar cIdx (.bin .add (.var cIdx) (.lit 1))) ⟨ev4, hp, [], []⟩ ⟨ev5, hp, [], []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev4, ev3, ev2, ev1,
              Env.set_ne _ _ (by decide : cIdx ≠ cB), Env.set_ne _ _ (by decide : cIdx ≠ cPos),
              Env.set_ne _ _ (by decide : cIdx ≠ cA), hie, show i < W by omega, h1W,
              show i + 1 < W by omega])
          obtain ⟨ev', k', hrec, hk', hcnt', hpres'⟩ := ih (i + 1) (by omega) cnt ev5 (by omega) (by omega)
            (by simp [ev5, ev4, ev3, ev2, ev1, hNe]) (by simp [ev5, ev4, ev3, ev2, ev1, hFAe])
            (by simp [ev5]) (by simp [ev5, ev4, ev3, ev2, ev1, hce])
          refine ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec,
            by omega, ?_, fun z h1' h2' h3' h4' h5' => by
              rw [hpres' z h1' h2' h3' h4' h5']
              simp [ev5, ev4, ev3, ev2, ev1, Env.set_ne _ _ h2', Env.set_ne _ _ h3',
                Env.set_ne _ _ h4', Env.set_ne _ _ h5']⟩
          rw [hcnt', hdrop, List.filter_cons, if_neg (by simp [hpred])]
    -- Pass 2: emit matching indices
    have hEmitLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
        i ≤ n → ev cN = n → ev cFArr = 0 → ev cIdx = i →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .less (.var cIdx) (.var cN))
            (.seq (.setVar cPos (.bin .add (.var cIdx) (.var cIdx)))
              (.seq (.load cA (.var cFArr) (.var cPos))
                (.seq (.setVar cPos (.bin .add (.var cPos) (.lit 1)))
                  (.seq (.load cB (.var cFArr) (.var cPos))
                    (.seq (.ifThenElse (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0)))
                        (.writeOut (.var cIdx)) .skip)
                      (.setVar cIdx (.bin .add (.var cIdx) (.lit 1)))))))))
            ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ ((List.range n).drop i |>.filter pred)⟩ steps ∧
          steps = 8 * (n - i) + 1 := by
      intro i
      induction hrem : n - i generalizing i with
      | zero =>
        intro ev out hi hNe _ hie; have hi' : i = n := by omega
        have hd : (List.range n).drop i = [] := List.drop_eq_nil_iff.mpr (by simp [hi'])
        rw [hd, List.filter_nil, List.append_nil]
        exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]), by simp⟩
      | succ d ih =>
        intro ev out hi hNe hFAe hie; have hi_lt : i < n := by omega
        have hc : evalExpr W ev (.bin .less (.var cIdx) (.var cN)) = some 1 := by
          simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
        have hg := flat_pairs_getElem flows i (by omega)
        let a := flows[i]'(by omega) |>.1; let b := flows[i]'(by omega) |>.2
        have haW : a < W := by
          have hm1 : a ∈ fFlat := by dsimp only [fFlat, a]; rw [← hg.1]; exact List.getElem_mem _
          have := hmem a (by simp [hm1]); omega
        have hbW : b < W := by
          have hm2 : b ∈ fFlat := by dsimp only [fFlat, b]; rw [← hg.2]; exact List.getElem_mem _
          have := hmem b (by simp [hm2]); omega
        have hgetD : flows.getD i (0, 0) = flows[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        let ev1 := ev.set cPos (i + i); let ev2 := ev1.set cA a
        let ev3 := ev2.set cPos (i + i + 1); let ev4 := ev3.set cB b; let ev5 := ev4.set cIdx (i + 1)
        have t1 : Exec [] W (.setVar cPos (.bin .add (.var cIdx) (.var cIdx))) ⟨ev, hp, [], out⟩ ⟨ev1, hp, [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
        have t2 : Exec [] W (.load cA (.var cFArr) (.var cPos)) ⟨ev1, hp, [], out⟩ ⟨ev2, hp, [], out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := cA) (blkE := .var cFArr) (idxE := .var cPos)
            (b := 0) (idx := 2 * i) (a := fFlat.toArray) ⟨ev1, hp, [], out⟩
            (by simp [evalExpr, ev1, hFAe, show 0 < W by omega])
            (by simp [evalExpr, ev1, show i + i = 2 * i by omega, show 2 * i < W by omega])
            (by simp [hp]) (by simpa [hfLen] using show 2 * i < 2 * flows.length by omega)
            (by change fFlat[2 * i]'(by omega) < W; dsimp only [fFlat]; rw [hg.1]; exact haW)
          have hget : fFlat.toArray[2 * i]'(by simpa [hfLen] using show 2 * i < 2 * flows.length by omega) = a := by
            change fFlat[2 * i]'(by omega) = a; dsimp only [fFlat, a]; exact hg.1
          simpa [ev2, hget] using h
        have t3 : Exec [] W (.setVar cPos (.bin .add (.var cPos) (.lit 1))) ⟨ev2, hp, [], out⟩ ⟨ev3, hp, [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, ev2, ev1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
        have t4 : Exec [] W (.load cB (.var cFArr) (.var cPos)) ⟨ev3, hp, [], out⟩ ⟨ev4, hp, [], out⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := cB) (blkE := .var cFArr) (idxE := .var cPos)
            (b := 0) (idx := 2 * i + 1) (a := fFlat.toArray) ⟨ev3, hp, [], out⟩
            (by simp [evalExpr, ev3, ev2, ev1, hFAe, show 0 < W by omega])
            (by simp [evalExpr, ev3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
            (by simp [hp]) (by simpa [hfLen] using show 2 * i + 1 < 2 * flows.length by omega)
            (by change fFlat[2 * i + 1]'(by omega) < W; dsimp only [fFlat]; rw [hg.2]; exact hbW)
          have hget : fFlat.toArray[2 * i + 1]'(by simpa [hfLen] using show 2 * i + 1 < 2 * flows.length by omega) = b := by
            change fFlat[2 * i + 1]'(by omega) = b; dsimp only [fFlat, b]; exact hg.2
          simpa [ev4, hget] using h
        have hdrop : (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
        by_cases hhit : a = 1 ∧ b = 0
        · have hpred : pred i = true := by simp only [pred]; rw [hgetD]; simp [a, b, hhit]
          have t5 : Exec [] W (.ifThenElse (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0)))
              (.writeOut (.var cIdx)) .skip) ⟨ev4, hp, [], out⟩ ⟨ev4, hp, [], out ++ [i]⟩ 2 :=
            .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, ev4, ev3, ev2, Env.set_self,
                Env.set_ne _ _ (by decide : cA ≠ cB), Env.set_ne _ _ (by decide : cA ≠ cPos),
                hhit.1, hhit.2, h1W, show 0 < W by omega])
              (by decide) (.writeOut _ (by simp [evalExpr, ev4, ev3, ev2, ev1,
                Env.set_ne _ _ (by decide : cIdx ≠ cB), Env.set_ne _ _ (by decide : cIdx ≠ cPos),
                Env.set_ne _ _ (by decide : cIdx ≠ cA), hie, show i < W by omega]))
          have t6 : Exec [] W (.setVar cIdx (.bin .add (.var cIdx) (.lit 1))) ⟨ev4, hp, [], out ++ [i]⟩ ⟨ev5, hp, [], out ++ [i]⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev4, ev3, ev2, ev1,
              Env.set_ne _ _ (by decide : cIdx ≠ cB), Env.set_ne _ _ (by decide : cIdx ≠ cPos),
              Env.set_ne _ _ (by decide : cIdx ≠ cA), hie, show i < W by omega, h1W,
              show i + 1 < W by omega])
          obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) ev5 (out ++ [i]) (by omega)
            (by simp [ev5, ev4, ev3, ev2, ev1, hNe]) (by simp [ev5, ev4, ev3, ev2, ev1, hFAe]) (by simp [ev5])
          have hout : out ++ [i] ++ ((List.range n).drop (i + 1) |>.filter pred) =
              out ++ ((List.range n).drop i |>.filter pred) := by
            rw [hdrop, List.filter_cons, if_pos hpred]; simp [List.append_assoc]
          rw [hout] at hrec
          exact ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec, by omega⟩
        · have hpred : pred i = false := by simp only [pred]; rw [hgetD]; simp [a, b, hhit]
          have hc0 : evalExpr W ev4 (.bin .and (.bin .eq (.var cA) (.lit 1)) (.bin .eq (.var cB) (.lit 0))) = some 0 := by
            simp only [evalExpr, evalBinOp, ev4, ev3, ev2, h1W, haW, hbW, show 0 < W by omega, ↓reduceIte,
              Option.bind_some, Env.set_self, Env.set_ne _ _ (by decide : cA ≠ cB), Env.set_ne _ _ (by decide : cA ≠ cPos)]
            by_cases h1 : a = 1
            · have h2 : b ≠ 0 := fun h2 => hhit ⟨h1, h2⟩; simp [h1, h2, show 0 < W by omega, h1W]
            · simp [h1, show 0 < W by omega, h1W]
          have t5 : Exec [] W (.ifThenElse _ (.writeOut (.var cIdx)) .skip) ⟨ev4, hp, [], out⟩ ⟨ev4, hp, [], out⟩ 2 :=
            .ifFalse hc0 (.skip _)
          have t6 : Exec [] W (.setVar cIdx (.bin .add (.var cIdx) (.lit 1))) ⟨ev4, hp, [], out⟩ ⟨ev5, hp, [], out⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, ev4, ev3, ev2, ev1,
              Env.set_ne _ _ (by decide : cIdx ≠ cB), Env.set_ne _ _ (by decide : cIdx ≠ cPos),
              Env.set_ne _ _ (by decide : cIdx ≠ cA), hie, show i < W by omega, h1W,
              show i + 1 < W by omega])
          obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) ev5 out (by omega)
            (by simp [ev5, ev4, ev3, ev2, ev1, hNe]) (by simp [ev5, ev4, ev3, ev2, ev1, hFAe]) (by simp [ev5])
          have hout : out ++ ((List.range n).drop (i + 1) |>.filter pred) =
              out ++ ((List.range n).drop i |>.filter pred) := by
            rw [hdrop, List.filter_cons, if_neg (by simp [hpred])]
          rw [hout] at hrec
          exact ⟨ev', _, .whileTrue hc (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec, by omega⟩
    let c0 := e11.set cCnt 0; let c1 := c0.set cIdx 0
    have u1 : Exec [] W (.setVar cCnt (.lit 0)) ⟨e11, hp, [], []⟩ ⟨c0, hp, [], []⟩ 1 := .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have u2 : Exec [] W (.setVar cIdx (.lit 0)) ⟨c0, hp, [], []⟩ ⟨c1, hp, [], []⟩ 1 := .setVar _ (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨c2, kC, uC, hkC, hCnt2, hpresC⟩ := hCountLoop 0 0 c1 (Nat.zero_le _) (le_refl _)
      (by simp [c1, c0, h11_N]) (by simp [c1, c0, h11_FA]) (by simp [c1]) (by simp [c1, c0])
    simp only [List.drop_zero, Nat.sub_zero, Nat.zero_add] at hCnt2 hkC
    have hcnt_le : ((List.range n).filter pred).length ≤ n := (List.length_filter_le _ _).trans (by simp)
    have h2_N : c2 cN = n := by rw [hpresC cN (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [c1, c0, h11_N]
    have h2_FA : c2 cFArr = 0 := by rw [hpresC cFArr (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [c1, c0, h11_FA]
    have u3 : Exec [] W (.writeOut (.var cN)) ⟨c2, hp, [], []⟩ ⟨c2, hp, [], [n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, h2_N, show n < W by omega])
    have u4 : Exec [] W (.writeOut (.var cCnt)) ⟨c2, hp, [], [n]⟩ ⟨c2, hp, [], [n, ((List.range n).filter pred).length]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hCnt2, show ((List.range n).filter pred).length < W by omega])
    have u5 : Exec [] W (.setVar cIdx (.lit 0)) ⟨c2, hp, [], [n, ((List.range n).filter pred).length]⟩
        ⟨c2.set cIdx 0, hp, [], [n, ((List.range n).filter pred).length]⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨c3, kE, uE, hkE⟩ := hEmitLoop 0 (c2.set cIdx 0) [n, ((List.range n).filter pred).length] (Nat.zero_le _)
      (by simp [h2_N]) (by simp [h2_FA]) (by simp)
    simp only [List.drop_zero, Nat.sub_zero] at uE hkE
    have hout : [n, ((List.range n).filter pred).length] ++ (List.range n).filter pred =
        Code.encode (Value := ℕ) (postCutOut ([1, n], (flag, D, flows, prices))) := by
      simp only [postCutOut, hflen, ↓reduceIte, code_pubCutOutput]
      have hflt := filter_range_eq_sort_cutSet n flows
      have hlenF : ((List.range n).filter pred).length =
          ({v : Fin n | flows.getD v.val (0, 0) = (1, 0)} : Set (Fin n)).toFinite.toFinset.card := by
        rw [show ((List.range n).filter pred) = _ from hflt, List.length_map, Finset.length_sort]
      rw [hlenF, show ((List.range n).filter pred) = _ from hflt]
    rw [hout] at uE
    refine ⟨_, _, .seq hPre (.ifTrue hcOk (by decide) (.seq u1 (.seq u2 (.seq uC (.seq u3 (.seq u4 (.seq u5 uE))))))),
      by omega, rfl, rfl⟩
  · have hc0 : evalExpr W e11 (.bin .and (.bin .eq (.var cValid) (.lit 1)) (.bin .eq (.var cFLen) (.var cN))) = some 0 := by
      simp only [evalExpr, evalBinOp, h11_V, h11_FL, h11_N, h1W, show v < W by omega,
        show flows.length < W by omega, show n < W by omega, ↓reduceIte, Option.bind_some]
      by_cases h1 : v = 1
      · have h2 : flows.length ≠ n := fun h2 => hok ⟨h1, h2⟩; simp [h1, h2, show 0 < W by omega, h1W]
      · simp [h1, show 0 < W by omega, h1W]
    have w1 : Exec [] W (.writeOut (.lit 0)) ⟨e11, hp, [], []⟩ ⟨e11, hp, [], [0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have w2 : Exec [] W (.writeOut (.lit 0)) ⟨e11, hp, [], [0]⟩ ⟨e11, hp, [], [0, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hout : [0, 0] = Code.encode (Value := ℕ) (postCutOut ([v, n], (flag, D, flows, prices))) := by
      rcases hv01 with rfl | rfl
      · simp [postCutOut, code_pubCutOutput]
      · have hne : flows.length ≠ n := fun h => hok ⟨rfl, h⟩
        simp [postCutOut, hne, code_pubCutOutput]
    rw [hout] at w2
    refine ⟨_, _, .seq hPre (.ifFalse hc0 (.seq w1 w2)), by omega, rfl, rfl⟩

/-! ## 4. Log-padded stream wrapper (`PaddedInnerOut`) and `Certificate.padOutput` -/

/-- Self-delimiting log-padded encoding of a single natural `v`: `v` followed by `Nat.log 2 v` zeros. -/
def padWord (v : ℕ) : List ℕ := v :: List.replicate (Nat.log 2 v) 0

/-- Self-delimiting log-padded encoding of a stream of naturals. -/
def padStream (xs : List ℕ) : List ℕ := xs.flatMap padWord

@[simp] theorem padWord_length (v : ℕ) : (padWord v).length = Nat.log 2 v + 1 := by
  simp [padWord]

@[simp] theorem padStream_nil : padStream [] = [] := rfl

theorem padStream_cons (v : ℕ) (xs : List ℕ) :
    padStream (v :: xs) = padWord v ++ padStream xs := rfl

theorem padStream_append (xs ys : List ℕ) :
    padStream (xs ++ ys) = padStream xs ++ padStream ys := by
  simp [padStream]

theorem padStream_length_ge (xs : List ℕ) : xs.length ≤ (padStream xs).length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    rw [padStream_cons, List.length_append, padWord_length, List.length_cons]
    omega

theorem mem_padStream_of_mem {xs : List ℕ} {w : ℕ} (hw : w ∈ xs) : w ∈ padStream xs := by
  rw [padStream, List.mem_flatMap]
  exact ⟨w, hw, by simp [padWord]⟩

theorem padStream_mem {xs : List ℕ} {w : ℕ} (hw : w ∈ padStream xs) : w = 0 ∨ w ∈ xs := by
  rw [padStream, List.mem_flatMap] at hw
  rcases hw with ⟨x, hx, hw'⟩
  simp only [padWord, List.mem_cons, List.mem_replicate] at hw'
  rcases hw' with rfl | ⟨_, rfl⟩
  · exact Or.inr hx
  · exact Or.inl rfl

/-- Wrapper around `InnerOut` whose `Code` encoding pads every word `v` with `Nat.log 2 v`
trailing zeros, enabling `postOptProg` to perform reduced-rational GCDs in linear time in its
input stream length. -/
structure PaddedInnerOut where
  out : InnerOut

private def encodePadNat {V : Type*} [Code ℕ V] (v : ℕ) : List V :=
  Code.encode (Value := V) v ++ (List.replicate (Nat.log 2 v) (0 : ℕ)).flatMap (Code.encode (Value := V))

private def decodePadNat {V : Type*} [Code ℕ V] (s : ℕ → V) : ℕ × (ℕ → V) :=
  let (v, s₁) := Code.decode (α := ℕ) s
  let (_, s₂) := Code.decodeMany (α := ℕ) (Nat.log 2 v) s₁
  (v, s₂)

private def encodePadPair {V : Type*} [Code ℕ V] (p : ℕ × ℕ) : List V :=
  encodePadNat p.1 ++ encodePadNat p.2

private def decodePadPair {V : Type*} [Code ℕ V] (s : ℕ → V) : (ℕ × ℕ) × (ℕ → V) :=
  let (a, s₁) := decodePadNat s
  let (b, s₂) := decodePadNat s₁
  ((a, b), s₂)

private def decodePadPairs {V : Type*} [Code ℕ V] : ℕ → (ℕ → V) → List (ℕ × ℕ) × (ℕ → V)
  | 0, s => ([], s)
  | n + 1, s =>
    let (p, s₁) := decodePadPair s
    let (ps, s₂) := decodePadPairs n s₁
    (p :: ps, s₂)

private def encodePadPairList {V : Type*} [Code ℕ V] (ps : List (ℕ × ℕ)) : List V :=
  encodePadNat ps.length ++ ps.flatMap encodePadPair

private def decodePadPairList {V : Type*} [Code ℕ V] (s : ℕ → V) : List (ℕ × ℕ) × (ℕ → V) :=
  let (n, s₁) := decodePadNat s
  decodePadPairs n s₁

instance instCodePaddedInnerOut {V : Type*} [Code ℕ V] : Code PaddedInnerOut V where
  encode p :=
    encodePadNat p.out.1 ++ encodePadNat p.out.2.1 ++
    encodePadPairList p.out.2.2.1 ++ encodePadPairList p.out.2.2.2
  decode s :=
    let (flag, s₁) := decodePadNat s
    let (D, s₂) := decodePadNat s₁
    let (flows, s₃) := decodePadPairList s₂
    let (prices, s₄) := decodePadPairList s₃
    (⟨(flag, D, flows, prices)⟩, s₄)

private theorem encodePadNat_nat (v : ℕ) : encodePadNat (V := ℕ) v = padWord v := by
  unfold encodePadNat padWord
  change [v] ++ (List.replicate (Nat.log 2 v) 0).flatMap (fun x => [x]) = _
  simp

private theorem encodePadPairList_nat (ps : List (ℕ × ℕ)) :
    encodePadPairList (V := ℕ) ps =
      padWord ps.length ++ padStream (ps.map fun p => [p.1, p.2]).flatten := by
  unfold encodePadPairList
  rw [encodePadNat_nat]
  congr 1
  induction ps with
  | nil => simp [padStream]
  | cons p tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encodePadPair, encodePadNat_nat,
      padStream_cons, padStream_append, padStream_nil, List.append_nil, List.append_assoc, ih]

theorem code_paddedInnerOut (p : PaddedInnerOut) :
    Code.encode (Value := ℕ) p = padStream (Code.encode (Value := ℕ) p.out) := by
  rcases p with ⟨⟨flag, D, flows, prices⟩⟩
  change encodePadNat (V := ℕ) flag ++ encodePadNat (V := ℕ) D ++
    encodePadPairList (V := ℕ) flows ++ encodePadPairList (V := ℕ) prices = _
  rw [code_innerOut, encodePadNat_nat, encodePadNat_nat, encodePadPairList_nat, encodePadPairList_nat]
  simp only [padStream_append, padStream_cons, padStream_nil, List.append_nil, List.append_assoc]

private theorem encodePadNat_bv (w v : ℕ) (hw : 1 ≤ w) (hv : v < 2 ^ w) :
    encodePadNat (V := BitVec w) v = encodeWordStream w (encodePadNat (V := ℕ) v) := by
  unfold encodePadNat
  rw [encodeWordStream_append,
    WordCodeCompat.encode_eq (α := ℕ) w v hw (by simpa [Code.encode] using hv)]
  congr 1
  have hrep : ∀ k, (List.replicate k (0 : ℕ)).flatMap (Code.encode (Value := BitVec w)) =
      encodeWordStream w ((List.replicate k (0 : ℕ)).flatMap (Code.encode (Value := ℕ))) := by
    intro k; induction k with
    | zero => simp [encodeWordStream]
    | succ k ih =>
      simp only [List.replicate_succ, List.flatMap_cons, encodeWordStream_append, ih]
      rw [WordCodeCompat.encode_eq (α := ℕ) w 0 hw (by simp [Code.encode])]
  exact hrep _

private theorem encodePadPairList_bv (w : ℕ) (ps : List (ℕ × ℕ)) (hw : 1 ≤ w)
    (hps : ∀ n ∈ encodePadPairList (V := ℕ) ps, n < 2 ^ w) :
    encodePadPairList (V := BitVec w) ps = encodeWordStream w (encodePadPairList (V := ℕ) ps) := by
  unfold encodePadPairList at hps ⊢
  rw [encodeWordStream_append]
  have hlen : ps.length < 2 ^ w := hps ps.length (List.mem_append_left _ (by rw [encodePadNat_nat]; simp [padWord]))
  rw [encodePadNat_bv w ps.length hw hlen]
  congr 1
  have hmem : ∀ p ∈ ps, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := fun p hp =>
    ⟨hps p.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp [encodePadPair, encodePadNat_nat, padWord]⟩)),
     hps p.2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp [encodePadPair, encodePadNat_nat, padWord]⟩))⟩
  clear hps hlen
  induction ps with
  | nil => simp [encodeWordStream]
  | cons p tl ih =>
    have hp := hmem p List.mem_cons_self
    simp only [List.flatMap_cons, encodeWordStream_append, encodePadPair]
    rw [encodePadNat_bv w p.1 hw hp.1, encodePadNat_bv w p.2 hw hp.2,
      ih fun q hq => hmem q (List.mem_cons_of_mem _ hq)]

private theorem decodeMany_nat_prepend (w : ℕ) (xs : List ℕ) (rest : ℕ → BitVec w) (hw : 1 ≤ w)
    (hxs : ∀ n ∈ xs, n < 2 ^ w) :
    Code.decodeMany (α := ℕ) xs.length
      (prependStream (xs.flatMap (Code.encode (Value := BitVec w))) rest) = (xs, rest) := by
  induction xs with
  | nil => simp [Code.decodeMany]
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, Code.decodeMany]
    rw [prependStream_append,
      WordCodeCompat.decode_prepend (α := ℕ) w x _ hw (by simpa [Code.encode] using hxs x List.mem_cons_self)]
    dsimp only
    rw [ih fun y hy => hxs y (List.mem_cons_of_mem x hy)]

private theorem decodePadNat_prepend (w v : ℕ) (rest : ℕ → BitVec w) (hw : 1 ≤ w) (hv : v < 2 ^ w) :
    decodePadNat (prependStream (encodePadNat (V := BitVec w) v) rest) = (v, rest) := by
  unfold decodePadNat encodePadNat
  rw [prependStream_append,
    WordCodeCompat.decode_prepend (α := ℕ) w v _ hw (by simpa [Code.encode] using hv)]
  dsimp only
  have hrep := decodeMany_nat_prepend w (List.replicate (Nat.log 2 v) (0 : ℕ)) rest hw (fun n hn => by
    have : n = 0 := List.eq_of_mem_replicate hn; subst this; positivity)
  simp only [List.length_replicate] at hrep
  rw [hrep]

private theorem decodePadPairs_prepend (w : ℕ) (ps : List (ℕ × ℕ)) (rest : ℕ → BitVec w) (hw : 1 ≤ w)
    (hps : ∀ p ∈ ps, p.1 < 2 ^ w ∧ p.2 < 2 ^ w) :
    decodePadPairs ps.length (prependStream (ps.flatMap (encodePadPair (V := BitVec w))) rest) = (ps, rest) := by
  induction ps with
  | nil => simp [decodePadPairs]
  | cons p tl ih =>
    have hp := hps p List.mem_cons_self
    simp only [List.length_cons, List.flatMap_cons, decodePadPairs, encodePadPair, decodePadPair]
    rw [prependStream_append, prependStream_append,
      decodePadNat_prepend w p.1 _ hw hp.1, decodePadNat_prepend w p.2 _ hw hp.2]
    dsimp only
    rw [ih fun q hq => hps q (List.mem_cons_of_mem _ hq)]

private theorem decodePadPairList_prepend (w : ℕ) (ps : List (ℕ × ℕ)) (rest : ℕ → BitVec w) (hw : 1 ≤ w)
    (hps : ∀ n ∈ encodePadPairList (V := ℕ) ps, n < 2 ^ w) :
    decodePadPairList (prependStream (encodePadPairList (V := BitVec w) ps) rest) = (ps, rest) := by
  have hlen : ps.length < 2 ^ w := hps ps.length (List.mem_append_left _ (by rw [encodePadNat_nat]; simp [padWord]))
  have hmem : ∀ p ∈ ps, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := fun p hp =>
    ⟨hps p.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp [encodePadPair, encodePadNat_nat, padWord]⟩)),
     hps p.2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp [encodePadPair, encodePadNat_nat, padWord]⟩))⟩
  unfold decodePadPairList encodePadPairList
  rw [prependStream_append, decodePadNat_prepend w ps.length _ hw hlen]
  exact decodePadPairs_prepend w ps rest hw hmem

instance instWordCodeCompatPaddedInnerOut : WordCodeCompat PaddedInnerOut where
  encode_eq w p hw hp := by
    rcases p with ⟨⟨flag, D, flows, prices⟩⟩
    change encodePadNat (V := BitVec w) flag ++ encodePadNat (V := BitVec w) D ++
      encodePadPairList (V := BitVec w) flows ++ encodePadPairList (V := BitVec w) prices =
      encodeWordStream w (encodePadNat (V := ℕ) flag ++ encodePadNat (V := ℕ) D ++
        encodePadPairList (V := ℕ) flows ++ encodePadPairList (V := ℕ) prices)
    have hfl : flag < 2 ^ w := hp flag (by change flag ∈ _ ++ _ ++ _ ++ _; simp [encodePadNat_nat, padWord])
    have hD : D < 2 ^ w := hp D (by change D ∈ _ ++ _ ++ _ ++ _; simp [encodePadNat_nat, padWord])
    have hF : ∀ n ∈ encodePadPairList (V := ℕ) flows, n < 2 ^ w := fun n hn =>
      hp n (by change n ∈ _ ++ _ ++ _ ++ _; simp [hn])
    have hP : ∀ n ∈ encodePadPairList (V := ℕ) prices, n < 2 ^ w := fun n hn =>
      hp n (by change n ∈ _ ++ _ ++ _ ++ _; simp [hn])
    simp only [encodeWordStream_append]
    rw [encodePadNat_bv w flag hw hfl, encodePadNat_bv w D hw hD,
      encodePadPairList_bv w flows hw hF, encodePadPairList_bv w prices hw hP]
  decode_prepend w p rest hw hp := by
    rcases p with ⟨⟨flag, D, flows, prices⟩⟩
    have hfl : flag < 2 ^ w := hp flag (by change flag ∈ _ ++ _ ++ _ ++ _; simp [encodePadNat_nat, padWord])
    have hD : D < 2 ^ w := hp D (by change D ∈ _ ++ _ ++ _ ++ _; simp [encodePadNat_nat, padWord])
    have hF : ∀ n ∈ encodePadPairList (V := ℕ) flows, n < 2 ^ w := fun n hn =>
      hp n (by change n ∈ _ ++ _ ++ _ ++ _; simp [hn])
    have hP : ∀ n ∈ encodePadPairList (V := ℕ) prices, n < 2 ^ w := fun n hn =>
      hp n (by change n ∈ _ ++ _ ++ _ ++ _; simp [hn])
    simp only [Code.decode, Code.encode, instCodePaddedInnerOut, List.append_assoc, prependStream_append]
    rw [decodePadNat_prepend w flag _ hw hfl, decodePadNat_prepend w D _ hw hD,
      decodePadPairList_prepend w flows _ hw hF, decodePadPairList_prepend w prices _ hw hP]

theorem inputMetric_le_padded (md : List ℕ) (o : InnerOut) :
    inputMetric (md, o) ≤ inputMetric (md, PaddedInnerOut.mk o) := by
  have henc1 : Code.encode (Value := ℕ) (md, o) = Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) o := rfl
  have henc2 : Code.encode (Value := ℕ) (md, PaddedInnerOut.mk o) =
      Code.encode (Value := ℕ) md ++ padStream (Code.encode (Value := ℕ) o) := by
    change Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) (PaddedInnerOut.mk o) = _
    rw [code_paddedInnerOut]
  refine inputMetric_le_of_bounds (md, o) ?_ ?_
  · have hlen2 := length_le_inputMetric (md, PaddedInnerOut.mk o)
    rw [henc1, List.length_append]
    rw [henc2, List.length_append] at hlen2
    have := padStream_length_ge (Code.encode (Value := ℕ) o)
    omega
  · intro w hw
    rw [henc1, List.mem_append] at hw
    apply le_inputMetric (md, PaddedInnerOut.mk o)
    rw [henc2, List.mem_append]
    rcases hw with h | h
    · exact Or.inl h
    · exact Or.inr (mem_padStream_of_mem h)

/-- Replace a single `.writeOut e` with writing `v := e` followed by `Nat.log 2 v` zeros,
using fresh local variables `vVal` and `vCur`. -/
def padWrite (vVal vCur : Var) (e : Expr) : Stmt :=
  .seq (.setVar vVal e)
    (.seq (.writeOut (.var vVal))
      (.seq (.setVar vCur (.var vVal))
        (.whileLoop (.bin .less (.lit 1) (.var vCur))
          (.seq (.setVar vCur (.bin .div (.var vCur) (.lit 2)))
            (.writeOut (.lit 0))))))

/-- Transform every `.writeOut` in `s` into `padWrite L (L + 1)`. -/
def padStmt (L : ℕ) : Stmt → Stmt
  | .skip => .skip
  | .seq s₁ s₂ => .seq (padStmt L s₁) (padStmt L s₂)
  | .setVar dst e => .setVar dst e
  | .alloc dst lenE initE => .alloc dst lenE initE
  | .load dst blkE idxE => .load dst blkE idxE
  | .store blkE idxE valE => .store blkE idxE valE
  | .lenOf dst blkE => .lenOf dst blkE
  | .ifThenElse c t f => .ifThenElse c (padStmt L t) (padStmt L f)
  | .whileLoop c b => .whileLoop c (padStmt L b)
  | .call rets fn args => .call rets fn args
  | .withArena b => .withArena (padStmt L b)
  | .readIn dst => .readIn dst
  | .writeOut e => padWrite L (L + 1) e

def padProc (pr : Proc) : Proc :=
  { pr with numLocals := pr.numLocals + 2, body := padStmt pr.numLocals pr.body }

def padProg (p : Prog) : Prog :=
  { procs := p.procs.map padProc
    mainLocals := p.mainLocals + 2
    main := padStmt p.mainLocals p.main }

private theorem padStmt_maxVar (L : ℕ) (s : Stmt) (hs : s.maxVar ≤ L) :
    (padStmt L s).maxVar ≤ L + 2 := by
  induction s with
  | skip => simp [padStmt, Stmt.maxVar]
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.maxVar, max_le_iff] at hs
    simp only [padStmt, Stmt.maxVar, max_le_iff]
    exact ⟨ih₁ hs.1, ih₂ hs.2⟩
  | setVar _ _ | alloc _ _ _ | load _ _ _ | store _ _ _ | lenOf _ _ | call _ _ _ | readIn _ =>
    simpa [padStmt] using le_trans hs (by omega)
  | ifThenElse c t f iht ihf =>
    simp only [Stmt.maxVar, max_le_iff] at hs
    simp only [padStmt, Stmt.maxVar, max_le_iff]
    exact ⟨by omega, iht hs.2.1, ihf hs.2.2⟩
  | whileLoop c b ih =>
    simp only [Stmt.maxVar, max_le_iff] at hs
    simp only [padStmt, Stmt.maxVar, max_le_iff]
    exact ⟨by omega, ih hs.2⟩
  | withArena b ih =>
    exact ih hs
  | writeOut e =>
    simp only [padStmt, padWrite, Stmt.maxVar, Expr.maxVar] at hs ⊢
    omega

private theorem padStmt_wfCalls (procs : List Proc) (L : ℕ) (s : Stmt) (hwf : s.wfCalls procs) :
    (padStmt L s).wfCalls (procs.map padProc) := by
  induction s with
  | skip | setVar _ _ | alloc _ _ _ | load _ _ _ | store _ _ _ | lenOf _ _ | readIn _ =>
    trivial
  | writeOut _ =>
    simp [padStmt, padWrite, Stmt.wfCalls]
  | seq s₁ s₂ ih₁ ih₂ => exact ⟨ih₁ hwf.1, ih₂ hwf.2⟩
  | ifThenElse _ _ _ iht ihf => exact ⟨iht hwf.1, ihf hwf.2⟩
  | whileLoop _ _ ih | withArena _ ih => exact ih hwf
  | call rets fn args =>
    obtain ⟨hfn, ha, hr⟩ := hwf
    refine ⟨by simpa using hfn, ?_, ?_⟩
    · simpa [padProc] using ha
    · simpa [padProc] using hr

theorem padProg_wf {p : Prog} (hwf : p.wf) : (padProg p).wf := by
  refine ⟨padStmt_maxVar p.mainLocals p.main hwf.1, padStmt_wfCalls p.procs p.mainLocals p.main hwf.2.1, ?_⟩
  intro pr hpr
  dsimp only [padProg] at hpr
  rw [List.mem_map] at hpr
  rcases hpr with ⟨pr₀, hpr₀, rfl⟩
  obtain ⟨⟨hmax, hpar, hret⟩, hcalls⟩ := hwf.2.2 pr₀ hpr₀
  refine ⟨⟨padStmt_maxVar pr₀.numLocals pr₀.body hmax,
    fun v hv => lt_trans (hpar v hv) (Nat.lt_add_of_pos_right (by decide)),
    fun v hv => lt_trans (hret v hv) (Nat.lt_add_of_pos_right (by decide))⟩,
    padStmt_wfCalls p.procs pr₀.numLocals pr₀.body hcalls⟩

private theorem evalExpr_agree {W L : ℕ} {env env' : Env} {e : Expr}
    (he : e.maxVar ≤ L) (hag : ∀ z < L, env' z = env z) :
    evalExpr W env' e = evalExpr W env e := by
  induction e with
  | lit _ => rfl
  | var x =>
    simp only [Expr.maxVar] at he
    simp [evalExpr, hag x (by omega)]
  | bin op e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.maxVar, max_le_iff] at he
    simp [evalExpr, ih₁ he.1, ih₂ he.2]

private theorem evalExprs_agree {W L : ℕ} {env env' : Env} {es : List Expr}
    (hes : es.foldl (fun acc e => max acc e.maxVar) 0 ≤ L)
    (hag : ∀ z < L, env' z = env z) :
    evalExprs W env' es = evalExprs W env es := by
  have hfold : ∀ (l : List Expr) (acc : ℕ),
      l.foldl (fun acc e => max acc e.maxVar) acc ≤ L → ∀ e ∈ l, e.maxVar ≤ L := by
    intro l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons a t ih =>
      intro acc hle e he
      have hge : ∀ (l' : List Expr) (x : ℕ), x ≤ l'.foldl (fun acc e => max acc e.maxVar) x := by
        intro l'; induction l' with
        | nil => intro _; exact le_rfl
        | cons _ _ ih' => intro x; exact le_trans (le_max_left _ _) (ih' _)
      rcases List.mem_cons.mp he with rfl | ht
      · exact le_trans (le_max_right acc e.maxVar) (le_trans (hge t _) hle)
      · exact ih _ hle e ht
  have hall := hfold es 0 hes
  clear hes hfold
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [evalExprs, evalExpr_agree (hall e List.mem_cons_self) hag,
      ih fun e' he' => hall e' (List.mem_cons_of_mem _ he')]

private theorem padWrite_exec {procs : List Proc} {W L v : ℕ} {e : Expr} {st : State}
    (hW : 2 < W) (he : evalExpr W st.env e = some v) :
    ∃ env' k,
      Exec procs W (padWrite L (L + 1) e) st
        ⟨env', st.heap, st.inStream, st.outStream ++ padWord v⟩ k ∧
      k = 3 * Nat.log 2 v + 4 ∧
      (∀ z < L, env' z = st.env z) := by
  have hvW : v < W := evalExpr_lt he
  have h1W : 1 < W := by omega
  let env1 := st.env.set L v
  let env2 := env1.set (L + 1) v
  have hs1 : Exec procs W (.setVar L e) st ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ he
  have hs2 : Exec procs W (.writeOut (.var L)) ⟨env1, st.heap, st.inStream, st.outStream⟩
      ⟨env1, st.heap, st.inStream, st.outStream ++ [v]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, env1, hvW])
  have hs3 : Exec procs W (.setVar (L + 1) (.var L))
      ⟨env1, st.heap, st.inStream, st.outStream ++ [v]⟩
      ⟨env2, st.heap, st.inStream, st.outStream ++ [v]⟩ 1 :=
    .setVar _ (by simp [evalExpr, env1, hvW])
  have hloop : ∀ (c : ℕ) (env : Env) (out : List ℕ),
      c < W → env (L + 1) = c →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.lit 1) (.var (L + 1)))
          (.seq (.setVar (L + 1) (.bin .div (.var (L + 1)) (.lit 2)))
            (.writeOut (.lit 0))))
          ⟨env, st.heap, st.inStream, out⟩
          ⟨env', st.heap, st.inStream, out ++ List.replicate (Nat.log 2 c) 0⟩ k ∧
        k = 3 * Nat.log 2 c + 1 ∧
        (∀ z, z ≠ L + 1 → env' z = env z) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro env out hcW hce
      by_cases h1 : 1 < c
      · have hlog_eq : Nat.log 2 c = Nat.log 2 (c / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) (by omega)
        have hcond : evalExpr W env (.bin .less (.lit 1) (.var (L + 1))) = some 1 := by
          simp [evalExpr, evalBinOp, hce, hcW, h1W, h1]
        let env' := env.set (L + 1) (c / 2)
        have hdiv : Exec procs W (.setVar (L + 1) (.bin .div (.var (L + 1)) (.lit 2)))
            ⟨env, st.heap, st.inStream, out⟩ ⟨env', st.heap, st.inStream, out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hce, hcW, hW])
        have hwr : Exec procs W (.writeOut (.lit 0))
            ⟨env', st.heap, st.inStream, out⟩ ⟨env', st.heap, st.inStream, out ++ [0]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, show 0 < W by omega])
        obtain ⟨envF, kF, hrec, hkF, hpres⟩ := ih (c / 2) (Nat.div_lt_self (by omega) (by decide))
          env' (out ++ [0]) (lt_of_le_of_lt (Nat.div_le_self _ _) hcW) (by simp [env'])
        have hrep : out ++ [0] ++ List.replicate (Nat.log 2 (c / 2)) 0 =
            out ++ List.replicate (Nat.log 2 c) 0 := by
          rw [hlog_eq, List.replicate_succ, List.append_assoc]; rfl
        rw [hrep] at hrec
        refine ⟨envF, 1 + (1 + 1) + kF, .whileTrue hcond (by decide) (.seq hdiv hwr) hrec,
          by omega, fun z hz => by rw [hpres z hz]; simp [env', Env.set_ne _ _ hz]⟩
      · have hlog0 : Nat.log 2 c = 0 := Nat.log_eq_zero_iff.mpr (.inl (by omega))
        rw [hlog0, List.replicate_zero, List.append_nil]
        exact ⟨env, 1, .whileFalse (by simp [evalExpr, evalBinOp, hce, hcW, h1W, h1]),
          by simp, fun _ _ => rfl⟩
  obtain ⟨envF, kL, hL, hkL, hpresL⟩ := hloop v env2 (st.outStream ++ [v]) hvW (by simp [env2])
  have hout : st.outStream ++ [v] ++ List.replicate (Nat.log 2 v) 0 = st.outStream ++ padWord v := by
    simp [padWord, List.append_assoc]
  rw [hout] at hL
  refine ⟨envF, 1 + (1 + (1 + kL)), .seq hs1 (.seq hs2 (.seq hs3 hL)), by omega, fun z hz => ?_⟩
  rw [hpresL z (by omega)]
  simp [env2, env1, Env.set_ne _ _ (show z ≠ L + 1 by omega), Env.set_ne _ _ (show z ≠ L by omega)]

private theorem setMany_agree {L : ℕ} {env₁ env₂ : Env} (xs : List Var) (vs : List ℕ)
    (hag : ∀ z < L, env₁ z = env₂ z) :
    ∀ z < L, env₁.setMany xs vs z = env₂.setMany xs vs z := by
  induction xs generalizing env₁ env₂ vs with
  | nil => exact hag
  | cons x xs ih =>
    cases vs with
    | nil => exact hag
    | cons v vs =>
      refine ih vs fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [Env.set_ne _ _ hzx, hag z hz]

private theorem padStmt_exec {procs : List Proc} {W : ℕ} {s : Stmt} {st₀ st₁ : State} {k : ℕ}
    (hprocs : ∀ pr ∈ procs, pr.wfVars) (hW : 2 < W)
    (h : Exec procs W s st₀ st₁ k) :
    ∀ {L : ℕ} {env₀' : Env} {pref : List ℕ},
      s.maxVar ≤ L → (∀ z < L, env₀' z = st₀.env z) →
      ∃ env₁' k',
        Exec (procs.map padProc) W (padStmt L s)
          ⟨env₀', st₀.heap, st₀.inStream, pref ++ padStream st₀.outStream⟩
          ⟨env₁', st₁.heap, st₁.inStream, pref ++ padStream st₁.outStream⟩ k' ∧
        k' ≤ (3 * Nat.log 2 W + 4) * k ∧
        (∀ z < L, env₁' z = st₁.env z) := by
  induction h with
  | skip st =>
    intro L env₀' pref _ hag
    exact ⟨env₀', 1, .skip _, by omega, hag⟩
  | @seq s₁ s₂ st₀ st₁ st₂ k₁ k₂ _ _ ih₁ ih₂ =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    obtain ⟨env₁', k₁', h₁, hk₁, hag₁⟩ := ih₁ hmax.1 hag
    obtain ⟨env₂', k₂', h₂, hk₂, hag₂⟩ := ih₂ hmax.2 hag₁
    refine ⟨env₂', k₁' + k₂', .seq h₁ h₂, ?_, hag₂⟩
    have : (3 * Nat.log 2 W + 4) * (k₁ + k₂) =
        (3 * Nat.log 2 W + 4) * k₁ + (3 * Nat.log 2 W + 4) * k₂ := by ring
    omega
  | @setVar x e v st he =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have he' : evalExpr W env₀' e = some v := (evalExpr_agree hmax.2 hag).trans he
    refine ⟨env₀'.set x v, 1, .setVar _ he', by omega, fun z hz => ?_⟩
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [Env.set_ne _ _ hzx, hag z hz]
  | @alloc dst lenE initE len init st hlen hinit hcap =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hlen' : evalExpr W env₀' lenE = some len := (evalExpr_agree hmax.2.1 hag).trans hlen
    have hinit' : evalExpr W env₀' initE = some init := (evalExpr_agree hmax.2.2 hag).trans hinit
    refine ⟨env₀'.set dst st.heap.length, len + 1, .alloc _ hlen' hinit' hcap, ?_, fun z hz => ?_⟩
    · exact Nat.le_mul_of_pos_left _ (by omega)
    · by_cases hzd : z = dst
      · subst hzd; simp
      · simp [Env.set_ne _ _ hzd, hag z hz]
  | @load dst blkE idxE b idx a st hb hi hget hidx hlt =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hb' : evalExpr W env₀' blkE = some b := (evalExpr_agree hmax.2.1 hag).trans hb
    have hi' : evalExpr W env₀' idxE = some idx := (evalExpr_agree hmax.2.2 hag).trans hi
    refine ⟨env₀'.set dst a[idx], 1,
      Exec.load ⟨env₀', st.heap, st.inStream, pref ++ padStream st.outStream⟩ hb' hi' hget hidx hlt,
      by omega, fun z hz => ?_⟩
    by_cases hzd : z = dst
    · subst hzd; simp
    · simp [Env.set_ne _ _ hzd, hag z hz]
  | @store blkE idxE valE b idx v a st hb hi hv hget hidx =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hb' : evalExpr W env₀' blkE = some b := (evalExpr_agree hmax.1 hag).trans hb
    have hi' : evalExpr W env₀' idxE = some idx := (evalExpr_agree hmax.2.1 hag).trans hi
    have hv' : evalExpr W env₀' valE = some v := (evalExpr_agree hmax.2.2 hag).trans hv
    exact ⟨env₀', 1,
      Exec.store ⟨env₀', st.heap, st.inStream, pref ++ padStream st.outStream⟩ hb' hi' hv' hget hidx,
      by omega, hag⟩
  | @lenOf dst blkE b a st hb hget hlt =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hb' : evalExpr W env₀' blkE = some b := (evalExpr_agree hmax.2 hag).trans hb
    refine ⟨env₀'.set dst a.size, 1, .lenOf _ hb' hget hlt, by omega, fun z hz => ?_⟩
    by_cases hzd : z = dst
    · subst hzd; simp
    · simp [Env.set_ne _ _ hzd, hag z hz]
  | @ifTrue c t f v st₀ st₁ k hc hne _ ih =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hc' : evalExpr W env₀' c = some v := (evalExpr_agree hmax.1 hag).trans hc
    obtain ⟨env₁', k', h', hk', hag'⟩ := ih hmax.2.1 hag
    refine ⟨env₁', k' + 1, .ifTrue hc' hne h', ?_, hag'⟩
    have : (3 * Nat.log 2 W + 4) * (k + 1) = (3 * Nat.log 2 W + 4) * k + (3 * Nat.log 2 W + 4) := by ring
    omega
  | @ifFalse c t f st₀ st₁ k hc _ ih =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hc' : evalExpr W env₀' c = some 0 := (evalExpr_agree hmax.1 hag).trans hc
    obtain ⟨env₁', k', h', hk', hag'⟩ := ih hmax.2.2 hag
    refine ⟨env₁', k' + 1, .ifFalse hc' h', ?_, hag'⟩
    have : (3 * Nat.log 2 W + 4) * (k + 1) = (3 * Nat.log 2 W + 4) * k + (3 * Nat.log 2 W + 4) := by ring
    omega
  | @whileFalse c body st hc =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hc' : evalExpr W env₀' c = some 0 := (evalExpr_agree hmax.1 hag).trans hc
    exact ⟨env₀', 1, .whileFalse hc', by omega, hag⟩
  | @whileTrue c body v st₀ st₁ st₂ k₁ k₂ hc hne _ _ ih₁ ih₂ =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hc' : evalExpr W env₀' c = some v := (evalExpr_agree hmax.1 hag).trans hc
    obtain ⟨env₁', k₁', h₁, hk₁, hag₁⟩ := ih₁ hmax.2 hag
    obtain ⟨env₂', k₂', h₂, hk₂, hag₂⟩ := ih₂ (by simp [Stmt.maxVar, hmax.1, hmax.2]) hag₁
    refine ⟨env₂', 1 + k₁' + k₂', .whileTrue hc' hne h₁ h₂, ?_, hag₂⟩
    have : (3 * Nat.log 2 W + 4) * (1 + k₁ + k₂) =
        (3 * Nat.log 2 W + 4) + (3 * Nat.log 2 W + 4) * k₁ + (3 * Nat.log 2 W + 4) * k₂ := by ring
    omega
  | @call rets fn args argVals pr st₀ st₁ k hpid hargs hplen hretlen _ hret ih =>
    intro L env₀' pref hmax hag
    simp only [Stmt.maxVar, max_le_iff] at hmax
    have hpr_mem : pr ∈ procs := List.mem_of_getElem? hpid
    obtain ⟨hpr_max, _, hpr_ret⟩ := hprocs pr hpr_mem
    have hpid' : (procs.map padProc)[fn]? = some (padProc pr) := by
      rw [List.getElem?_map, hpid]; rfl
    have hargs' : evalExprs W env₀' args = some argVals := (evalExprs_agree hmax.2 hag).trans hargs
    obtain ⟨env₁', k', h', hk', hag'⟩ := ih hpr_max (pref := pref) (env₀' := Env.empty.setMany pr.params argVals) (fun _ _ => rfl)
    have hret_map : pr.returns.map env₁' = pr.returns.map st₁.env :=
      List.map_congr_left fun r hr => hag' r (hpr_ret r hr)
    have hret_lt : ∀ r ∈ (padProc pr).returns, env₁' r < W := fun r hr => by
      have hr' : r ∈ pr.returns := hr
      rw [hag' r (hpr_ret r hr')]; exact hret r hr'
    have hcall := Exec.call (procs := procs.map padProc) (W := W)
      (rets := rets) (fn := fn) (args := args) (argVals := argVals) (pr := padProc pr)
      (st₀ := ⟨env₀', st₀.heap, st₀.inStream, pref ++ padStream st₀.outStream⟩)
      (st₁ := ⟨env₁', st₁.heap, st₁.inStream, pref ++ padStream st₁.outStream⟩)
      hpid' hargs' hplen hretlen h' hret_lt
    rw [show (padProc pr).returns.map env₁' = pr.returns.map st₁.env from hret_map] at hcall
    refine ⟨env₀'.setMany rets (pr.returns.map st₁.env), k' + 1, hcall, ?_, setMany_agree rets _ hag⟩
    have : (3 * Nat.log 2 W + 4) * (k + 1) = (3 * Nat.log 2 W + 4) * k + (3 * Nat.log 2 W + 4) := by ring
    omega
  | @withArena body st₀ st₁ k _ ih =>
    intro L env₀' pref hmax hag
    obtain ⟨env₁', k', h', hk', hag'⟩ := ih hmax hag
    refine ⟨env₁', k' + 1, .withArena h', ?_, hag'⟩
    have : (3 * Nat.log 2 W + 4) * (k + 1) = (3 * Nat.log 2 W + 4) * k + (3 * Nat.log 2 W + 4) := by ring
    omega
  | @readIn dst x rest st hin hlt =>
    intro L env₀' pref hmax hag
    refine ⟨env₀'.set dst x, 1, .readIn _ hin hlt, by omega, fun z hz => ?_⟩
    by_cases hzd : z = dst
    · subst hzd; simp
    · simp [Env.set_ne _ _ hzd, hag z hz]
  | @writeOut valE v st he =>
    intro L env₀' pref hmax hag
    have he' : evalExpr W env₀' valE = some v := (evalExpr_agree hmax hag).trans he
    have hvW : v < W := evalExpr_lt he
    have hlog_le : Nat.log 2 v ≤ Nat.log 2 W := Nat.log_mono_right hvW.le
    obtain ⟨env₁', k', h', hk', hag'⟩ := padWrite_exec (procs := procs.map padProc) (W := W) (L := L)
      (st := ⟨env₀', st.heap, st.inStream, pref ++ padStream st.outStream⟩) hW he'
    have hout : pref ++ padStream st.outStream ++ padWord v = pref ++ padStream (st.outStream ++ [v]) := by
      simp [padStream_append, padStream_cons, List.append_assoc]
    rw [hout] at h'
    exact ⟨env₁', k', h', by omega, fun z hz => (hag' z hz).trans (hag z hz)⟩

/-- Lift any `Certificate` producing `InnerOut` to a `Certificate` for `padProg pSol`
producing `PaddedInnerOut`, charging a `O(log(poly(inputMetric)))` factor in the budget. -/
theorem Certificate.padOutput {In : Type} [Code In ℕ]
    {pSol : Prog} {fSol : In → InnerOut} {solBudget : In → ℕ}
    (cert : Certificate pSol ⟨fun z y => y = fSol z⟩ solBudget) :
    ∃ Cw dw : ℕ,
      Certificate (padProg pSol) ⟨fun z y => y = PaddedInnerOut.mk (fSol z)⟩
        (fun z => (3 * Nat.log 2 (Cw * (inputMetric z + 2) ^ dw + 3) + 4) * solBudget z) := by
  obtain ⟨W, T, factor, hW1, ⟨Cs, ds, hPoly⟩, hReal, hTle⟩ := cert.proof
  refine ⟨Cs, ds, padProg_wf cert.formed, ?_⟩
  let W' : In → ℕ := fun z => max (W z) 3
  let T' : In → ℕ := fun z => (3 * Nat.log 2 (W' z) + 4) * T z
  refine ⟨W', T', factor, fun z => le_trans (by decide : 1 ≤ 3) (le_max_right _ _), ?_, ?_, ?_⟩
  · refine ⟨(Cs + 3) + (3 * Cs + 13) * Cs, 2 * ds, fun z => ?_⟩
    have hp := hPoly z
    have hpow1 : 1 ≤ (inputMetric z + 2) ^ ds := Nat.pow_pos (by omega)
    have hWle : W' z ≤ (Cs + 3) * (inputMetric z + 2) ^ ds := by
      have : W' z ≤ W z + 3 := by dsimp only [W']; omega
      have h3 : 3 ≤ 3 * (inputMetric z + 2) ^ ds := by omega
      have hR : (Cs + 3) * (inputMetric z + 2) ^ ds =
          Cs * (inputMetric z + 2) ^ ds + 3 * (inputMetric z + 2) ^ ds := by ring
      omega
    have hlog_le : Nat.log 2 (W' z) ≤ W' z := Nat.log_le_self 2 _
    have hfac_le : 3 * Nat.log 2 (W' z) + 4 ≤ (3 * Cs + 13) * (inputMetric z + 2) ^ ds := by
      have h4 : 4 ≤ 4 * (inputMetric z + 2) ^ ds := by omega
      have hR : (3 * Cs + 13) * (inputMetric z + 2) ^ ds =
          3 * ((Cs + 3) * (inputMetric z + 2) ^ ds) + 4 * (inputMetric z + 2) ^ ds := by ring
      omega
    have hT_le : T z ≤ Cs * (inputMetric z + 2) ^ ds := by omega
    have hT'le : T' z ≤ (3 * Cs + 13) * Cs * (inputMetric z + 2) ^ (2 * ds) := by
      calc T' z = (3 * Nat.log 2 (W' z) + 4) * T z := rfl
        _ ≤ ((3 * Cs + 13) * (inputMetric z + 2) ^ ds) * (Cs * (inputMetric z + 2) ^ ds) :=
            Nat.mul_le_mul hfac_le hT_le
        _ = (3 * Cs + 13) * Cs * ((inputMetric z + 2) ^ ds * (inputMetric z + 2) ^ ds) := by ring
        _ = (3 * Cs + 13) * Cs * (inputMetric z + 2) ^ (2 * ds) := by
            rw [← pow_add, show ds + ds = 2 * ds by omega]
    have hpow2 : (inputMetric z + 2) ^ ds ≤ (inputMetric z + 2) ^ (2 * ds) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hW'le2 : W' z ≤ (Cs + 3) * (inputMetric z + 2) ^ (2 * ds) :=
      hWle.trans (Nat.mul_le_mul_left _ hpow2)
    have hR : ((Cs + 3) + (3 * Cs + 13) * Cs) * (inputMetric z + 2) ^ (2 * ds) =
        (Cs + 3) * (inputMetric z + 2) ^ (2 * ds) +
        (3 * Cs + 13) * Cs * (inputMetric z + 2) ^ (2 * ds) := by ring
    omega
  · intro z
    obtain ⟨y, st, k, hex, hk, hin, hout, rfl⟩ := hReal z
    have hexW : Exec pSol.procs (W' z) pSol.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩ st k :=
      exec_mono_W (le_max_left (W z) 3) hex
    obtain ⟨env', k', hex', hk', _⟩ := padStmt_exec (W := W' z)
      (fun pr hpr => (cert.formed.2.2 pr hpr).1)
      (by dsimp only [W']; omega) hexW cert.formed.1 (pref := []) (env₀' := Env.empty) (fun _ _ => rfl)
    simp only [padStream_nil, List.nil_append] at hex'
    refine ⟨PaddedInnerOut.mk (fSol z), _, k', hex', ?_, hin, ?_, rfl⟩
    · exact hk'.trans (Nat.mul_le_mul_left _ hk)
    · rw [hout, code_paddedInnerOut]
  · intro z
    have hW'le : W' z ≤ Cs * (inputMetric z + 2) ^ ds + 3 := by
      have := hPoly z; dsimp only [W']; omega
    have hlog : Nat.log 2 (W' z) ≤ Nat.log 2 (Cs * (inputMetric z + 2) ^ ds + 3) :=
      Nat.log_mono_right hW'le
    have h1 := hTle z
    calc T' z = (3 * Nat.log 2 (W' z) + 4) * T z := rfl
      _ ≤ (3 * Nat.log 2 (Cs * (inputMetric z + 2) ^ ds + 3) + 4) * (factor * solBudget z) :=
          Nat.mul_le_mul (by omega) h1
      _ = factor * ((3 * Nat.log 2 (Cs * (inputMetric z + 2) ^ ds + 3) + 4) * solBudget z) := by ring

/-! ## 5. Tight Euclidean GCD bound, padded readers, and `postOptProg` -/

private theorem log2_add_add_two_le (a b : ℕ) :
    Nat.log 2 (a + b + 2) ≤ Nat.log 2 a + Nat.log 2 b + 2 := by
  set m := max a b
  have hm : Nat.log 2 m ≤ Nat.log 2 a + Nat.log 2 b := by
    by_cases h : a ≤ b
    · have : m = b := max_eq_right h; rw [this]; omega
    · have : m = a := max_eq_left (by omega); rw [this]; omega
  by_cases hm1 : m ≤ 1
  · have h4 : a + b + 2 ≤ 4 := by omega
    have : Nat.log 2 (a + b + 2) ≤ Nat.log 2 4 := Nat.log_mono_right h4
    have hlog4 : Nat.log 2 4 = 2 := by decide
    omega
  · have hlt1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have hlt2 : a + b + 2 < 2 ^ (Nat.log 2 m + 3) := by
      calc a + b + 2 ≤ 2 * m + 2 := by omega
        _ < 4 * m := by omega
        _ < 4 * 2 ^ (Nat.log 2 m + 1) := Nat.mul_lt_mul_of_pos_left hlt1 (by decide)
        _ = 2 ^ (Nat.log 2 m + 3) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
    have hlt3 : Nat.log 2 (a + b + 2) < Nat.log 2 m + 3 :=
      Nat.log_lt_of_lt_pow (by omega) hlt2
    omega

/-- Euclidean GCD step bound depending ONLY on the left argument `a` (independent of `b > 0`). -/
private theorem computeGcd_exec_left {procs : List Proc} {W : ℕ} {aV bV rV : Var}
    (h_ab : aV ≠ bV) (h_ar : aV ≠ rV) (h_br : bV ≠ rV)
    {a b : ℕ} {st : State}
    (hW : 1 < W) (hb_pos : 0 < b) (ha : st.env aV = a) (hb : st.env bV = b)
    (haW : a < W) (hbW : b < W) :
    ∃ env' k,
      Exec procs W (computeGcd aV bV rV) st
        ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
      k ≤ 16 * Nat.log 2 (a + 2) + 41 ∧
      env' aV = Nat.gcd a b ∧
      env' bV = 0 ∧
      (∀ z, z ≠ aV → z ≠ bV → z ≠ rV → env' z = st.env z) := by
  have hlog2 : ∀ x, Nat.log 2 (2 * (x + 2)) = Nat.log 2 (x + 2) + 1 := fun x => by
    rw [mul_comm 2, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
  by_cases hba : b ≤ a
  · obtain ⟨env', k, hex, hk, ha', hb', hpres⟩ := computeGcd_exec (procs := procs) (W := W)
      h_ab h_ar h_br hW ha hb haW hbW
    have hlog : Nat.log 2 (a + b + 2) ≤ Nat.log 2 (a + 2) + 1 := by
      rw [← hlog2 a]; exact Nat.log_mono_right (by omega)
    exact ⟨env', k, hex, by omega, ha', hb', hpres⟩
  · have hab : a < b := by omega
    have hb0 : b ≠ 0 := by omega
    have hcond1 : evalExpr W st.env (.bin .ne (.var bV) (.lit 0)) = some 1 := by
      simp [evalExpr, evalBinOp, hb, hbW, show 0 < W by omega, hW, hb0]
    have hdiv1 : a / b = 0 := Nat.div_eq_of_lt hab
    let env1 := st.env.set rV a
    let env2 := env1.set aV b
    let env3 := env2.set bV a
    have s1 : Exec procs W
        (.setVar rV (.bin .sub (.var aV) (.bin .mul (.bin .div (.var aV) (.var bV)) (.var bV))))
        st ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, ha, hb, haW, hbW, hdiv1, show 0 < W by omega])
    have s2 : Exec procs W (.setVar aV (.var bV))
        ⟨env1, st.heap, st.inStream, st.outStream⟩ ⟨env2, st.heap, st.inStream, st.outStream⟩ 1 :=
      .setVar _ (by simp [evalExpr, env1, Env.set_ne _ _ h_br, hb, hbW])
    have s3 : Exec procs W (.setVar bV (.var rV))
        ⟨env2, st.heap, st.inStream, st.outStream⟩ ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 :=
      .setVar _ (by simp [evalExpr, env2, env1, Env.set_ne _ _ h_ar.symm, haW])
    by_cases ha0 : a = 0
    · subst ha0
      have hterm : Exec procs W (computeGcd aV bV rV)
          ⟨env3, st.heap, st.inStream, st.outStream⟩ ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 :=
        .whileFalse (by simp [evalExpr, evalBinOp, env3, show 0 < W by omega, hW])
      refine ⟨env3, 1 + (1 + (1 + 1)) + 1, .whileTrue hcond1 (by decide) (.seq s1 (.seq s2 s3)) hterm,
        by omega, by simp [env3, env2, Env.set_ne _ _ h_ab], by simp [env3], fun z hz1 hz2 hz3 => ?_⟩
      simp [env3, env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]
    · have ha_pos : 0 < a := by omega
      have hcond2 : evalExpr W env3 (.bin .ne (.var bV) (.lit 0)) = some 1 := by
        simp [evalExpr, evalBinOp, env3, haW, show 0 < W by omega, hW, ha0]
      have hmul_le : (b / a) * a ≤ b := Nat.div_mul_le_self b a
      have hmulW : (b / a) * a < W := lt_of_le_of_lt hmul_le hbW
      have hr_eq : b - (b / a) * a = b % a := by
        have hdm := Nat.div_add_mod b a
        have : (b / a) * a = a * (b / a) := mul_comm _ _
        omega
      have hr_lt : b % a < a := Nat.mod_lt b ha_pos
      have hrW : b % a < W := lt_trans hr_lt haW
      let env4 := env3.set rV (b % a)
      let env5 := env4.set aV a
      let env6 := env5.set bV (b % a)
      have t1 : Exec procs W
          (.setVar rV (.bin .sub (.var aV) (.bin .mul (.bin .div (.var aV) (.var bV)) (.var bV))))
          ⟨env3, st.heap, st.inStream, st.outStream⟩ ⟨env4, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, env3, env2, Env.set_ne _ _ h_ab, hbW, haW, hmulW, hmul_le, hr_eq])
      have t2 : Exec procs W (.setVar aV (.var bV))
          ⟨env4, st.heap, st.inStream, st.outStream⟩ ⟨env5, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, env4, env3, Env.set_ne _ _ h_br, haW])
      have t3 : Exec procs W (.setVar bV (.var rV))
          ⟨env5, st.heap, st.inStream, st.outStream⟩ ⟨env6, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, env5, env4, Env.set_ne _ _ h_ar.symm, hrW])
      obtain ⟨env', k', hrec, hk', ha', hb', hpres'⟩ := computeGcd_exec (procs := procs) (W := W)
        h_ab h_ar h_br (a := a) (b := b % a) (st := ⟨env6, st.heap, st.inStream, st.outStream⟩)
        hW (by simp [env6, env5, Env.set_ne _ _ h_ab]) (by simp [env6]) haW hrW
      have hlog : Nat.log 2 (a + b % a + 2) ≤ Nat.log 2 (a + 2) + 1 := by
        rw [← hlog2 a]; exact Nat.log_mono_right (by omega)
      have hgcd_eq : Nat.gcd a (b % a) = Nat.gcd a b := by
        rw [Nat.gcd_comm a (b % a), ← Nat.gcd_rec]
      refine ⟨env', 1 + (1 + (1 + 1)) + (1 + (1 + (1 + 1)) + k'),
        .whileTrue hcond1 (by decide) (.seq s1 (.seq s2 s3))
          (.whileTrue hcond2 (by decide) (.seq t1 (.seq t2 t3)) hrec),
        by omega, by rw [ha', hgcd_eq], hb', fun z hz1 hz2 hz3 => ?_⟩
      rw [hpres' z hz1 hz2 hz3]
      simp [env6, env5, env4, env3, env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]

/-- `writeRatOfParts` with a step bound independent of `D`: `≤ 16 * (log pos + log neg) + 81`. -/
theorem writeRatOfParts_exec_left {procs : List Proc} {W : ℕ} {posV negV dV sV mV gV bV rV : Var}
    (h_ps : posV ≠ sV) (h_pm : posV ≠ mV) (h_pg : posV ≠ gV) (h_pb : posV ≠ bV) (h_pr : posV ≠ rV)
    (h_ns : negV ≠ sV) (h_nm : negV ≠ mV) (h_ng : negV ≠ gV) (h_nb : negV ≠ bV) (h_nr : negV ≠ rV)
    (h_ds : dV ≠ sV) (h_dm : dV ≠ mV) (h_dg : dV ≠ gV) (h_db : dV ≠ bV) (h_dr : dV ≠ rV)
    (h_sm : sV ≠ mV) (h_sg : sV ≠ gV) (h_sb : sV ≠ bV) (h_sr : sV ≠ rV)
    (h_mg : mV ≠ gV) (h_mb : mV ≠ bV) (h_mr : mV ≠ rV)
    (h_gb : gV ≠ bV) (h_gr : gV ≠ rV) (h_br : bV ≠ rV)
    {pos neg D : ℕ} {st : State}
    (hW : 1 < W) (hD : 0 < D)
    (hpos : st.env posV = pos) (hneg : st.env negV = neg) (hd : st.env dV = D)
    (hposW : pos < W) (hnegW : neg < W) (hDW : D < W) :
    ∃ env' k,
      Exec procs W (writeRatOfParts posV negV dV sV mV gV bV rV) st
        ⟨env', st.heap, st.inStream,
          st.outStream ++ Code.encode (Value := ℕ) ((((pos : ℤ) - (neg : ℤ)) / (D : ℤ) : ℚ))⟩ k ∧
      k ≤ 16 * (Nat.log 2 pos + Nat.log 2 neg) + 81 ∧
      (∀ z, z ≠ sV → z ≠ mV → z ≠ gV → z ≠ bV → z ≠ rV → env' z = st.env z) := by
  set sgn := if pos < neg then 1 else 0
  set mag := if pos < neg then neg - pos else pos - neg
  set g := Nat.gcd mag D
  have hsgnW : sgn < W := by dsimp only [sgn]; split_ifs <;> omega
  have hmagW : mag < W := by dsimp only [mag]; split_ifs <;> omega
  have hmag_le : mag ≤ pos + neg := by dsimp only [mag]; split_ifs <;> omega
  have hgW : g < W := lt_of_le_of_lt (Nat.le_of_dvd hD (Nat.gcd_dvd_right mag D)) hDW
  let env1 := (st.env.set sV sgn).set mV mag
  have hif : Exec procs W
      (.ifThenElse (.bin .less (.var posV) (.var negV))
        (.seq (.setVar sV (.lit 1)) (.setVar mV (.bin .sub (.var negV) (.var posV))))
        (.seq (.setVar sV (.lit 0)) (.setVar mV (.bin .sub (.var posV) (.var negV)))))
      st ⟨env1, st.heap, st.inStream, st.outStream⟩ 3 := by
    by_cases hlt : pos < neg
    · have hc : evalExpr W st.env (.bin .less (.var posV) (.var negV)) = some 1 := by
        simp [evalExpr, evalBinOp, hpos, hneg, hposW, hnegW, hW, hlt]
      have hs1 : Exec procs W (.setVar sV (.lit 1)) st
          ⟨st.env.set sV 1, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, hW])
      have hs2 : Exec procs W (.setVar mV (.bin .sub (.var negV) (.var posV)))
          ⟨st.env.set sV 1, st.heap, st.inStream, st.outStream⟩
          ⟨(st.env.set sV 1).set mV (neg - pos), st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, Env.set_ne _ _ h_ns, Env.set_ne _ _ h_ps,
          hpos, hneg, hposW, hnegW, show pos ≤ neg by omega])
      have heq : (st.env.set sV 1).set mV (neg - pos) = env1 := by simp [env1, sgn, mag, hlt]
      rw [heq] at hs2
      exact .ifTrue hc (by decide) (.seq hs1 hs2)
    · have hc : evalExpr W st.env (.bin .less (.var posV) (.var negV)) = some 0 := by
        simp [evalExpr, evalBinOp, hpos, hneg, hposW, hnegW, hW, hlt]
      have hs1 : Exec procs W (.setVar sV (.lit 0)) st
          ⟨st.env.set sV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have hs2 : Exec procs W (.setVar mV (.bin .sub (.var posV) (.var negV)))
          ⟨st.env.set sV 0, st.heap, st.inStream, st.outStream⟩
          ⟨(st.env.set sV 0).set mV (pos - neg), st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, Env.set_ne _ _ h_ns, Env.set_ne _ _ h_ps,
          hpos, hneg, hposW, hnegW, show neg ≤ pos by omega])
      have heq : (st.env.set sV 0).set mV (pos - neg) = env1 := by simp [env1, sgn, mag, hlt]
      rw [heq] at hs2
      exact .ifFalse hc (.seq hs1 hs2)
  let env2 := env1.set gV mag
  let env3 := env2.set bV D
  have hsg : Exec procs W (.setVar gV (.var mV))
      ⟨env1, st.heap, st.inStream, st.outStream⟩ ⟨env2, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, env1, hmagW])
  have hsb : Exec procs W (.setVar bV (.var dV))
      ⟨env2, st.heap, st.inStream, st.outStream⟩ ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, env2, env1, Env.set_ne _ _ h_dg, Env.set_ne _ _ h_dm,
      Env.set_ne _ _ h_ds, hd, hDW])
  obtain ⟨env4, kg, hgcd, hkg, hg4, _, hpres4⟩ := computeGcd_exec_left (procs := procs) (W := W)
    h_gb h_gr h_br (a := mag) (b := D) (st := ⟨env3, st.heap, st.inStream, st.outStream⟩)
    hW hD (by simp [env3, env2, Env.set_ne _ _ h_gb]) (by simp [env3]) hmagW hDW
  have hs4 : env4 sV = sgn := by
    rw [hpres4 sV h_sg h_sb h_sr]
    simp [env3, env2, env1, Env.set_ne _ _ h_sb, Env.set_ne _ _ h_sg, Env.set_ne _ _ h_sm]
  have hm4 : env4 mV = mag := by
    rw [hpres4 mV h_mg h_mb h_mr]
    simp [env3, env2, env1, Env.set_ne _ _ h_mb, Env.set_ne _ _ h_mg]
  have hd4 : env4 dV = D := by
    rw [hpres4 dV h_dg h_db h_dr]
    simp [env3, env2, env1, Env.set_ne _ _ h_db, Env.set_ne _ _ h_dg,
      Env.set_ne _ _ h_dm, Env.set_ne _ _ h_ds, hd]
  have hw1 : Exec procs W (.writeOut (.var sV))
      ⟨env4, st.heap, st.inStream, st.outStream⟩ ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hs4, hsgnW])
  have hg4' : env4 gV = g := hg4
  have hw2 : Exec procs W (.writeOut (.bin .div (.var mV) (.var gV)))
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn]⟩
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn] ++ [mag / g]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, evalBinOp, hm4, hg4', hmagW, hgW])
  have hw3 : Exec procs W (.writeOut (.bin .div (.var dV) (.var gV)))
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn] ++ [mag / g]⟩
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn] ++ [mag / g] ++ [D / g]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, evalBinOp, hd4, hg4', hDW, hgW])
  have hout : st.outStream ++ [sgn] ++ [mag / g] ++ [D / g] =
      st.outStream ++ Code.encode (Value := ℕ) ((((pos : ℤ) - (neg : ℤ)) / (D : ℤ) : ℚ)) := by
    rw [code_rat_of_parts pos neg D hD]
    simp [List.append_assoc, sgn, mag, g]
  rw [hout] at hw3
  have hlog_mono : Nat.log 2 (mag + 2) ≤ Nat.log 2 pos + Nat.log 2 neg + 2 :=
    (Nat.log_mono_right (by omega : mag + 2 ≤ pos + neg + 2)).trans (log2_add_add_two_le pos neg)
  refine ⟨env4, 3 + (1 + (1 + (kg + (1 + (1 + 1))))),
    .seq hif (.seq hsg (.seq hsb (.seq hgcd (.seq hw1 (.seq hw2 hw3))))),
    by omega, fun z hz1 hz2 hz3 hz4 hz5 => ?_⟩
  rw [hpres4 z hz3 hz4 hz5]
  simp [env3, env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2,
    Env.set_ne _ _ hz3, Env.set_ne _ _ hz4]

/-- Read one log-padded word `padWord v` into `dst`, skipping its `Nat.log 2 v` trailing zeros. -/
def readPad (dst curV tmpV : Var) : Stmt :=
  .seq (.readIn dst)
    (.seq (.setVar curV (.var dst))
      (.whileLoop (.bin .less (.lit 1) (.var curV))
        (.seq (.setVar curV (.bin .div (.var curV) (.lit 2)))
          (.readIn tmpV))))

theorem readPad_wf {dst curV tmpV : Var} : (readPad dst curV tmpV).wfCalls [] := by
  simp [readPad, Stmt.wfCalls]

theorem readPad_exec {procs : List Proc} {W : ℕ} {dst curV tmpV : Var}
    (h_dc : dst ≠ curV) (h_dt : dst ≠ tmpV) (h_ct : curV ≠ tmpV)
    {v : ℕ} {rest : List ℕ} {st : State}
    (hW : 2 < W) (hin : st.inStream = padWord v ++ rest) (hvW : v < W) :
    ∃ env' k,
      Exec procs W (readPad dst curV tmpV) st ⟨env', st.heap, rest, st.outStream⟩ k ∧
      k = 3 * Nat.log 2 v + 3 ∧
      env' dst = v ∧
      (∀ z, z ≠ dst → z ≠ curV → z ≠ tmpV → env' z = st.env z) := by
  have h1W : 1 < W := by omega
  let env1 := st.env.set dst v
  let env2 := env1.set curV v
  have hs1 : Exec procs W (.readIn dst) st
      ⟨env1, st.heap, List.replicate (Nat.log 2 v) 0 ++ rest, st.outStream⟩ 1 :=
    .readIn _ (by simpa [padWord] using hin) hvW
  have hs2 : Exec procs W (.setVar curV (.var dst))
      ⟨env1, st.heap, List.replicate (Nat.log 2 v) 0 ++ rest, st.outStream⟩
      ⟨env2, st.heap, List.replicate (Nat.log 2 v) 0 ++ rest, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, env1, hvW])
  have hloop : ∀ (c : ℕ) (env : Env),
      c < W → env curV = c →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.lit 1) (.var curV))
          (.seq (.setVar curV (.bin .div (.var curV) (.lit 2)))
            (.readIn tmpV)))
          ⟨env, st.heap, List.replicate (Nat.log 2 c) 0 ++ rest, st.outStream⟩
          ⟨env', st.heap, rest, st.outStream⟩ k ∧
        k = 3 * Nat.log 2 c + 1 ∧
        (∀ z, z ≠ curV → z ≠ tmpV → env' z = env z) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro env hcW hce
      by_cases h1 : 1 < c
      · have hlog_eq : Nat.log 2 c = Nat.log 2 (c / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) (by omega)
        have hcond : evalExpr W env (.bin .less (.lit 1) (.var curV)) = some 1 := by
          simp [evalExpr, evalBinOp, hce, hcW, h1W, h1]
        let env' := env.set curV (c / 2)
        let env'' := env'.set tmpV 0
        have hdiv : Exec procs W (.setVar curV (.bin .div (.var curV) (.lit 2)))
            ⟨env, st.heap, List.replicate (Nat.log 2 c) 0 ++ rest, st.outStream⟩
            ⟨env', st.heap, List.replicate (Nat.log 2 c) 0 ++ rest, st.outStream⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hce, hcW, hW])
        have hrd : Exec procs W (.readIn tmpV)
            ⟨env', st.heap, List.replicate (Nat.log 2 c) 0 ++ rest, st.outStream⟩
            ⟨env'', st.heap, List.replicate (Nat.log 2 (c / 2)) 0 ++ rest, st.outStream⟩ 1 :=
          .readIn _ (by rw [hlog_eq, List.replicate_succ, List.cons_append]) (by omega)
        obtain ⟨envF, kF, hrec, hkF, hpres⟩ := ih (c / 2) (Nat.div_lt_self (by omega) (by decide))
          env'' (lt_of_le_of_lt (Nat.div_le_self _ _) hcW) (by simp [env'', env', Env.set_ne _ _ h_ct])
        refine ⟨envF, 1 + (1 + 1) + kF, .whileTrue hcond (by decide) (.seq hdiv hrd) hrec,
          by omega, fun z hz1 hz2 => ?_⟩
        rw [hpres z hz1 hz2]
        simp [env'', env', Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
      · have hlog0 : Nat.log 2 c = 0 := Nat.log_eq_zero_iff.mpr (.inl (by omega))
        rw [hlog0, List.replicate_zero, List.nil_append]
        exact ⟨env, 1, .whileFalse (by simp [evalExpr, evalBinOp, hce, hcW, h1W, h1]),
          by simp, fun _ _ _ => rfl⟩
  obtain ⟨envF, kL, hL, hkL, hpresL⟩ := hloop v env2 hvW (by simp [env2])
  refine ⟨envF, 1 + (1 + kL), .seq hs1 (.seq hs2 hL), by omega, ?_, fun z hz1 hz2 hz3 => ?_⟩
  · rw [hpresL dst h_dc h_dt]; simp [env2, env1, Env.set_ne _ _ h_dc]
  · rw [hpresL z hz2 hz3]
    simp [env2, env1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz1]

/-- Read `lenV` log-padded words from `inStream` into a fresh heap array `arrV`. -/
def readPadArray (arrV lenV idxV valV curV tmpV : Var) : Stmt :=
  .seq (.alloc arrV (.var lenV) (.lit 0))
    (.seq (.setVar idxV (.lit 0))
      (.whileLoop (.bin .less (.var idxV) (.var lenV))
        (.seq (readPad valV curV tmpV)
          (.seq (.store (.var arrV) (.var idxV) (.var valV))
            (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))))

theorem readPadArray_wf {arrV lenV idxV valV curV tmpV : Var} :
    (readPadArray arrV lenV idxV valV curV tmpV).wfCalls [] := by
  simp [readPadArray, readPad_wf, Stmt.wfCalls]

theorem readPadArray_exec {procs : List Proc} {W : ℕ} {arrV lenV idxV valV curV tmpV : Var}
    (h_al : arrV ≠ lenV) (h_ai : arrV ≠ idxV) (h_av : arrV ≠ valV) (h_ac : arrV ≠ curV) (h_at : arrV ≠ tmpV)
    (h_il : idxV ≠ lenV) (h_iv : idxV ≠ valV) (h_ic : idxV ≠ curV) (h_it : idxV ≠ tmpV)
    (h_vl : valV ≠ lenV) (h_cl : curV ≠ lenV) (h_tl : tmpV ≠ lenV)
    (h_vc : valV ≠ curV) (h_vt : valV ≠ tmpV) (h_ct : curV ≠ tmpV)
    {xs rest : List ℕ} {st : State}
    (hW : 2 < W) (hlen : st.env lenV = xs.length) (hlenW : xs.length + 1 < W)
    (hheapW : st.heap.length < W)
    (hin : st.inStream = padStream xs ++ rest) (hvals : ∀ v ∈ xs, v < W) :
    ∃ env' k,
      Exec procs W (readPadArray arrV lenV idxV valV curV tmpV) st
        ⟨env', st.heap ++ [xs.toArray], rest, st.outStream⟩ k ∧
      k ≤ 7 * (padStream xs).length + 3 ∧
      env' arrV = st.heap.length ∧
      (∀ z, z ≠ arrV → z ≠ idxV → z ≠ valV → z ≠ curV → z ≠ tmpV → env' z = st.env z) := by
  have h1W : 1 < W := by omega
  let b := st.heap.length
  have halloc : Exec procs W (.alloc arrV (.var lenV) (.lit 0)) st
      ⟨st.env.set arrV b, st.heap ++ [Array.replicate xs.length 0], padStream xs ++ rest, st.outStream⟩
      (xs.length + 1) := by
    have hst : { st with inStream := padStream xs ++ rest } = st := by cases st; simpa using hin.symm
    rw [← hst]
    exact .alloc _ (by simp [evalExpr, hlen, show xs.length < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) hheapW
  have hzero : Exec procs W (.setVar idxV (.lit 0))
      ⟨st.env.set arrV b, st.heap ++ [Array.replicate xs.length 0], padStream xs ++ rest, st.outStream⟩
      ⟨(st.env.set arrV b).set idxV 0, st.heap ++ [Array.replicate xs.length 0], padStream xs ++ rest, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hloop : ∀ (rem : List ℕ) (i : ℕ) (arr : Array ℕ) (env : Env)
      (hsz : arr.size = xs.length) (hi_le : i ≤ xs.length),
      (∀ j (hj : j < i), arr[j]'(by omega) = xs[j]'(by omega)) →
      env arrV = b → env lenV = xs.length → env idxV = i →
      i + rem.length = xs.length →
      rem = xs.drop i →
      (∀ v ∈ rem, v < W) →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.var idxV) (.var lenV))
          (.seq (readPad valV curV tmpV)
            (.seq (.store (.var arrV) (.var idxV) (.var valV))
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨env, st.heap ++ [arr], padStream rem ++ rest, st.outStream⟩
          ⟨env', st.heap ++ [xs.toArray], rest, st.outStream⟩ k ∧
        k ≤ 6 * (padStream rem).length + 1 ∧
        env' arrV = b ∧
        (∀ z, z ≠ idxV → z ≠ valV → z ≠ curV → z ≠ tmpV → env' z = env z) := by
    intro rem
    induction rem with
    | nil =>
      intro i arr env hsz hi_le hpref hae hle hie hsum _ _
      have hi : i = xs.length := by simp at hsum; omega
      have harr : arr = xs.toArray := by
        apply Array.ext
        · simp [hsz]
        · intro j hj1 hj2; simpa using hpref j (by omega)
      rw [harr, padStream_nil, List.nil_append]
      refine ⟨env, 1, .whileFalse ?_, by simp, hae, fun _ _ _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hle, hie, hi, show xs.length < W by omega, h1W]
    | cons a rem' ih =>
      intro i arr env hsz hi_le hpref hae hle hie hsum hdrop hvr
      have hi_lt : i < xs.length := by simp at hsum; omega
      have ha_eq : a = xs[i]'hi_lt := by
        have h1 : (a :: rem')[0] = (xs.drop i)[0]'(by rw [← hdrop]; simp) := by congr 1
        simpa using h1
      have hcond : evalExpr W env (.bin .less (.var idxV) (.var lenV)) = some 1 := by
        simp [evalExpr, evalBinOp, hle, hie, show i < W by omega, show xs.length < W by omega, h1W, hi_lt]
      have haW : a < W := hvr a List.mem_cons_self
      obtain ⟨env1, kr, hrd, hkr, hval1, hpres1⟩ := readPad_exec (procs := procs) (W := W)
        h_vc h_vt h_ct (v := a) (rest := padStream rem' ++ rest)
        (st := ⟨env, st.heap ++ [arr], padStream (a :: rem') ++ rest, st.outStream⟩)
        hW (by simp [padStream_cons, List.append_assoc]) haW
      let arr' := arr.set i a (by omega)
      let env2 := env1.set idxV (i + 1)
      have ha1 : env1 arrV = b := by simpa using (hpres1 arrV h_av h_ac h_at).trans hae
      have hi1 : env1 idxV = i := by simpa using (hpres1 idxV h_iv h_ic h_it).trans hie
      have hl1 : env1 lenV = xs.length := by simpa using (hpres1 lenV h_vl.symm h_cl.symm h_tl.symm).trans hle
      have hstore : Exec procs W (.store (.var arrV) (.var idxV) (.var valV))
          ⟨env1, st.heap ++ [arr], padStream rem' ++ rest, st.outStream⟩
          ⟨env1, st.heap ++ [arr'], padStream rem' ++ rest, st.outStream⟩ 1 := by
        have hset_eq : (st.heap ++ [arr]).set b arr' = st.heap ++ [arr'] := by simp [b]
        rw [← hset_eq]
        exact .store _ (by simp [evalExpr, ha1, show b < W from hheapW])
          (by simp [evalExpr, hi1, show i < W by omega]) (by simp [evalExpr, hval1, haW])
          (by simp [b]) (by omega)
      have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
          ⟨env1, st.heap ++ [arr'], padStream rem' ++ rest, st.outStream⟩
          ⟨env2, st.heap ++ [arr'], padStream rem' ++ rest, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hi1, show i < W by omega, h1W, show i + 1 < W by omega])
      have hdrop' : rem' = xs.drop (i + 1) := by
        have h1 := List.drop_eq_getElem_cons hi_lt; rw [← hdrop] at h1; exact (List.cons.inj h1).2
      obtain ⟨env', k', hrec, hk', ha', hpres'⟩ := ih (i + 1) arr' env2
        (by simp [arr', hsz]) (by omega)
        (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [arr', ha_eq]
          · have hget : arr'[j]'(by simp [arr', hsz]; omega) = arr[j]'(by omega) :=
              Array.getElem_set_ne (by omega) (by omega) (Ne.symm hji)
            rw [hget]; exact hpref j (by omega))
        (by simp [env2, Env.set_ne _ _ h_ai, ha1])
        (by simp [env2, Env.set_ne _ _ h_il.symm, hl1])
        (by simp [env2]) (by simp at hsum; omega) hdrop'
        (fun v hv => hvr v (List.mem_cons_of_mem _ hv))
      have hlen_cons : (padStream (a :: rem')).length = Nat.log 2 a + 1 + (padStream rem').length := by
        rw [padStream_cons, List.length_append, padWord_length]
      refine ⟨env', 1 + (kr + (1 + 1)) + k',
        .whileTrue hcond (by decide) (.seq hrd (.seq hstore hinc)) hrec,
        by omega, ha', fun z hz1 hz2 hz3 hz4 => ?_⟩
      rw [hpres' z hz1 hz2 hz3 hz4]
      simp only [env2, Env.set_ne _ _ hz1]
      exact hpres1 z hz2 hz3 hz4
  obtain ⟨env', k', hlp, hk', ha', hpres⟩ := hloop xs 0 (Array.replicate xs.length 0)
    ((st.env.set arrV b).set idxV 0)
    (by simp) (Nat.zero_le _) (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (by simp [Env.set_ne _ _ h_ai])
    (by simp [Env.set_ne _ _ h_il.symm, Env.set_ne _ _ h_al.symm, hlen])
    (by simp) (by omega) (by simp) hvals
  have hxs_le := padStream_length_ge xs
  refine ⟨env', (xs.length + 1) + (1 + k'), .seq halloc (.seq hzero hlp), by omega, ha',
    fun z hz1 hz2 hz3 hz4 hz5 => ?_⟩
  rw [hpres z hz2 hz3 hz4 hz5]
  simp [Env.set_ne _ _ hz2, Env.set_ne _ _ hz1]

/-- Semantic post-processor for spectral optimization outputs, producing reduced `ℚ` values. -/
def postOptOut : List ℕ × PaddedInnerOut → PubOptOutput
  | ([1, n], ⟨(_, D, flows, prices)⟩) =>
      let k := (flows.getD 1 (0, 0)).1
      let dSafe : ℕ := if D = 0 then 1 else D
      if 2 ≤ flows.length ∧ 1 ≤ k ∧ prices.length = n * k then
        let mkQ (p : ℕ × ℕ) : ℚ := ((p.1 : ℤ) - (p.2 : ℤ)) / (dSafe : ℤ)
        ⟨n, k, mkQ (flows.getD 0 (0, 0)),
          fun v j => mkQ (prices.getD (v.val * k + j.val) (0, 0))⟩
      else ⟨0, 0, 0, fun v _ => Fin.elim0 v⟩
  | _ => ⟨0, 0, 0, fun v _ => Fin.elim0 v⟩

private abbrev oMdLen : Var := 0
private abbrev oValid : Var := 1
private abbrev oN     : Var := 2
private abbrev oFlag  : Var := 3
private abbrev oD     : Var := 4
private abbrev oFLen  : Var := 5
private abbrev oFArr  : Var := 6
private abbrev oPLen  : Var := 7
private abbrev oPArr  : Var := 8
private abbrev oK     : Var := 9
private abbrev oGH1   : Var := 10
private abbrev oGH2   : Var := 11
private abbrev oI     : Var := 12
private abbrev oJ     : Var := 13
private abbrev oPos   : Var := 14
private abbrev oTmp   : Var := 15
private abbrev oA     : Var := 16
private abbrev oB     : Var := 17
private abbrev oDSafe : Var := 18
private abbrev oS     : Var := 19
private abbrev oM     : Var := 20
private abbrev oG     : Var := 21
private abbrev oGB    : Var := 22
private abbrev oR     : Var := 23

def writeZeroOptStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 0))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 1))
            (.writeOut (.lit 0))))))

def postOptProg : Prog where
  procs := []
  mainLocals := 24
  main :=
    .seq
      (.seq (.readIn oMdLen)
        (.seq (.readIn oValid)
          (.seq (.readIn oN)
            (.seq (readPad oFlag oS oTmp)
              (.seq (readPad oD oS oTmp)
                (.seq (readPad oFLen oS oTmp)
                  (.seq (.setVar oPos (.bin .add (.var oFLen) (.var oFLen)))
                    (.seq (readPadArray oFArr oPos oI oM oS oTmp)
                      (.seq (readPad oPLen oS oTmp)
                        (.seq (.setVar oPos (.bin .add (.var oPLen) (.var oPLen)))
                          (readPadArray oPArr oPos oI oM oS oTmp)))))))))))
      (.ifThenElse (.bin .and (.bin .eq (.var oValid) (.lit 1)) (.bin .le (.lit 2) (.var oFLen)))
        (.seq (.load oK (.var oFArr) (.lit 2))
          (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var oK))
              (.bin .eq (.var oPLen) (.bin .mul (.var oN) (.var oK))))
            (.seq (.ifThenElse (.bin .eq (.var oD) (.lit 0))
                (.setVar oDSafe (.lit 1))
                (.setVar oDSafe (.var oD)))
              (.seq (.load oGH1 (.var oFArr) (.lit 0))
                (.seq (.load oGH2 (.var oFArr) (.lit 1))
                  (.seq (.writeOut (.var oN))
                    (.seq (.writeOut (.var oK))
                      (.seq (writeRatOfParts oGH1 oGH2 oDSafe oS oM oG oGB oR)
                        (.seq (.writeOut (.var oN))
                          (.seq (.setVar oI (.lit 0))
                            (.whileLoop (.bin .less (.var oI) (.var oN))
                              (.seq (.writeOut (.var oK))
                                (.seq (.setVar oJ (.lit 0))
                                  (.seq (.whileLoop (.bin .less (.var oJ) (.var oK))
                                    (.seq (.setVar oPos (.bin .mul (.lit 2)
                                        (.bin .add (.bin .mul (.var oI) (.var oK)) (.var oJ))))
                                      (.seq (.load oA (.var oPArr) (.var oPos))
                                        (.seq (.setVar oPos (.bin .add (.var oPos) (.lit 1)))
                                          (.seq (.load oB (.var oPArr) (.var oPos))
                                            (.seq (writeRatOfParts oA oB oDSafe oS oM oG oGB oR)
                                              (.setVar oJ (.bin .add (.var oJ) (.lit 1)))))))))
                                    (.setVar oI (.bin .add (.var oI) (.lit 1)))))))))))))))
            writeZeroOptStmt))
        writeZeroOptStmt)

theorem postOptProg_wf : postOptProg.wf := by
  refine ⟨by decide, ?_, by simp [postOptProg]⟩
  simp [postOptProg, readPad_wf, readPadArray_wf, writeRatOfParts_wf, writeZeroOptStmt, Stmt.wfCalls]

theorem padStream_flat_pairs_cons (p : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    (padStream (((p :: tl).map fun q => [q.1, q.2]).flatten)).length =
      Nat.log 2 p.1 + Nat.log 2 p.2 + 2 +
      (padStream ((tl.map fun q => [q.1, q.2]).flatten)).length := by
  simp only [List.map_cons, List.flatten_cons, padStream_append, padStream_cons, padStream_nil,
    List.append_nil, List.length_append, padWord_length]
  omega

theorem padStream_flat_pairs_append (l₁ l₂ : List (ℕ × ℕ)) :
    (padStream (((l₁ ++ l₂).map fun q => [q.1, q.2]).flatten)).length =
      (padStream ((l₁.map fun q => [q.1, q.2]).flatten)).length +
      (padStream ((l₂.map fun q => [q.1, q.2]).flatten)).length := by
  simp [List.map_append, List.flatten_append, padStream_append, List.length_append]

set_option maxHeartbeats 1200000 in
theorem postOptProg_exec {W v n : ℕ} (hv01 : v = 0 ∨ v = 1) (out : InnerOut)
    (hW : (inputMetric ([v, n], out) + 2) ^ 2 + 20 < W) :
    ∃ st steps,
      Exec postOptProg.procs W postOptProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) ([v, n], PaddedInnerOut.mk out), []⟩ st steps ∧
      steps ≤ 120 * ((Code.encode (Value := ℕ) ([v, n], PaddedInnerOut.mk out)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postOptOut ([v, n], PaddedInnerOut.mk out)) := by
  rcases out with ⟨flag, D, flows, prices⟩
  let fFlat := (flows.map fun p => [p.1, p.2]).flatten
  let pFlat := (prices.map fun p => [p.1, p.2]).flatten
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length flows
  have hpLen : pFlat.length = 2 * prices.length := flat_pairs_length prices
  have hcz : Code.encode (Value := ℕ) ([v, n], (flag, D, flows, prices)) =
      [2, v, n, flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat := by
    change Code.encode (Value := ℕ) [v, n] ++ Code.encode (Value := ℕ) (flag, D, flows, prices) = _
    rw [code_list_nat, code_innerOut]; simp [fFlat, pFlat, List.append_assoc]
  have hczP : Code.encode (Value := ℕ) ([v, n], PaddedInnerOut.mk (flag, D, flows, prices)) =
      [2, v, n] ++ padWord flag ++ padWord D ++ padWord flows.length ++
        padStream fFlat ++ padWord prices.length ++ padStream pFlat := by
    change Code.encode (Value := ℕ) [v, n] ++ Code.encode (Value := ℕ) (PaddedInnerOut.mk (flag, D, flows, prices)) = _
    rw [code_list_nat, code_paddedInnerOut, code_innerOut]
    simp only [padStream_append, padStream_cons, padStream_nil, List.append_nil, List.append_assoc,
      fFlat, pFlat, List.cons_append, List.nil_append]
    rfl
  let lenP := (Code.encode (Value := ℕ) ([v, n], PaddedInnerOut.mk (flag, D, flows, prices))).length
  have hlenP : lenP =
      3 + (Nat.log 2 flag + 1) + (Nat.log 2 D + 1) + (Nat.log 2 flows.length + 1) +
        (padStream fFlat).length + (Nat.log 2 prices.length + 1) + (padStream pFlat).length := by
    dsimp only [lenP]; rw [hczP]; simp [List.length_append, padWord_length]; omega
  have hlen_z : (Code.encode (Value := ℕ) ([v, n], (flag, D, flows, prices))).length =
      7 + 2 * flows.length + 2 * prices.length := by rw [hcz]; simp [hfLen, hpLen]; omega
  have hmet_len := length_le_inputMetric ([v, n], (flag, D, flows, prices))
  have hW_lin : 2 * inputMetric ([v, n], (flag, D, flows, prices)) + 20 < W := by
    have : (inputMetric ([v, n], (flag, D, flows, prices)) + 2) ^ 2 =
        inputMetric ([v, n], (flag, D, flows, prices)) * inputMetric ([v, n], (flag, D, flows, prices)) +
        4 * inputMetric ([v, n], (flag, D, flows, prices)) + 4 := by ring
    omega
  have hmem : ∀ w, w ∈ [2, v, n, flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat →
      w ≤ inputMetric ([v, n], (flag, D, flows, prices)) :=
    fun w hw => le_inputMetric _ (hcz ▸ hw)
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have hv_le := hmem v (by simp); have hn_le := hmem n (by simp)
  have hfl_le := hmem flag (by simp); have hD_le := hmem D (by simp)
  -- Parse prefix into `[fFlat.toArray, pFlat.toArray]`
  let r3 := padWord flag ++ (padWord D ++ (padWord flows.length ++
      (padStream fFlat ++ (padWord prices.length ++ padStream pFlat))))
  let r4 := padWord D ++ (padWord flows.length ++
      (padStream fFlat ++ (padWord prices.length ++ padStream pFlat)))
  let r5 := padWord flows.length ++ (padStream fFlat ++ (padWord prices.length ++ padStream pFlat))
  let r6 := padStream fFlat ++ (padWord prices.length ++ padStream pFlat)
  let r7 := padWord prices.length ++ padStream pFlat
  let e1 := Env.empty.set oMdLen 2; let e2 := e1.set oValid v; let e3 := e2.set oN n
  have s1 : Exec [] W (.readIn oMdLen)
      ⟨Env.empty, [], Code.encode (Value := ℕ) ([v, n], PaddedInnerOut.mk (flag, D, flows, prices)), []⟩
      ⟨e1, [], v :: n :: r3, []⟩ 1 :=
    .readIn _ (by rw [hczP]; simp [r3, List.append_assoc]) (by omega)
  have s2 : Exec [] W (.readIn oValid) ⟨e1, [], v :: n :: r3, []⟩ ⟨e2, [], n :: r3, []⟩ 1 :=
    .readIn _ rfl (by omega)
  have s3 : Exec [] W (.readIn oN) ⟨e2, [], n :: r3, []⟩ ⟨e3, [], r3, []⟩ 1 :=
    .readIn _ rfl (by omega)
  obtain ⟨e4, k4, s4, hk4, _, hp4⟩ := readPad_exec (procs := []) (W := W)
    (dst := oFlag) (curV := oS) (tmpV := oTmp) (by decide) (by decide) (by decide)
    (v := flag) (rest := r4) (st := ⟨e3, [], r3, []⟩) h2W rfl (by omega)
  obtain ⟨e5, k5, s5, hk5, h5_D, hp5⟩ := readPad_exec (procs := []) (W := W)
    (dst := oD) (curV := oS) (tmpV := oTmp) (by decide) (by decide) (by decide)
    (v := D) (rest := r5) (st := ⟨e4, [], r4, []⟩) h2W rfl (by omega)
  obtain ⟨e6, k6, s6, hk6, h6_FL, hp6⟩ := readPad_exec (procs := []) (W := W)
    (dst := oFLen) (curV := oS) (tmpV := oTmp) (by decide) (by decide) (by decide)
    (v := flows.length) (rest := r6) (st := ⟨e5, [], r5, []⟩) h2W rfl (by omega)
  let e7 := e6.set oPos (flows.length + flows.length)
  have s7 : Exec [] W (.setVar oPos (.bin .add (.var oFLen) (.var oFLen))) ⟨e6, [], r6, []⟩ ⟨e7, [], r6, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, h6_FL, show flows.length < W by omega,
      show flows.length + flows.length < W by omega])
  obtain ⟨e8, k8, s8, hk8, hFA8, hp8⟩ := readPadArray_exec (procs := []) (W := W)
    (arrV := oFArr) (lenV := oPos) (idxV := oI) (valV := oM) (curV := oS) (tmpV := oTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := fFlat) (rest := r7) (st := ⟨e7, [], r6, []⟩) h2W (by simp [e7, hfLen]; omega)
    (by omega) (by change 0 < W; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
  obtain ⟨e9, k9, s9, hk9, h9_PL, hp9⟩ := readPad_exec (procs := []) (W := W)
    (dst := oPLen) (curV := oS) (tmpV := oTmp) (by decide) (by decide) (by decide)
    (v := prices.length) (rest := padStream pFlat) (st := ⟨e8, [fFlat.toArray], r7, []⟩) h2W rfl (by omega)
  let e10 := e9.set oPos (prices.length + prices.length)
  have s10 : Exec [] W (.setVar oPos (.bin .add (.var oPLen) (.var oPLen)))
      ⟨e9, [fFlat.toArray], padStream pFlat, []⟩ ⟨e10, [fFlat.toArray], padStream pFlat, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, h9_PL, show prices.length < W by omega,
      show prices.length + prices.length < W by omega])
  obtain ⟨e11, k11, s11, hk11, hPA11, hp11⟩ := readPadArray_exec (procs := []) (W := W)
    (arrV := oPArr) (lenV := oPos) (idxV := oI) (valV := oM) (curV := oS) (tmpV := oTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := pFlat) (rest := []) (st := ⟨e10, [fFlat.toArray], padStream pFlat, []⟩) h2W
    (by simp [e10, hpLen]; omega) (by omega) (by change 1 < W; omega) (by simp)
    (fun w hw => by have := hmem w (by simp [hw]); omega)
  have h11_V : e11 oValid = v := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e10, Env.set_ne _ _ (by decide : oValid ≠ oPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp8 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e7, Env.set_ne _ _ (by decide : oValid ≠ oPos)]
    rw [hp6 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp5 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp4 _ (by decide) (by decide) (by decide)]
    simp [e3, e2]
  have h11_N : e11 oN = n := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e10, Env.set_ne _ _ (by decide : oN ≠ oPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp8 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e7, Env.set_ne _ _ (by decide : oN ≠ oPos)]
    rw [hp6 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp5 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp4 _ (by decide) (by decide) (by decide)]
    simp [e3]
  have h11_D : e11 oD = D := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e10, Env.set_ne _ _ (by decide : oD ≠ oPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp8 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e7, Env.set_ne _ _ (by decide : oD ≠ oPos)]
    rw [hp6 _ (by decide) (by decide) (by decide)]; dsimp only
    exact h5_D
  have h11_FL : e11 oFLen = flows.length := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e10, Env.set_ne _ _ (by decide : oFLen ≠ oPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp8 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e7, Env.set_ne _ _ (by decide : oFLen ≠ oPos)]
    exact h6_FL
  have h11_FA : e11 oFArr = 0 := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e10, Env.set_ne _ _ (by decide : oFArr ≠ oPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    exact hFA8
  have h11_PL : e11 oPLen = prices.length := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only; simp only [e10, Env.set_ne _ _ (by decide : oPLen ≠ oPos)]
    exact h9_PL
  let hp := [fFlat.toArray, pFlat.toArray]
  have hPre : Exec [] W (.seq (.readIn oMdLen) (.seq (.readIn oValid) (.seq (.readIn oN)
      (.seq (readPad oFlag oS oTmp) (.seq (readPad oD oS oTmp) (.seq (readPad oFLen oS oTmp)
        (.seq (.setVar oPos (.bin .add (.var oFLen) (.var oFLen)))
          (.seq (readPadArray oFArr oPos oI oM oS oTmp) (.seq (readPad oPLen oS oTmp)
            (.seq (.setVar oPos (.bin .add (.var oPLen) (.var oPLen)))
              (readPadArray oPArr oPos oI oM oS oTmp)))))))))))
      ⟨Env.empty, [], Code.encode (Value := ℕ) ([v, n], PaddedInnerOut.mk (flag, D, flows, prices)), []⟩
      ⟨e11, hp, [], []⟩
      (1 + (1 + (1 + (k4 + (k5 + (k6 + (1 + (k8 + (k9 + (1 + k11)))))))))) :=
    .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8 (.seq s9 (.seq s10 s11)))))))))
  have hZero6 : ∀ ev, Exec [] W writeZeroOptStmt
      ⟨ev, hp, [], []⟩ ⟨ev, hp, [], [0, 0, 0, 0, 1, 0]⟩ 6 := fun ev =>
    .seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
        (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
          (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
            (.seq (.writeOut _ (by simp [evalExpr, h1W]))
              (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))))))
  have hZeroEnc : [0, 0, 0, 0, 1, 0] =
      Code.encode (Value := ℕ) (⟨0, 0, (0 : ℚ), fun v _ => Fin.elim0 v⟩ : PubOptOutput) := by
    rw [code_pubOptOutput, code_rat]; simp
  by_cases hvf : v = 1 ∧ 2 ≤ flows.length
  · rcases hvf with ⟨rfl, hfl2⟩
    have hc1 : evalExpr W e11 (.bin .and (.bin .eq (.var oValid) (.lit 1)) (.bin .le (.lit 2) (.var oFLen))) = some 1 := by
      simp [evalExpr, evalBinOp, h11_V, h11_FL, hfl2, h1W, h2W, show flows.length < W by omega]
    have hg1 := flat_pairs_getElem flows 1 (by omega)
    let k := (flows.getD 1 (0, 0)).1
    have hk_eq : k = (flows[1]'(by omega)).1 := by
      simp [k, List.getD, show 1 < flows.length by omega]
    have hk_le : k ≤ inputMetric ([1, n], (flag, D, flows, prices)) := by
      rw [hk_eq]
      have hm1 : (flows[1]'(by omega)).1 ∈ fFlat := by
        dsimp only [fFlat]; rw [← hg1.1]; exact List.getElem_mem _
      exact hmem (flows[1]'(by omega)).1 (by simp [hm1])
    have hnkW : n * k < W := by
      have : n * k ≤ (inputMetric ([1, n], (flag, D, flows, prices)) + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    let e12 := e11.set oK k
    have h2_eq : fFlat[2]'(by rw [hfLen]; omega) = k := by
      have h := hg1.1; simpa [fFlat, hk_eq] using h
    have lK : Exec [] W (.load oK (.var oFArr) (.lit 2)) ⟨e11, hp, [], []⟩ ⟨e12, hp, [], []⟩ 1 := by
      have h := Exec.load (procs := []) (W := W) (dst := oK) (blkE := .var oFArr) (idxE := .lit 2)
        (b := 0) (idx := 2) (a := fFlat.toArray) ⟨e11, hp, [], []⟩
        (by simp [evalExpr, h11_FA, show 0 < W by omega]) (by simp [evalExpr, h2W])
        (by simp [hp]) (by simpa [hfLen] using show 2 < 2 * flows.length by omega)
        (by change fFlat[2]'(by rw [hfLen]; omega) < W; rw [h2_eq]; omega)
      have hget : fFlat.toArray[2]'(by simpa [hfLen] using show 2 < 2 * flows.length by omega) = k := h2_eq
      simpa [e12, hget] using h
    by_cases hkpl : 1 ≤ k ∧ prices.length = n * k
    · rcases hkpl with ⟨hk1, hplen⟩
      have hc2 : evalExpr W e12 (.bin .and (.bin .le (.lit 1) (.var oK))
          (.bin .eq (.var oPLen) (.bin .mul (.var oN) (.var oK)))) = some 1 := by
        simp [evalExpr, evalBinOp, e12, h11_PL, h11_N, hk1, hplen, h1W, hnkW,
          show k < W by omega, show n < W by omega]
      let dSafe : ℕ := if D = 0 then 1 else D
      have hdSafe_pos : 0 < dSafe := by dsimp only [dSafe]; split_ifs <;> omega
      have hdSafe_W : dSafe < W := by dsimp only [dSafe]; split_ifs <;> omega
      let e12d := e12.set oDSafe dSafe
      have sDS : Exec [] W (.ifThenElse (.bin .eq (.var oD) (.lit 0))
          (.setVar oDSafe (.lit 1)) (.setVar oDSafe (.var oD)))
          ⟨e12, hp, [], []⟩ ⟨e12d, hp, [], []⟩ 2 := by
        by_cases hD0 : D = 0
        · have hc : evalExpr W e12 (.bin .eq (.var oD) (.lit 0)) = some 1 := by
            simp [evalExpr, evalBinOp, e12, h11_D, hD0, show 0 < W by omega, h1W]
          have hs : Exec [] W (.setVar oDSafe (.lit 1)) ⟨e12, hp, [], []⟩ ⟨e12d, hp, [], []⟩ 1 := by
            have := Exec.setVar (procs := []) (W := W) (x := oDSafe) (e := .lit 1) (v := 1)
              ⟨e12, hp, [], []⟩ (by simp [evalExpr, h1W])
            simpa [e12d, dSafe, hD0] using this
          exact .ifTrue hc (by decide) hs
        · have hc : evalExpr W e12 (.bin .eq (.var oD) (.lit 0)) = some 0 := by
            simp [evalExpr, evalBinOp, e12, h11_D, hD0, show D < W by omega, show 0 < W by omega, h1W]
          have hs : Exec [] W (.setVar oDSafe (.var oD)) ⟨e12, hp, [], []⟩ ⟨e12d, hp, [], []⟩ 1 := by
            have := Exec.setVar (procs := []) (W := W) (x := oDSafe) (e := .var oD) (v := D)
              ⟨e12, hp, [], []⟩ (by simp [evalExpr, e12, h11_D, show D < W by omega])
            simpa [e12d, dSafe, hD0] using this
          exact .ifFalse hc hs
      have hg0 := flat_pairs_getElem flows 0 (by omega)
      let gH := flows.getD 0 (0, 0)
      have hgH_eq : gH = flows[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      have hg1W : gH.1 < W := by
        rw [hgH_eq]
        have hm1 : (flows[0]'(by omega)).1 ∈ fFlat := by
          dsimp only [fFlat]; rw [← hg0.1]; exact List.getElem_mem _
        have := hmem (flows[0]'(by omega)).1 (by simp [hm1]); omega
      have hg2W : gH.2 < W := by
        rw [hgH_eq]
        have hm2 : (flows[0]'(by omega)).2 ∈ fFlat := by
          dsimp only [fFlat]; rw [← hg0.2]; exact List.getElem_mem _
        have := hmem (flows[0]'(by omega)).2 (by simp [hm2]); omega
      let e13 := e12d.set oGH1 gH.1; let e14 := e13.set oGH2 gH.2
      have lG1 : Exec [] W (.load oGH1 (.var oFArr) (.lit 0)) ⟨e12d, hp, [], []⟩ ⟨e13, hp, [], []⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := oGH1) (blkE := .var oFArr) (idxE := .lit 0)
          (b := 0) (idx := 0) (a := fFlat.toArray) ⟨e12d, hp, [], []⟩
          (by simp [evalExpr, e12d, e12, h11_FA, show 0 < W by omega]) (by simp [evalExpr, show 0 < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 0 < 2 * flows.length by omega)
          (by change fFlat[2 * 0]'(by omega) < W; dsimp only [fFlat]; rw [hg0.1, ← hgH_eq]; exact hg1W)
        have hget : fFlat.toArray[0]'(by simpa [hfLen] using show 0 < 2 * flows.length by omega) = gH.1 := by
          change fFlat[2 * 0]'(by omega) = gH.1; dsimp only [fFlat]; rw [hg0.1, hgH_eq]
        simpa [e13, hget] using h
      have lG2 : Exec [] W (.load oGH2 (.var oFArr) (.lit 1)) ⟨e13, hp, [], []⟩ ⟨e14, hp, [], []⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := oGH2) (blkE := .var oFArr) (idxE := .lit 1)
          (b := 0) (idx := 1) (a := fFlat.toArray) ⟨e13, hp, [], []⟩
          (by simp [evalExpr, e13, e12d, e12, h11_FA, show 0 < W by omega]) (by simp [evalExpr, h1W])
          (by simp [hp]) (by simpa [hfLen] using show 1 < 2 * flows.length by omega)
          (by change fFlat[2 * 0 + 1]'(by omega) < W; dsimp only [fFlat]; rw [hg0.2, ← hgH_eq]; exact hg2W)
        have hget : fFlat.toArray[1]'(by simpa [hfLen] using show 1 < 2 * flows.length by omega) = gH.2 := by
          change fFlat[2 * 0 + 1]'(by omega) = gH.2; dsimp only [fFlat]; rw [hg0.2, hgH_eq]
        simpa [e14, hget] using h
      let mkQ (p : ℕ × ℕ) : ℚ := ((p.1 : ℤ) - (p.2 : ℤ)) / (dSafe : ℤ)
      have w1 : Exec [] W (.writeOut (.var oN)) ⟨e14, hp, [], []⟩ ⟨e14, hp, [], [n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e14, e13, e12d, e12, h11_N, show n < W by omega])
      have w2 : Exec [] W (.writeOut (.var oK)) ⟨e14, hp, [], [n]⟩ ⟨e14, hp, [], [n, k]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e14, e13, e12d, e12, show k < W by omega])
      obtain ⟨e14r, kGH, wGH, hkGH, hpGH⟩ := writeRatOfParts_exec_left (procs := []) (W := W)
        (posV := oGH1) (negV := oGH2) (dV := oDSafe) (sV := oS) (mV := oM) (gV := oG) (bV := oGB) (rV := oR)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (pos := gH.1) (neg := gH.2) (D := dSafe) (st := ⟨e14, hp, [], [n, k]⟩)
        h1W hdSafe_pos (by simp [e14, e13]) (by simp [e14]) (by simp [e14, e13, e12d])
        hg1W hg2W hdSafe_W
      let pref := [n, k] ++ Code.encode (Value := ℕ) (mkQ gH) ++ [n]
      have w6 : Exec [] W (.writeOut (.var oN))
          ⟨e14r, hp, [], [n, k] ++ Code.encode (Value := ℕ) (mkQ gH)⟩ ⟨e14r, hp, [], pref⟩ 1 :=
        .writeOut _ (by
          have hN : e14r oN = n := by
            rw [hpGH _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            simp [e14, e13, e12d, e12, h11_N]
          simp [evalExpr, hN, show n < W by omega, pref])
      let e15 := e14r.set oI 0
      have sI0 : Exec [] W (.setVar oI (.lit 0)) ⟨e14r, hp, [], pref⟩ ⟨e15, hp, [], pref⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have hgH_pad : Nat.log 2 gH.1 + Nat.log 2 gH.2 + 2 ≤ (padStream fFlat).length := by
        cases hfl : flows with
        | nil => simp [hfl] at hfl2
        | cons p0 tl =>
          have hg0' : gH = p0 := by simp [gH, hfl]
          have := padStream_flat_pairs_cons p0 tl
          dsimp only [fFlat]; rw [hfl, this, hg0']; omega
      -- Nested loop emitting `n` rows of `(k :: reduced rationals)`
      let matRows := List.ofFn fun v : Fin n =>
        k :: (List.ofFn fun j : Fin k =>
          Code.encode (Value := ℕ) (mkQ (prices.getD (v.val * k + j.val) (0, 0)))).flatten
      have hOuter : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
          i ≤ n → ev oN = n → ev oK = k → ev oPArr = 1 → ev oDSafe = dSafe → ev oI = i →
          ∃ ev' steps,
            Exec [] W (.whileLoop (.bin .less (.var oI) (.var oN))
              (.seq (.writeOut (.var oK))
                (.seq (.setVar oJ (.lit 0))
                  (.seq (.whileLoop (.bin .less (.var oJ) (.var oK))
                    (.seq (.setVar oPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var oI) (.var oK)) (.var oJ))))
                      (.seq (.load oA (.var oPArr) (.var oPos))
                        (.seq (.setVar oPos (.bin .add (.var oPos) (.lit 1)))
                          (.seq (.load oB (.var oPArr) (.var oPos))
                            (.seq (writeRatOfParts oA oB oDSafe oS oM oG oGB oR)
                              (.setVar oJ (.bin .add (.var oJ) (.lit 1)))))))))
                    (.setVar oI (.bin .add (.var oI) (.lit 1)))))))
              ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (matRows.drop i).flatten⟩ steps ∧
            steps ≤ 44 * (padStream (((prices.drop (i * k)).map fun q => [q.1, q.2]).flatten)).length +
              5 * (n - i) + 1 := by
        intro i
        induction hrem : n - i generalizing i with
        | zero =>
          intro ev out hi hNe _ _ _ hie; have hi' : i = n := by omega
          have hd : matRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [matRows, hi'])
          rw [hd, List.flatten_nil, List.append_nil]
          exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]), by omega⟩
        | succ d ih =>
          intro ev out hi hNe hKe hPAe hDSe hie; have hi_lt : i < n := by omega
          have hc : evalExpr W ev (.bin .less (.var oI) (.var oN)) = some 1 := by
            simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
          have wK : Exec [] W (.writeOut (.var oK)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [k]⟩ 1 :=
            .writeOut _ (by simp [evalExpr, hKe, show k < W by omega])
          have sJ : Exec [] W (.setVar oJ (.lit 0)) ⟨ev, hp, [], out ++ [k]⟩ ⟨ev.set oJ 0, hp, [], out ++ [k]⟩ 1 :=
            .setVar _ (by simp [evalExpr, show 0 < W by omega])
          let row := List.ofFn fun j : Fin k => Code.encode (Value := ℕ) (mkQ (prices.getD (i * k + j.val) (0, 0)))
          have hInner : ∀ (j : ℕ) (ev0 : Env) (out0 : List ℕ),
              j ≤ k → ev0 oK = k → ev0 oI = i → ev0 oPArr = 1 → ev0 oDSafe = dSafe → ev0 oJ = j →
              ∃ ev' steps,
                Exec [] W (.whileLoop (.bin .less (.var oJ) (.var oK))
                  (.seq (.setVar oPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var oI) (.var oK)) (.var oJ))))
                    (.seq (.load oA (.var oPArr) (.var oPos))
                      (.seq (.setVar oPos (.bin .add (.var oPos) (.lit 1)))
                        (.seq (.load oB (.var oPArr) (.var oPos))
                          (.seq (writeRatOfParts oA oB oDSafe oS oM oG oGB oR)
                            (.setVar oJ (.bin .add (.var oJ) (.lit 1)))))))))
                  ⟨ev0, hp, [], out0⟩ ⟨ev', hp, [], out0 ++ (row.drop j).flatten⟩ steps ∧
                steps ≤ 44 * (padStream ((((prices.drop (i * k + j)).take (k - j)).map fun q => [q.1, q.2]).flatten)).length + 1 ∧
                (∀ z, z ≠ oJ → z ≠ oPos → z ≠ oA → z ≠ oB → z ≠ oS → z ≠ oM → z ≠ oG → z ≠ oGB → z ≠ oR → ev' z = ev0 z) := by
            intro j
            induction hremJ : k - j generalizing j with
            | zero =>
              intro ev0 out0 hj hK0 _ _ _ hJ0; have hj' : j = k := by omega
              have hd : row.drop j = [] := List.drop_eq_nil_iff.mpr (by simp [row, hj'])
              rw [hd, List.flatten_nil, List.append_nil]
              exact ⟨ev0, 1, .whileFalse (by simp [evalExpr, evalBinOp, hJ0, hK0, hj', show k < W by omega, h1W]),
                by omega, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
            | succ dj ihj =>
              intro ev0 out0 hj hK0 hI0 hPA0 hDS0 hJ0; have hj_lt : j < k := by omega
              have hcj : evalExpr W ev0 (.bin .less (.var oJ) (.var oK)) = some 1 := by
                simp [evalExpr, evalBinOp, hJ0, hK0, show j < W by omega, show k < W by omega, h1W, hj_lt]
              have hidx_lt : i * k + j < prices.length := by
                rw [hplen]
                have hmul : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k hi_lt
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega
              have hgp := flat_pairs_getElem prices (i * k + j) hidx_lt
              let p := prices.getD (i * k + j) (0, 0)
              have hp_eq : p = prices[i * k + j]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
              have haW : p.1 < W := by
                rw [hp_eq]
                have hm1 : (prices[i * k + j]'hidx_lt).1 ∈ pFlat := by
                  dsimp only [pFlat]; rw [← hgp.1]; exact List.getElem_mem _
                have := hmem (prices[i * k + j]'hidx_lt).1 (by simp [hm1]); omega
              have hbW : p.2 < W := by
                rw [hp_eq]
                have hm2 : (prices[i * k + j]'hidx_lt).2 ∈ pFlat := by
                  dsimp only [pFlat]; rw [← hgp.2]; exact List.getElem_mem _
                have := hmem (prices[i * k + j]'hidx_lt).2 (by simp [hm2]); omega
              let b1 := ev0.set oPos (2 * (i * k + j)); let b2 := b1.set oA p.1
              let b3 := b2.set oPos (2 * (i * k + j) + 1); let b4 := b3.set oB p.2
              have t1 : Exec [] W (.setVar oPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var oI) (.var oK)) (.var oJ))))
                  ⟨ev0, hp, [], out0⟩ ⟨b1, hp, [], out0⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, hI0, hK0, hJ0, h2W, show i < W by omega,
                  show k < W by omega, show j < W by omega, show i * k < W by omega,
                  show i * k + j < W by omega, show 2 * (i * k + j) < W by omega])
              have t2 : Exec [] W (.load oA (.var oPArr) (.var oPos)) ⟨b1, hp, [], out0⟩ ⟨b2, hp, [], out0⟩ 1 := by
                have h := Exec.load (procs := []) (W := W) (dst := oA) (blkE := .var oPArr) (idxE := .var oPos)
                  (b := 1) (idx := 2 * (i * k + j)) (a := pFlat.toArray) ⟨b1, hp, [], out0⟩
                  (by simp [evalExpr, b1, hPA0, h1W]) (by simp [evalExpr, b1, show 2 * (i * k + j) < W by omega])
                  (by simp [hp]) (by simpa [hpLen] using show 2 * (i * k + j) < 2 * prices.length by omega)
                  (by change pFlat[2 * (i * k + j)]'(by omega) < W; dsimp only [pFlat]; rw [hgp.1, ← hp_eq]; exact haW)
                have hget : pFlat.toArray[2 * (i * k + j)]'(by simpa [hpLen] using show 2 * (i * k + j) < 2 * prices.length by omega) = p.1 := by
                  change pFlat[2 * (i * k + j)]'(by omega) = p.1; dsimp only [pFlat]; rw [hgp.1, hp_eq]
                simpa [b2, hget] using h
              have t3 : Exec [] W (.setVar oPos (.bin .add (.var oPos) (.lit 1))) ⟨b2, hp, [], out0⟩ ⟨b3, hp, [], out0⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, show 2 * (i * k + j) < W by omega, h1W, show 2 * (i * k + j) + 1 < W by omega])
              have t4 : Exec [] W (.load oB (.var oPArr) (.var oPos)) ⟨b3, hp, [], out0⟩ ⟨b4, hp, [], out0⟩ 1 := by
                have h := Exec.load (procs := []) (W := W) (dst := oB) (blkE := .var oPArr) (idxE := .var oPos)
                  (b := 1) (idx := 2 * (i * k + j) + 1) (a := pFlat.toArray) ⟨b3, hp, [], out0⟩
                  (by simp [evalExpr, b3, b2, b1, hPA0, h1W]) (by simp [evalExpr, b3, show 2 * (i * k + j) + 1 < W by omega])
                  (by simp [hp]) (by simpa [hpLen] using show 2 * (i * k + j) + 1 < 2 * prices.length by omega)
                  (by change pFlat[2 * (i * k + j) + 1]'(by omega) < W; dsimp only [pFlat]; rw [hgp.2, ← hp_eq]; exact hbW)
                have hget : pFlat.toArray[2 * (i * k + j) + 1]'(by simpa [hpLen] using show 2 * (i * k + j) + 1 < 2 * prices.length by omega) = p.2 := by
                  change pFlat[2 * (i * k + j) + 1]'(by omega) = p.2; dsimp only [pFlat]; rw [hgp.2, hp_eq]
                simpa [b4, hget] using h
              obtain ⟨b4r, kr, t5, hkr, hp5r⟩ := writeRatOfParts_exec_left (procs := []) (W := W)
                (posV := oA) (negV := oB) (dV := oDSafe) (sV := oS) (mV := oM) (gV := oG) (bV := oGB) (rV := oR)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (pos := p.1) (neg := p.2) (D := dSafe) (st := ⟨b4, hp, [], out0⟩)
                h1W hdSafe_pos (by simp [b4, b3, b2]) (by simp [b4]) (by simp [b4, b3, b2, b1, hDS0])
                haW hbW hdSafe_W
              let b5 := b4r.set oJ (j + 1)
              have hb4r_J : b4r oJ = j := by
                rw [hp5r _ (by decide) (by decide) (by decide) (by decide) (by decide)]
                simp [b4, b3, b2, b1, hJ0]
              have t7 : Exec [] W (.setVar oJ (.bin .add (.var oJ) (.lit 1)))
                  ⟨b4r, hp, [], out0 ++ Code.encode (Value := ℕ) (mkQ p)⟩
                  ⟨b5, hp, [], out0 ++ Code.encode (Value := ℕ) (mkQ p)⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, hb4r_J, show j < W by omega, h1W, show j + 1 < W by omega])
              obtain ⟨ev', k', hrec, hk', hpres'⟩ := ihj (j + 1) (by omega) b5 (out0 ++ Code.encode (Value := ℕ) (mkQ p)) (by omega)
                (by simp [b5, hp5r oK (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hK0])
                (by simp [b5, hp5r oI (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hI0])
                (by simp [b5, hp5r oPArr (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hPA0])
                (by simp [b5, hp5r oDSafe (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hDS0])
                (by simp [b5])
              have hout : out0 ++ Code.encode (Value := ℕ) (mkQ p) ++ (row.drop (j + 1)).flatten = out0 ++ (row.drop j).flatten := by
                have hdr := List.drop_eq_getElem_cons (l := row) (i := j) (by simp [row]; omega)
                rw [hdr, List.flatten_cons]; simp [row, p, List.append_assoc]
              rw [hout] at hrec
              have hslice : (prices.drop (i * k + j)).take (k - j) =
                  p :: (prices.drop (i * k + (j + 1))).take (k - (j + 1)) := by
                rw [List.drop_eq_getElem_cons hidx_lt, show k - j = (k - (j + 1)) + 1 by omega,
                  List.take_succ_cons, hp_eq, show i * k + j + 1 = i * k + (j + 1) by omega]
              have hslice_len := padStream_flat_pairs_cons p ((prices.drop (i * k + (j + 1))).take (k - (j + 1)))
              rw [← hslice, show k - j = dj + 1 from hremJ, show k - (j + 1) = dj by omega] at hslice_len
              refine ⟨ev', _, .whileTrue hcj (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t7))))) hrec,
                by omega, fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' => by
                  rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8' h9']
                  simp only [b5, Env.set_ne _ _ h1']
                  rw [hp5r z h5' h6' h7' h8' h9']
                  simp [b4, b3, b2, b1, Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4']⟩
          obtain ⟨ev1, kIn, hIn, hkIn, hpresIn⟩ := hInner 0 (ev.set oJ 0) (out ++ [k]) (Nat.zero_le _)
            (by simp [Env.set_ne _ _ (by decide : oK ≠ oJ), hKe])
            (by simp [Env.set_ne _ _ (by decide : oI ≠ oJ), hie])
            (by simp [Env.set_ne _ _ (by decide : oPArr ≠ oJ), hPAe])
            (by simp [Env.set_ne _ _ (by decide : oDSafe ≠ oJ), hDSe]) (by simp)
          simp only [List.drop_zero, Nat.add_zero, Nat.sub_zero] at hIn hkIn
          have hev1_I : ev1 oI = i := by
            rw [hpresIn oI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              Env.set_ne _ _ (by decide : oI ≠ oJ)]
            exact hie
          let ev2 := ev1.set oI (i + 1)
          have sInc : Exec [] W (.setVar oI (.bin .add (.var oI) (.lit 1)))
              ⟨ev1, hp, [], out ++ [k] ++ row.flatten⟩ ⟨ev2, hp, [], out ++ [k] ++ row.flatten⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, hev1_I, show i < W by omega, h1W, show i + 1 < W by omega])
          obtain ⟨ev', kRec, hRec, hkRec⟩ := ih (i + 1) (by omega) ev2 (out ++ [k] ++ row.flatten) (by omega)
            (by simp [ev2, hpresIn oN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hNe])
            (by simp [ev2, hpresIn oK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hKe])
            (by simp [ev2, hpresIn oPArr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPAe])
            (by simp [ev2, hpresIn oDSafe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hDSe])
            (by simp [ev2])
          have hout : out ++ [k] ++ row.flatten ++ (matRows.drop (i + 1)).flatten = out ++ (matRows.drop i).flatten := by
            have hdr := List.drop_eq_getElem_cons (l := matRows) (i := i) (by simp [matRows]; omega)
            rw [hdr, List.flatten_cons]; simp [matRows, row, List.append_assoc]
          rw [hout] at hRec
          have hsplit : prices.drop (i * k) =
              (prices.drop (i * k)).take k ++ prices.drop ((i + 1) * k) := by
            rw [show (i + 1) * k = i * k + k by ring, ← List.drop_drop, List.take_append_drop]
          have hsplit_len := padStream_flat_pairs_append ((prices.drop (i * k)).take k) (prices.drop ((i + 1) * k))
          rw [← hsplit] at hsplit_len
          exact ⟨ev', _, .whileTrue hc (by decide) (.seq wK (.seq sJ (.seq hIn sInc))) hRec, by omega⟩
      obtain ⟨eEnd, kOut, hOut, hkOut⟩ := hOuter 0 e15 pref (Nat.zero_le _)
        (by simp [e15, hpGH oN (by decide) (by decide) (by decide) (by decide) (by decide), e14, e13, e12d, e12, h11_N])
        (by simp [e15, hpGH oK (by decide) (by decide) (by decide) (by decide) (by decide), e14, e13, e12d, e12])
        (by simp [e15, hpGH oPArr (by decide) (by decide) (by decide) (by decide) (by decide), e14, e13, e12d, e12, hPA11])
        (by simp [e15, hpGH oDSafe (by decide) (by decide) (by decide) (by decide) (by decide), e14, e13, e12d])
        (by simp [e15])
      simp only [List.drop_zero, Nat.zero_mul, Nat.sub_zero] at hOut hkOut
      change kOut ≤ 44 * (padStream pFlat).length + 5 * n + 1 at hkOut
      have hout : pref ++ matRows.flatten =
          Code.encode (Value := ℕ) (postOptOut ([1, n], PaddedInnerOut.mk (flag, D, flows, prices))) := by
        simp only [postOptOut, k, dSafe, hfl2, hk1, hplen, and_self, ↓reduceIte, code_pubOptOutput]
        simp [pref, matRows, mkQ, gH, k, dSafe, List.append_assoc]
      rw [hout] at hOut
      have hn_le_pPad : n ≤ (padStream pFlat).length := by
        have h1 : n ≤ n * k := Nat.le_mul_of_pos_right n hk1
        have h2 := padStream_length_ge pFlat
        omega
      refine ⟨_, _, .seq hPre (.ifTrue hc1 (by decide) (.seq lK (.ifTrue hc2 (by decide)
        (.seq sDS (.seq lG1 (.seq lG2 (.seq w1 (.seq w2 (.seq wGH (.seq w6 (.seq sI0 hOut))))))))))),
        by omega, rfl, rfl⟩
    · have hc2 : evalExpr W e12 (.bin .and (.bin .le (.lit 1) (.var oK))
          (.bin .eq (.var oPLen) (.bin .mul (.var oN) (.var oK)))) = some 0 := by
        simp only [evalExpr, evalBinOp, e12, h11_PL, h11_N, h1W, hnkW, show k < W by omega,
          show n < W by omega, show prices.length < W by omega, ↓reduceIte, Option.bind_some,
          Env.set_self, Env.set_ne _ _ (by decide : oPLen ≠ oK), Env.set_ne _ _ (by decide : oN ≠ oK)]
        by_cases h1 : 1 ≤ k
        · have h2 : prices.length ≠ n * k := fun h2 => hkpl ⟨h1, h2⟩; simp [hnkW, h1, h2, show 0 < W by omega, h1W]
        · simp [hnkW, h1, show 0 < W by omega, h1W]
      have hout : [0, 0, 0, 0, 1, 0] =
          Code.encode (Value := ℕ) (postOptOut ([1, n], PaddedInnerOut.mk (flag, D, flows, prices))) := by
        simp only [postOptOut, k, hfl2, true_and, hkpl, ↓reduceIte]; exact hZeroEnc
      refine ⟨_, _, .seq hPre (.ifTrue hc1 (by decide) (.seq lK (.ifFalse hc2 (hZero6 e12)))),
        by omega, rfl, hout⟩
  · have hc1 : evalExpr W e11 (.bin .and (.bin .eq (.var oValid) (.lit 1)) (.bin .le (.lit 2) (.var oFLen))) = some 0 := by
      simp only [evalExpr, evalBinOp, h11_V, h11_FL, h1W, h2W, show v < W by omega,
        show flows.length < W by omega, ↓reduceIte, Option.bind_some]
      by_cases h1 : v = 1
      · have h2 : ¬ 2 ≤ flows.length := fun h2 => hvf ⟨h1, h2⟩; simp [h1, h2, show 0 < W by omega, h1W]
      · simp [h1, show 0 < W by omega, h1W]
    have hout : [0, 0, 0, 0, 1, 0] =
        Code.encode (Value := ℕ) (postOptOut ([v, n], PaddedInnerOut.mk (flag, D, flows, prices))) := by
      rcases hv01 with rfl | rfl
      · simp only [postOptOut]; exact hZeroEnc
      · have hne : ¬ 2 ≤ flows.length := fun h => hvf ⟨rfl, h⟩
        simp only [postOptOut, hne, false_and, ↓reduceIte]; exact hZeroEnc
    refine ⟨_, _, .seq hPre (.ifFalse hc1 (hZero6 e11)), by omega, rfl, hout⟩

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
